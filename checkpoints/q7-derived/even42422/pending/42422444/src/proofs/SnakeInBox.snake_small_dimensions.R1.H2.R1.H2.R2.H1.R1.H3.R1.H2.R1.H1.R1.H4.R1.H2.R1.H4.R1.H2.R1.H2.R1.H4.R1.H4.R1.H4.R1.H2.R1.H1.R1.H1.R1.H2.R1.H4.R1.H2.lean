import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s35111 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3440975) (lf 548869) (lf 548869)) (node (lf 102266796671155) (lf 9298059816646293913624) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 90170758299662) (lf 14027448525) (lf 14027448525)) (node (lf 17114718383) (lf 7305712376390724501526) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295670937) (lf 3506553) (lf 14295670937) (lf 14295670937)) (node (lf 3825655833) (lf 9371909845535072895004) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 891820489163980868) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238745) (lf 108862657576996) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270365) (lf 918828887084392492) (lf 270365) (lf 270365)) (node (lf 8523341871) (lf 8855419026968287068190) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 8560090965708674318344) (lf 1826911) (lf 1826911)) (node (lf 1056895) (lf 130855037943876) (lf 1056895) (lf 1056895))) (node (node (lf 8560081976655523119240) (lf 7895891089861657165840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 48933166964805) (lf 9298113871936450363438) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 16375513100) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 8855148809891132719132) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 1044923634303172630) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464106941382832) (lf 9224263832052555104278) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622809) (lf 9297915704756752678942) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 14094180434) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 9224480012531250675748) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 98967590600869) (lf 981883680853491747) (lf 98967590600869) (lf 98967590600869)) (node (lf 516129) (lf 9297978760649094119464) (lf 516129) (lf 516129)) (node (lf 17114587351) (lf 134149546344456) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 137452242026566) (lf 3318163) (lf 3318163))) (node (node (lf 15906250925) (lf 7379454313390888255504) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906181) (lf 8855419042361449857082) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 11006148622) (lf 136904835670185) (lf 136904835670185)) (lf 3375405))) (node (node (node (lf 24740957921293) (lf 3260777) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 747687706754334756) (lf 134705007206611) (lf 134705007206611)) (node (lf 138555110105268) (lf 1125990074983677978) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 12416393353) (lf 1143993478645309456) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261234) (lf 7379517371482252951582) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 51133398278171) (lf 16778272890) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658288700) (lf 137450094542886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 1080976068271767587) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 9371900844932887904296) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 1107967979624251404) (lf 663585) (lf 663585)) (node (lf 3260687) (lf 137454523727976) (lf 3260687) (lf 3260687))) (node (node (lf 16040468655) (lf 8855337954478412857360) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939109294114897932) (lf 10805583884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 891820483057057806) (lf 68726792233005) (lf 68726792233005)) (lf 3408183))) (node (node (node (lf 1216014783430770703) (lf 3506545) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015642841255) (lf 8855274910680699322396) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907539) (lf 945847192018108454) (lf 65427317907539) (lf 65427317907539)) (node (lf 16712130775) (lf 1062964968028782618) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 1080950779503992862) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 7600959365160463040542) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1125974681820692488) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747998) (lf 137450899849266) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 97318121824421) (lf 1117012562409111587) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747322053) (lf 8855364991469339918380) (lf 117111747322053) (lf 117111747322053)) (node (lf 876611) (lf 891810587452260364) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 9224471042715391262824) (lf 3490073) (lf 3490073))) (node (node (lf 11879702697) (lf 7895909108658213191704) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 1125988426656464904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 16778215438) (lf 69826572574799) (lf 69826572574799)) (lf 3260741)))) (node (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (node (lf 12483739827) (lf 6198817663272125448220) (lf 12483739827) (lf 12483739827)) (node (lf 14027432137) (lf 107762944606222) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 8707664925995200561174) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14228553884) (lf 3244411) (lf 14228553884) (lf 14228553884)) (node (lf 3825541145) (lf 9371927859933582409756) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 1044942876494856260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 127554355527716) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 1135001672419213347) (lf 1319069) (lf 1319069)) (node (lf 12819325087) (lf 9298239963929923944478) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 107761266884616) (lf 6376087583) (lf 6376087583)) (node (lf 2105599) (lf 9076743947946906239044) (lf 2105599) (lf 2105599))) (node (node (lf 12550791341) (lf 6862891436130552741904) (lf 12550791341) (lf 12550791341)) (node (lf 57729259970569) (lf 7896134305132256542774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098088) (lf 1071972167417741324) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162407))) (node (node (node (lf 9740205152083657170948) (lf 3473761) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915996995749) (lf 6715371533333206204444) (lf 103915996995749) (lf 103915996995749)) (node (lf 14631469267) (lf 1098966829831716886) (lf 14631469267) (lf 14631469267)) (node (lf 68727597867061) (lf 130851950936086) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117658348617879) (lf 756683906732064784) (lf 117658348617879) (lf 117658348617879)) (node (lf 67624059232283) (lf 8043555122140730982430) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 15839010924) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 7748524314949199642662) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12081004709) (lf 1116992771199623222) (lf 12081004709) (lf 12081004709)) (node (lf 1056825) (lf 7896107275837910876200) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 8781695088973470040072) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 9076897071433748742214) (lf 3482023) (lf 3482023))) (node (node (lf 130304007577765) (lf 7379481334988652527632) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 9298086864632337252424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 1098968476816801806) (lf 8255299691) (lf 8255299691)) (lf 3408175))) (node (node (node (lf 42333143932933) (lf 3391851) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239992635415) (lf 8043591149838238384156) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416787) (lf 11007172644) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 945863679390810138) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 711654507528044572) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 8855256897381701435422) (lf 4094124061) (lf 4094124061)) (node (lf 12765696389844770185298) (lf 1126027460996972648) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067245789) (lf 108863597101106) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727112241189) (lf 963883575726948387) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105521) (lf 9298239969427482083368) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 747687700647411724) (lf 1827025) (lf 1827025)) (node (lf 3440913) (lf 137454792163436) (lf 3440913) (lf 3440913))) (node (node (lf 1071961176731410598) (lf 9298086833846011674640) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 120960239378628) (lf 88519812939784) (lf 120960239378628) (lf 120960239378628)) (node (lf 139104396091597) (lf 1126007667169984526) (lf 139104396091597) (lf 139104396091597)) (lf 3359035))) (node (node (node (lf 26939175854089) (lf 3309941) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418967) (lf 8043681221830785957916) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1071947981584711718) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 7305658340891777351716) (lf 17114783927) (lf 17114783927))) (node (node (lf 34636696870927) (lf 1144001175226703902) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 9298059819944828796958) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 82472499068936) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 9224317890641246437426) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 97318121824393) (lf 1135039055815114787) (lf 97318121824393) (lf 97318121824393)) (node (lf 14228750533) (lf 9298140892434703007788) (lf 14228750533) (lf 14228750533)) (node (lf 2023657) (lf 1107983372787269644) (lf 2023657) (lf 2023657)) (lf 3277083)) (node (node (lf 11879686289) (lf 7379409281792660979736) (lf 11879686289) (lf 11879686289)) (node (lf 130856783577295) (lf 141298250317836) (lf 130856783577295) (lf 130856783577295)) (node (lf 69826438324271) (lf 10066542614) (lf 69826438324271) (lf 69826438324271)) (lf 3211591)))) (node (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 6715326497336932417564) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 1056782) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107241) (lf 7305793441184017317910) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 6715371534432717832222) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 13288611910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979483) (lf 135250937036836) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 319523) (lf 963865983540641827) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7379481348182792060968) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 108860778528776) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 9076897070334237114436) (lf 3162371) (lf 3162371))) (node (node (lf 12483674284) (lf 6198817656675055681552) (lf 12483674284) (lf 12483674284)) (node (lf 99135754527527676485877768) (lf 9298113876334496874550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145161) (lf 891795194289242126) (lf 16175145161) (lf 16175145161)) (lf 3309863))) (node (node (node (lf 92369178460297) (lf 3162467) (lf 92369178460297) (lf 92369178460297)) (node (lf 134702322573477) (lf 8043537106642709839900) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 91270269943834) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768820) (lf 9076743922658138800150) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1253401) (lf 927820693310300176) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 7379481342685233922078) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384921) (lf 17248927854) (lf 14564384921) (lf 14564384921)) (node (lf 138555311210682) (lf 9076689888258703278118) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1324083581899038754) (lf 981886979388424227) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1564857) (lf 7822347321140702724136) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 107756703039500) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 130855977467986) (lf 3211529) (lf 3211529))) (node (node (lf 26941189316623) (lf 7379517363785671557136) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 7896161339924160348238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722712141) (lf 1062940778772611086) (lf 62129722712141) (lf 62129722712141)) (lf 3162419))) (node (node (node (lf 9887797121270329483268) (lf 3244397) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65424633159703) (lf 8855256896282189807644) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1044925284308811812) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 1098987168514752538) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064574955225115) (lf 1134992876326117404) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107765) (lf 7600896314765679738910) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427474) (lf 74767730311176) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445872513900345131196) (lf 9002902918560800620594) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112224777) (lf 1117005965339246659) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 1810641) (lf 1044925280483049484) (lf 1810641) (lf 1810641)) (node (lf 3211543) (lf 135256305746036) (lf 3211543) (lf 3211543))) (node (node (lf 3288719377) (lf 9298122862643030704144) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 882794046778015752) (lf 1695823) (lf 1695823)) (node (lf 138554573168844) (lf 1098987168514752526) (lf 138554573168844) (lf 138554573168844)) (lf 3408193))) (node (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 891810593559330866) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 9224119724561060380708) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 927833887450095656) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341815) (lf 8855364983772758523934) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 90169080578056) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824415) (lf 9003074055346641010738) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128104984289445) (lf 1135043453861691459) (lf 128104984289445) (lf 128104984289445)) (node (lf 1468216364308684866) (lf 9297996778346138517550) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1958087) (lf 1107993268392067084) (lf 1958087) (lf 1958087)) (lf 3440925)) (node (node (lf 16174686353) (lf 6715371531134182948888) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1318924) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666798638) (lf 90170020102166) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3342663)))) (node (node (node (node (lf 40134925950981) (lf 3539285) (lf 40134925950981) (lf 40134925950981)) (node (lf 64325524299813) (lf 7600770212876601507868) (lf 64325524299813) (lf 64325524299813)) (node (lf 50033618231379) (lf 135250735710222) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057856689) (lf 108861718052886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1252047977422454807) (lf 3359103) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622745) (lf 7822176178857304195102) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 1062958374515998790) (lf 5973401673) (lf 5973401673)) (node (lf 69827243630683) (lf 9003056033251550101540) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10773096719422698307588) (lf 1116988373153112110) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9371806279240076607646) (lf 7379517376979811090472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 115457848393736) (lf 14967070927) (lf 14967070927)) (node (lf 3227907) (lf 129755660517446) (lf 3227907) (lf 3227907))) (node (node (lf 11068316686594672459788) (lf 7526983229984559317008) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 110514274869385) (lf 8043699252721969889338) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 213006) (lf 15638012073) (lf 15638012073)) (lf 3424553))) (node (node (node (lf 900812294652559497) (lf 3309923) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685058213) (lf 8043555121041219354652) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 1056794) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104933028021) (lf 11006148634) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893321) (lf 1080943082922860560) (lf 10268893321) (lf 10268893321)) (node (lf 12819325107) (lf 9371729702649489375262) (lf 12819325107) (lf 12819325107)) (node (lf 16711885001) (lf 17248977012) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 129753513033766) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745435815) (lf 1080973869248479299) (lf 11745435815) (lf 11745435815)) (node (lf 1548473) (lf 9371873823335123632168) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 801723200399654924) (lf 1056861) (lf 1056861)) (node (lf 3244301) (lf 129757942218856) (lf 3244301) (lf 3244301))) (node (node (lf 11142328850567662002214) (lf 7527172381168909221904) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132458639373) (lf 9371909876321398472788) (lf 51132458639373) (lf 51132458639373)) (node (lf 59930564993069) (lf 891810587452260366) (lf 59930564993069) (lf 59930564993069)) (lf 3326259))) (node (node (node (lf 43433863553039) (lf 3375473) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957927) (lf 7600896313666168111132) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 11140382753) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537855774774) (lf 15972810778) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 33537051025421) (lf 927828389891694622) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 8855274911780210950174) (lf 12685107381) (lf 12685107381)) (node (lf 137453853434066) (lf 882780298318807048) (lf 137453853434066) (lf 137453853434066)) (node (lf 2089087) (lf 129754318340146) (lf 2089087) (lf 2089087))) (node (node (lf 89464347826477860678582308) (lf 1080981565829988419) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11953868503918762827842) (lf 9297978762848117375020) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1777825) (lf 882796790993436684) (lf 1777825) (lf 1777825)) (node (lf 3375385) (lf 8781695129655400267858) (lf 3375385) (lf 3375385))) (node (node (lf 3288670225) (lf 5829873772398985314328) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 1044923633363648520) (lf 61029271330831) (lf 61029271330831)) (node (lf 1957999) (lf 15838576654) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 114359947894920) (lf 3375481) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076653868811560468630) (lf 8043735265026314502172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 17248436274) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445145505848) (lf 8781532974780047196196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581619609750) (lf 1134999473396146216) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228309039) (lf 8043735266125826129950) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106302) (lf 108864805060676) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104984289417) (lf 5829855753602429288464) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430052551) (lf 9298059828740921819182) (lf 14430052551) (lf 14430052551)) (node (lf 1630375) (lf 14093533196) (lf 1630375) (lf 1630375)) (lf 3359007)) (node (node (lf 1378131176279400482) (lf 8855193843688383250456) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436448785) (lf 127554154201100) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735759) (lf 9076536757075279380502) (lf 140203907735759) (lf 140203907735759)) (lf 3391821))))) (node (node (node (node (node (lf 141841429446660) (lf 3490127) (lf 141841429446660) (lf 141841429446660)) (node (lf 102266796671155) (lf 7896134288639582126104) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448521) (lf 91270269943822) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 97866601611286) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12080873624) (lf 3539321) (lf 12080873624) (lf 12080873624)) (node (lf 3825639465) (lf 8855419025868775440412) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 13153894433) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360920) (lf 8781541981979301953572) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270361) (lf 981879282806915107) (lf 270361) (lf 270361)) (node (lf 8523341855) (lf 9150566932148176764958) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 8707664918298619166728) (lf 6376087639) (lf 6376087639)) (node (lf 1056893) (lf 134153572876356) (lf 1056893) (lf 1056893))) (node (node (lf 8560118005452542083208) (lf 8043465042451602014224) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9298239972726016966702) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 16509747212) (lf 62129453998121) (lf 62129453998121)) (lf 3260709))) (node (node (node (lf 9740061028098951421956) (lf 3375457) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101716973740197) (lf 9150296715071022415900) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130461395) (lf 1157552657650221078) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818463007429755056) (lf 115458787917846) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782161559) (lf 3506559) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 6862963501421172195358) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 15570108449) (lf 5973385241) (lf 5973385241)) (node (lf 13946306040904549089338) (lf 97867675353126) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 98967590600869) (lf 900819985864613942) (lf 98967590600869) (lf 98967590600869)) (node (lf 499769) (lf 9371765736944066543656) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 135249057988616) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 8781596043866528170054) (lf 3326211) (lf 3326211))) (node (node (lf 12684992677) (lf 7600815242275805528080) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 9150566947541339553850) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621220008) (lf 945846087204503566) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391789))) (node (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 8043564128240474112028) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804051) (lf 882795697723179044) (lf 14832804051) (lf 14832804051)) (node (lf 136355885252788) (lf 11140382746) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 14563877001) (lf 756688304778575896) (lf 14563877001) (lf 14563877001)) (node (lf 1548349) (lf 7600878300367170224158) (lf 1548349) (lf 1548349)) (node (lf 67626206978075) (lf 17249026170) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672121417788) (lf 9076743931454231822374) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940786663461) (lf 1080976068271767619) (lf 26940786663461) (lf 26940786663461)) (node (lf 1515681) (lf 8855401018067335692328) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 1125982378402168844) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293455) (lf 130857722298476) (lf 3293455) (lf 3293455))) (node (node (lf 12819226791) (lf 9298059812248247402512) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 10805583886) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788193594314407980) (lf 13153894414) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424567))) (node (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 9150422815860589019164) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426781003847) (lf 1044926383820439590) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 1071972167417741338) (lf 16712130743) (lf 16712130743))) (node (node (lf 17044242358287) (lf 1080950779504255006) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058205) (lf 7896107270340352737310) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 882780298318823432) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 8560235103986494619698) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101716168335525) (lf 1135026961187029027) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924391109) (lf 9298086849239174463532) (lf 116561924391109) (lf 116561924391109)) (node (lf 876579) (lf 11945787404) (lf 876579) (lf 876579)) (node (lf 3522841) (lf 9076897093423981297774) (lf 3522841) (lf 3522841))) (node (node (lf 11879702673) (lf 8043483061248158040088) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200838) (lf 10804641804) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69826572574767) (lf 1062964968028782606) (lf 69826572574767) (lf 69826572574767)) (lf 3293509)))) (node (node (node (node (lf 2483134469) (lf 3293523) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 108862456250382) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 9002812831175090257942) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 116560313417880) (lf 3375485) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639529) (lf 9298239962830412316700) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1126007669787672644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 129753378816036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 1135001672419401772) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 6862963506918730334248) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 7748515291257270468616) (lf 6376054863) (lf 6376054863)) (node (lf 2105597) (lf 9224317900536851087428) (lf 2105597) (lf 2105597))) (node (node (lf 1433773) (lf 8043483056850111528976) (lf 1433773) (lf 1433773)) (node (lf 57729796874249) (lf 9298086854736732602422) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621357445551554600) (lf 1108000964973576204) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685058227) (lf 6862945485923151052828) (lf 12685058227) (lf 12685058227)) (node (lf 14631485651) (lf 1125988427595989014) (lf 14631485651) (lf 14631485651)) (node (lf 66528305913909) (lf 134150485868566) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870386419859607) (lf 783705503086960656) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 34638576115739) (lf 9297933719155262193694) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384981) (lf 17248911468) (lf 14564384981) (lf 14564384981)) (node (lf 139654890217690) (lf 8707755006783841157158) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1368103) (lf 1135007169977434147) (lf 1368103) (lf 1368103)) (node (lf 401441) (lf 8043681228427855724584) (lf 401441) (lf 401441)) (node (lf 9371950412022486253726) (lf 9224470989938833129480) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3514795) (lf 9224480031222948347974) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884133) (lf 7600842263873569800208) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 9298113886230101524552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1630370142700273771) (lf 1107975676205760526) (lf 1630370142700273771) (lf 1630370142700273771)) (lf 3440943))) (node (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 6863008536317934354460) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 11006910500) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511255) (lf 1098986069003108378) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 837755297094647836) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 9150404802561591132190) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185242) (lf 1126029660020228204) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067180253) (lf 7748524321546269409330) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 57727649128487) (lf 981897974504865827) (lf 57727649128487) (lf 57727649128487)) (node (lf 2105505) (lf 9372026945722454507560) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 882795691481792524) (lf 2105567) (lf 2105567)) (node (lf 3457297) (lf 134156391448686) (lf 3457297) (lf 3457297))) (node (node (lf 1450033) (lf 9371873810140984098832) (lf 1450033) (lf 1450033)) (node (lf 129756332400836) (lf 738678858701897736) (lf 129756332400836) (lf 129756332400836)) (node (lf 139104396091565) (lf 13288128526) (lf 139104396091565) (lf 139104396091565)) (lf 3391803))) (node (node (node (lf 26939175837705) (lf 3342709) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642742935) (lf 9298059818845317169180) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 1098969579348983846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310192311) (lf 91270471270436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882915343) (lf 783718698635870248) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091037) (lf 8043699237328807100446) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 882780298318921736) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 8707908135768241799218) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 101716168335497) (lf 1135039055815114819) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 1908935) (lf 13153894412) (lf 1908935) (lf 1908935)) (lf 3293467)) (node (node (lf 16174686381) (lf 7600770210677578252312) (lf 16174686381) (lf 16174686381)) (node (lf 130856783569094) (lf 91270269943820) (lf 130856783569094) (lf 130856783569094)) (node (lf 61030076637231) (lf 1044917583901573142) (lf 61030076637231) (lf 61030076637231)) (lf 3227975)))) (node (node (node (node (lf 13745036271621) (lf 3424597) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299827) (lf 6862900449926877265948) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948497) (lf 2105358) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 107762206408726) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 6862945487022662680606) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 17248600134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979451) (lf 137449960325156) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 417827) (lf 981880382318559267) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 7822203205952626606120) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 8560181037701221892104) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 9224471022924181962820) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 6346391609265000529936) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 8043744286519220420662) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145129) (lf 10066509838) (lf 16175145129) (lf 16175145129)) (lf 3326247))) (node (node (node (lf 109961364504713) (lf 3195235) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443154611) (lf 9297915703657241051164) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262711230546) (lf 108862456250394) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675405039931916340) (lf 9224470997635414523926) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10330573028833030774806) (lf 963849490866135056) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 11585104751533025091634) (lf 7600842271570151194654) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368585) (lf 16375513121) (lf 14564368585) (lf 14564368585)) (node (lf 139654822838458) (lf 9224263840848648126502) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1324087979945549858) (lf 981886979388497978) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1564849) (lf 7896134297435675148328) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 108856348885004) (lf 778273) (lf 778273)) (node (lf 3293449) (lf 134154512400466) (lf 3293449) (lf 3293449))) (node (node (lf 34637770711055) (lf 7896026197850478526480) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 8855392031758801862734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722712109) (lf 1071947978161569806) (lf 62129722712109) (lf 62129722712109)) (lf 3195187))) (node (node (node (lf 9887797121271134789636) (lf 3211631) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93694038668630720082395158) (lf 9297978754052024352796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 1125990077601628196) (lf 14832804037) (lf 14832804037)) (node (lf 1684415537923154006) (lf 14093533210) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1270064576834273307) (lf 783713199668355102) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094009373) (lf 7822257243650597011486) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 74768535617544) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345000124) (lf 9076689894855773044786) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727649128457) (lf 1144027563506122787) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 2105565) (lf 1071946878649925644) (lf 2105565) (lf 2105565)) (node (lf 3277079) (lf 137455329034356) (lf 3277079) (lf 3277079))) (node (node (lf 7583703087) (lf 9371909838938003128336) (lf 7583703087) (lf 7583703087)) (node (lf 44535523106831) (lf 891801246032773128) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573168812) (lf 1107994367903711246) (lf 138554573168812) (lf 138554573168812)) (lf 3440961))) (node (node (node (lf 82209907429036952849055752) (lf 3277175) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925142) (lf 8855364982673246896156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 11945787425) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 97867541135396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122608365592727) (lf 981877083783626787) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341807) (lf 9298086841542593069086) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 7748371176069194350600) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824383) (lf 9076861031641613434930) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168319113) (lf 1144050653250650179) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468220762355195970) (lf 9371783754641110941742) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1958055) (lf 1126007667169984524) (lf 1958055) (lf 1958055)) (lf 3473693)) (node (node (lf 1466419) (lf 6862945483724127797272) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 2105356) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538449985582) (lf 8707601875600417259542) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3408201)))) (node (node (node (node (lf 22541666230281) (lf 3359063) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363464596172608782372) (lf 7822131141761518780444) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1522263958689046594) (lf 738672810918182934) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445818464107210014928) (lf 7748524306153106620438) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1252047979033067543) (lf 3383707) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 7895963155152276619294) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1107994370789785670) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630651) (lf 9076861023945032040484) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10773132748219717271556) (lf 1144009971319816227) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 516157) (lf 7822239234749645635624) (lf 516157) (lf 516157)) (node (lf 17114587355) (lf 127552476479496) (lf 17114587355) (lf 17114587355)) (node (lf 3252619) (lf 130855172161606) (lf 3252619) (lf 3252619))) (node (node (lf 11068532865974057410596) (lf 7895918111459421437968) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128106595147913) (lf 8043708259921224646714) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 747687700647411726) (lf 136905372803273) (lf 136905372803273)) (lf 3457321))) (node (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443220149) (lf 9297933718055750565916) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530437) (lf 2105370) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 1062939679260966938) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416393367) (lf 1116971880478695440) (lf 12416393367) (lf 12416393367)) (node (lf 138001528610995) (lf 6862999530218191224862) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 17248993398) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 130853024677926) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282306727) (lf 1117002666804314179) (lf 12282306727) (lf 12282306727)) (node (lf 1548465) (lf 7896161319033439420456) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 882787994900283404) (lf 729169) (lf 729169)) (node (lf 3293453) (lf 130857453863016) (lf 3293453) (lf 3293453))) (node (node (lf 11142328850567662002190) (lf 7600959357463881646096) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 59928551661581) (lf 9298239993616737894484) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 11945787406) (lf 68727060930637) (lf 68727060930637)) (lf 3391797))) (node (node (node (lf 43433863667727) (lf 3408241) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957911) (lf 7822257242551085383708) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 11141390374) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 16375513114) (lf 17114800375) (lf 17114800375))) (node (node (lf 51129237069837) (lf 963857187447529502) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107373) (lf 9150422816960100646942) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9126903816) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 130853829984306) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 89464347790445215167578120) (lf 1144031961552699427) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 11953832472922519257092) (lf 8043618180232095678508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2105553) (lf 11140382732) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 9076843034835289964626) (lf 3408153) (lf 3408153))) (node (node (lf 7583703081) (lf 6198808653873847435288) (lf 7583703081) (lf 7583703081)) (node (lf 12322920488879407095878) (lf 1071945231127920648) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826572574827) (lf 15972810766) (lf 69826572574827) (lf 69826572574827)) (lf 3547567))) (node (node (node (lf 114361021759633) (lf 3408249) (lf 114361021759633) (lf 114361021759633)) (node (lf 1515577) (lf 8855392004271011168284) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 945853789087875122) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 9002893903664964468772) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 122058542678175) (lf 1144006672785104936) (lf 122058542678175) (lf 122058542678175)) (node (lf 4228309023) (lf 8855392005370522796062) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 7231925392399170682888) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 115461874925636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160329) (lf 6198790635077291409424) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430101703) (lf 8043708253324154880046) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365787725990) (lf 15570108428) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3490079)) (node (node (lf 1378133375302656034) (lf 9297915701458217795608) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965257) (lf 134151224066060) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 9224110709665224228886) (lf 140203907735727) (lf 140203907735727)) (lf 3457357))))) (node (node (node (node (node (lf 872488965) (lf 3162451) (lf 872488965) (lf 872488965)) (node (lf 12215287987) (lf 9298122867041077215256) (lf 12215287987) (lf 12215287987)) (node (lf 16174948559) (lf 91268122460174) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788145326) (lf 7748434234160559046678) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14228357272) (lf 3187075) (lf 14228357272) (lf 14228357272)) (node (lf 3825639449) (lf 9150566931048665137180) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 13154656324) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360888) (lf 9224263839749136498724) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270353) (lf 1080958476085461027) (lf 270353) (lf 270353)) (node (lf 12819325111) (lf 9298140884738121613342) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 8781451894593591590920) (lf 6376087631) (lf 6376087631)) (node (lf 1056889) (lf 135253084520516) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123400) (lf 5829873768000938803216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 8043618184630142189620) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 16778215436) (lf 66527500509225) (lf 66527500509225)) (lf 3309861))) (node (node (node (lf 9740205143287027277828) (lf 3408225) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416622771) (lf 9297870667660967264284) (lf 12416622771) (lf 12416622771)) (node (lf 119861130461395) (lf 1062938032812687382) (lf 119861130461395) (lf 119861130461395)) (node (lf 2007157) (lf 127553416003606) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064487963) (lf 7527046288075924013086) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 15570575464) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140443) (lf 107763280150566) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 11544101029) (lf 954863182198366262) (lf 11544101029) (lf 11544101029)) (node (lf 499761) (lf 8043618178033072422952) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 137448081276936) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 9076743949046417866822) (lf 3350935) (lf 3350935))) (node (node (lf 15906218149) (lf 8043537100045640073232) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 9298140900131284402234) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1062939679260966926) (lf 7449976939) (lf 7449976939)) (lf 3506477))) (node (node (node (lf 42334217707533) (lf 3342697) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 9297942725255005323292) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470319301) (lf 891802896977936420) (lf 134704470319301) (lf 134704470319301)) (node (lf 138554908508340) (lf 11945787418) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 7969822190145161576584) (lf 981868287690563608) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124085) (lf 7896026205547059920926) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 1108000967859552338) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792886373586534460) (lf 107764085456946) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31338833174565) (lf 1135019264605519907) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105529) (lf 9298122875837170237480) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 107756703137804) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 134156257230956) (lf 3375377) (lf 3375377))) (node (node (lf 16040452263) (lf 7822347307946563190800) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 134151224172660) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749316948012) (lf 945863679390810126) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3473719))) (node (node (node (lf 9346855575561) (lf 3178869) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 9297996768450533867548) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1062940782329954342) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 1126015363751493658) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 1116979577059827742) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091061) (lf 8043681222930297585694) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 9126920200) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 8707809056576439468082) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 92919941079177) (lf 1144034160575987747) (lf 92919941079177) (lf 92919941079177)) (node (lf 13691846853) (lf 7896161321232462676012) (lf 13691846853) (lf 13691846853)) (node (lf 194620672196642) (lf 945853783786012684) (lf 194620672196642) (lf 194620672196642)) (node (lf 3195163) (lf 9224480056511715786868) (lf 3195163) (lf 3195163))) (node (node (lf 16174686383) (lf 6198817661073102192664) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022790) (lf 10804740108) (lf 122059751022790) (lf 122059751022790)) (node (lf 62129856700463) (lf 1071972167417741326) (lf 62129856700463) (lf 62129856700463)) (lf 3342661)))) (node (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 6420178592157042720796) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 270350) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 9076599807470062682134) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9372080982320913285148) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 13288128545) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 130852890460196) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 819750794189783086) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 9297933724652820332584) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 9076680864566774104072) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 8781695121958818873412) (lf 2105593) (lf 2105593))) (node (node (lf 1532077) (lf 8855139796094808195088) (lf 1532077) (lf 1532077)) (node (lf 57730333745161) (lf 7896161326730020814902) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621361843598065704) (lf 1126015363751493644) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227943))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702859460787) (lf 7600815248872875294748) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 90170758299674) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 135249997512726) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959230615) (lf 837748700024881168) (lf 117659959230615) (lf 117659959230615)) (node (lf 67624193450011) (lf 6715398556030482104350) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 15972810785) (lf 14564384969) (lf 14564384969)) (node (lf 139654890217658) (lf 8781541983078813581350) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 30239724216359) (lf 1135007169977540662) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 8855337967672552390696) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 90162369511436) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 127557442535506) (lf 3547567) (lf 3547567))) (node (node (lf 1062952877965025444) (lf 8855220860888101011472) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8560226109437932765320) (lf 9298122893429356281928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1125990074983677966) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 9887652997286160605188) (lf 3178861) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65424633258007) (lf 7896026204447548293148) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368581) (lf 17248321572) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511223) (lf 13288128538) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 981870486713819164) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 7379535385880762466334) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 1126030759531855982) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 8560181060790966075442) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728185999399) (lf 1080977167783411747) (lf 57728185999399) (lf 57728185999399)) (node (lf 9445588753034933305504) (lf 9372080988917983051816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 11006148620) (lf 1826977) (lf 1826977)) (node (lf 3490065) (lf 135255903092846) (lf 3490065) (lf 3490065))) (node (node (lf 3288719405) (lf 8855391997673941401616) (lf 3288719405) (lf 3288719405)) (node (lf 129757137731789) (lf 747686057956655112) (lf 129757137731789) (lf 129757137731789)) (node (lf 132507057627309) (lf 945864778902454286) (lf 132507057627309) (lf 132507057627309)) (lf 3350935))) (node (node (node (lf 44533509398537) (lf 3162487) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322647) (lf 8043699236229295472668) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 1107976778603741222) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 8781397866791225835556) (lf 16577650871) (lf 16577650871))) (node (node (lf 52231030431771) (lf 900812289283219496) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298010295745849426076) (lf 7896134291938117009438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853205) (lf 9127018504) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889951) (lf 8781695112063214223410) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128104447402121) (lf 1144046255204073507) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834058006599) (lf 7379517380278345973806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908903) (lf 945863679390810124) (lf 1908903) (lf 1908903)) (lf 3326235)) (node (node (lf 11879653521) (lf 7895918115857467949080) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 97867339808780) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 1062931982679490582) (lf 69826438094895) (lf 69826438094895)) (lf 3260743)))) (node (node (node (node (lf 40133315338245) (lf 3473749) (lf 40133315338245) (lf 40133315338245)) (node (lf 64324987412517) (lf 7379409283991684235292) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 115459526115342) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107185) (lf 8707745990788493377558) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 7379454321087469649950) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 945864784204152902) (lf 1777753) (lf 1777753)) (node (lf 68727732002907) (lf 8781596025174830497828) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1351717) (lf 1080959575597105187) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9297942731852075089960) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 9076689871766028861448) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 115462009143366) (lf 3195139) (lf 3195139))) (node (node (lf 33538124849165) (lf 6862900443329807499280) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502125765) (lf 9298239977124063477814) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712016073) (lf 91262015455246) (lf 16712016073) (lf 16712016073)) (lf 3375401))) (node (node (node (lf 109962438246537) (lf 3228003) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416622757) (lf 9371702679952213475356) (lf 12416622757) (lf 12416622757)) (node (lf 12544308436063486623812) (lf 270362) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1675407238955171892) (lf 747687700647411738) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210760) (lf 981863889644052496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107379) (lf 8043564129339985739806) (lf 12685107379) (lf 12685107379)) (node (lf 16711885013) (lf 16375881844) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 115459861659686) (lf 2072701) (lf 2072701))) (node (node (lf 1324087980348203042) (lf 927851479636181027) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1564833) (lf 8855364989270316662824) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 114700) (lf 761945) (lf 761945)) (node (lf 3326217) (lf 135254024044626) (lf 3326217) (lf 3326217))) (node (node (lf 61026049777679) (lf 9297978747454954586128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9298239990318203011150) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1098969576328445966) (lf 68726792478797) (lf 68726792478797)) (lf 3277107))) (node (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407855654) (lf 7379535384781250838556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482325) (lf 882796797234806822) (lf 16443482325) (lf 16443482325)) (node (lf 1684415537923153974) (lf 15570108442) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1270064576834289691) (lf 819741997224189982) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107757) (lf 7896044219945569435678) (lf 8389107757) (lf 8389107757)) (node (lf 137453853442267) (lf 738665108095467528) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445872513899808129212) (lf 115460666966066) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57728185999369) (lf 981902372551442467) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 1107975676205760524) (lf 1810593) (lf 1810593)) (node (lf 3293463) (lf 137455463252086) (lf 3293463) (lf 3293463))) (node (node (lf 3288702993) (lf 9298239956233342550032) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 10805641224) (lf 52232104501263) (lf 52232104501263)) (node (lf 131957301805228) (lf 14093533198) (lf 131957301805228) (lf 131957301805228)) (lf 3473729))) (node (node (node (lf 114910844559497) (lf 3309943) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076626847213796245654) (lf 9298086840443081441308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 11946696754) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077753) (lf 107763145932836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 104464343359638) (lf 1080956277062393896) (lf 104464343359638) (lf 104464343359638)) (node (lf 4228341791) (lf 9371873817837565493278) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 9076536749378697986056) (lf 14832804045) (lf 14832804045)) (node (lf 140204578693311) (lf 9224471013028577312818) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 128105521160357) (lf 1144052852273938467) (lf 128105521160357) (lf 128105521160357)) (node (lf 1468220762757849154) (lf 7600959373956556062766) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 2023623) (lf 13288128524) (lf 2023623) (lf 2023623)) (lf 3490077)) (node (node (lf 32439284441139) (lf 7895963151853741735960) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 115459526115340) (lf 5436465169) (lf 5436465169)) (node (lf 17114734831) (lf 8781388851895389683734) (lf 17114734831) (lf 17114734831)) (lf 3424585)))) (node (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136882) (lf 7895918118056491204636) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157712302146) (lf 10805755926) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445818464107210014896) (lf 9002902903167637831702) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1252047979033116695) (lf 3408255) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416524441) (lf 8043537107742221467678) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 1126008769299300422) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 9076870031144286797860) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10773132750418740527108) (lf 1144009971319988270) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516153) (lf 7896026211044618059816) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 129751499767816) (lf 14967070879) (lf 14967070879)) (node (lf 3260675) (lf 134153707094086) (lf 3260675) (lf 3260675))) (node (node (lf 11068532865974057410572) (lf 8043492064049366286352) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128107132035269) (lf 8043735281518988918842) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 882795691481792526) (lf 136905372803241) (lf 136905372803241)) (lf 3506473))) (node (node (node (lf 24740152582149) (lf 3178857) (lf 24740152582149) (lf 24740152582149)) (node (lf 16443154597) (lf 6862972507520915324956) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 747687700647411745) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 1098968476816801818) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14563877015) (lf 1134986279256350736) (lf 14563877015) (lf 14563877015)) (node (lf 16845889723) (lf 8043591150937750011934) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 16778215457) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419804) (lf 134151559610406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282355879) (lf 1135017065582231619) (lf 12282355879) (lf 12282355879)) (node (lf 1548449) (lf 8855392010868080934952) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 10066509836) (lf 1056857) (lf 1056857)) (node (lf 3211535) (lf 134155988795496) (lf 3211535) (lf 3211535))) (node (node (lf 91277957943850287122137102) (lf 7896107262643771342864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285802504260) (lf 9372081014206750490710) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930605) (lf 1062947375842476046) (lf 68727060930605) (lf 68727060930605)) (lf 3473717))) (node (node (node (lf 1215997190170869775) (lf 3457393) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 135802102669491) (lf 7896044218846057807900) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 11141128230) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672215) (lf 16509747226) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958028) (lf 981871586225446942) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 9297996769550045495326) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 945830694041518088) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663423) (lf 134152364916786) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 89464347826477860678582280) (lf 1144031961552699459) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11953868501719538221060) (lf 7822347323339725979692) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1712289) (lf 1107976775717404684) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 8781713144053909782610) (lf 3424537) (lf 3424537))) (node (node (lf 7583703057) (lf 6715317487938654404632) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720590862) (lf 1098966828892192776) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129856929871) (lf 16375513102) (lf 62129856929871) (lf 62129856929871)) (lf 3178821))) (node (node (node (lf 936845490254913672) (lf 3424633) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3825655861) (lf 8043744272225569259548) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 1044932980890206258) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 9076680879959936892964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1318945) (lf 819749694678155308) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 8043744273325080887326) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 7305712368694143107080) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 127556503011396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789194545579406164104) (lf 6715299469142098378768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117661570236615) (lf 9298086850338686091310) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908841) (lf 15838576652) (lf 1908841) (lf 1908841)) (lf 3522847)) (node (node (lf 1378133375436873762) (lf 7600878297068635340824) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436416017) (lf 135250735710220) (lf 5436416017) (lf 5436416017)) (node (lf 132507191861423) (lf 91269531746326) (lf 132507191861423) (lf 132507191861423)) (lf 3490125))))) (node (node (node (node (node (lf 2483101701) (lf 3195219) (lf 2483101701) (lf 2483101701)) (node (lf 12483723443) (lf 9298239960631389061144) (lf 12483723443) (lf 12483723443)) (node (lf 14027448465) (lf 97867339808782) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 8560090973405255712790) (lf 1974385) (lf 1974385))) (node (node (lf 14228553880) (lf 3219847) (lf 14228553880) (lf 14228553880)) (node (lf 8120639541) (lf 9298140883638609985564) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 13154394180) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 115459727441956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 1080958476085649452) (lf 1319071) (lf 1319071)) (node (lf 12819325103) (lf 9371927861033094037534) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 9224173752363426136072) (lf 8523604059) (lf 8523604059)) (node (lf 1056881) (lf 137452107808836) (lf 1056881) (lf 1056881))) (node (node (lf 8560118009301034107016) (lf 6198808649475800924176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 8043618185729653817398) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361844068098120) (lf 1062964968028782604) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3326245))) (node (node (node (lf 9740205152083120300036) (lf 3440993) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134702591025331) (lf 9371657643955939688476) (lf 134702591025331) (lf 134702591025331)) (node (lf 14363033811) (lf 1071945232067444758) (lf 14363033811) (lf 14363033811)) (node (lf 68727597867093) (lf 129752439291926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100066162573463) (lf 711647908310794256) (lf 100066162573463) (lf 100066162573463)) (node (lf 67624059232307) (lf 7600833264370896437278) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 17248878696) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 108862791794726) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12080971941) (lf 981884780365135907) (lf 12080971941) (lf 12080971941)) (node (lf 466993) (lf 7600959370658021179432) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 8560235080896750436360) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 9076861042636729712710) (lf 3449251) (lf 3449251))) (node (node (lf 15906349229) (lf 8855193839290336739344) (lf 15906349229) (lf 15906349229)) (node (lf 128107132035209) (lf 9371927876426256826426) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255283307) (lf 1071946878649925646) (lf 8255283307) (lf 8255283307)) (lf 3359023))) (node (node (node (lf 24740957888517) (lf 3359083) (lf 24740957888517) (lf 24740957888517)) (node (lf 65425170161715) (lf 6862999529118679597084) (lf 65425170161715) (lf 65425170161715)) (node (lf 14295916741) (lf 11006148641) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982617780) (lf 13153894426) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 32437673631771) (lf 1134990677302861848) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 8043600158137004769310) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 1126015366369067090) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 7748515314347014651954) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 22542605918217) (lf 1135019264605519939) (lf 22542605918217) (lf 22542605918217)) (node (lf 1450145) (lf 9371909852132142661672) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 213004) (lf 1827033) (lf 1827033)) (node (lf 3408145) (lf 135255768875116) (lf 3408145) (lf 3408145))) (node (node (lf 16040583343) (lf 8855364976076177129488) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472298815684) (lf 137449759055994) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13429788191944845393964) (lf 1062957271447273486) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3522871))) (node (node (node (lf 26939175854093) (lf 3277173) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 9371783744745506291740) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 1071947978161569825) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 7231871364596804927524) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882915351) (lf 1134993975838007326) (lf 52228882915351) (lf 52228882915351)) (node (lf 12684992669) (lf 8855337962174994251806) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1044909887320080392) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 8781596032871411892274) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447402149) (lf 1117024657037197379) (lf 128104447402149) (lf 128104447402149)) (node (lf 14228717765) (lf 9298122878036193493036) (lf 14228717765) (lf 14228717765)) (node (lf 1958121) (lf 1071954575231434764) (lf 1958121) (lf 1958121)) (lf 3244315)) (node (node (lf 11879686313) (lf 6862900447727854010392) (lf 11879686313) (lf 11879686313)) (node (lf 130855844044998) (lf 90170758299660) (lf 130855844044998) (lf 130855844044998)) (node (lf 69826438324303) (lf 1126015363751493646) (lf 69826438324303) (lf 69826438324303)) (lf 3162439)))) (node (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 6641539521041959993372) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948553) (lf 1318926) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 9224173760060007530518) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 6420223629252828135454) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 13288874054) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979499) (lf 134151425392676) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 303139) (lf 927837185984806947) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 6715398561528040243240) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 9224254817156718952456) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 9003056050843736145988) (lf 2105585) (lf 2105585))) (node (node (lf 1532079) (lf 9297861653864642740240) (lf 1532079) (lf 1532079)) (node (lf 99135164195684672269221896) (lf 8855392018564662329398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712081641) (lf 738672804676943886) (lf 16712081641) (lf 16712081641)) (lf 3260711))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 12148170917) (lf 7822176177757792567324) (lf 12148170917) (lf 12148170917)) (node (lf 48933972369477) (lf 90168610816026) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407239156768852) (lf 137449020801046) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 117659959279767) (lf 900799095143686160) (lf 117659959279767) (lf 117659959279767)) (node (lf 67623924949019) (lf 6862972508620426952734) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885015) (lf 15973228654) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 9002902911963730853926) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10846928735012546469922) (lf 1144014369366499382) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1564861) (lf 9298059825442386935848) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 91262015356940) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 129756465823826) (lf 3178761) (lf 3178761))) (node (node (lf 1433647) (lf 9371729694952907980816) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 9298239987019668127816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 11140382734) (lf 68727060930667) (lf 68727060930667)) (lf 3506479))) (node (node (node (lf 9887797112474236461060) (lf 3195245) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 65425170161703) (lf 8043600157037493141532) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443449557) (lf 945846092506480676) (lf 16443449557) (lf 16443449557)) (node (lf 66528440148023) (lf 945864778902454298) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270046982769180699) (lf 981870486714081308) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094074909) (lf 7527109338470707314718) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 1126035157578367094) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345131228) (lf 8781541989675883348018) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112241161) (lf 1080977167783411779) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 7895990184446622285868) (lf 565315) (lf 565315)) (node (lf 1810649) (lf 945846087204503564) (lf 1810649) (lf 1810649)) (node (lf 3522833) (lf 137454926381166) (lf 3522833) (lf 3522833))) (node (node (lf 3288719401) (lf 9298113855443775946768) (lf 3288719401) (lf 3288719401)) (node (lf 129757137707204) (lf 801729253485199368) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104127393965) (lf 1044943972181000206) (lf 139104127393965) (lf 139104127393965)) (lf 3375425))) (node (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 7822347314543632957468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1125991177113255974) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371592886) (lf 9076545771971115532324) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798358) (lf 927833887449874467) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 8043708244528061857822) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 7231862342004387381256) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 8781713126461723738162) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121808009) (lf 1135043453861691427) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027664488512367419458) (lf 8043618181331607306286) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2023663) (lf 1044942872669356044) (lf 2023663) (lf 2023663)) (lf 3391773)) (node (node (lf 16174686377) (lf 8043492068447412797464) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 108862456250380) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573166) (lf 6125057705276382412822) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3293511)))) (node (node (node (node (lf 40133852209157) (lf 3490133) (lf 40133852209157) (lf 40133852209157)) (node (lf 64325255864357) (lf 7526983236581629083676) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 127554154201102) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 9076680872263355498518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1252030385236410391) (lf 3539325) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 7600815249972386922526) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1044943976006484038) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 9076743930354720194596) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29139809902597) (lf 1080959575597277230) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 9371729708147047514152) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 9224263824355973709832) (lf 14967070935) (lf 14967070935)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 59926403915789) (lf 7379409277394614468624) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 8043681238323460374586) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016041) (lf 107756703137806) (lf 16712016041) (lf 16712016041)) (lf 3408169))) (node (node (node (lf 109962438312073) (lf 3260771) (lf 109962438312073) (lf 109962438312073)) (node (lf 16443187381) (lf 6862963500321660567580) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262509879364) (lf 1318938) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028053) (lf 891802890870751258) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028833030774792) (lf 981863889644314640) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845873339) (lf 8855220868584682405918) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 16375619700) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 127554489745446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100617059377319) (lf 981894675969933347) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 9298086847040151207976) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 82465117093900) (lf 761937) (lf 761937)) (node (lf 3178765) (lf 137453047332946) (lf 3178765) (lf 3178765))) (node (node (lf 11142112670088899641358) (lf 8043618164838932889616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535388872717) (lf 9298122900026426048596) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1125991174495322126) (lf 68726792478765) (lf 68726792478765)) (lf 3309875))) (node (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 7527109337371195686940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416773) (lf 891803996489564198) (lf 16443416773) (lf 16443416773)) (node (lf 1684412239320891446) (lf 15838576666) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1286173) (lf 837756396606275614) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 8043618172535514284062) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216338) (lf 801715503818178568) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445872510601273245884) (lf 127555295051826) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 89462576903014139050622984) (lf 1080981565829988387) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 46734143692805) (lf 9297969755648862617644) (lf 46734143692805) (lf 46734143692805)) (node (lf 1777873) (lf 1125990074983677964) (lf 1777873) (lf 1777873)) (node (lf 3326231) (lf 8707908153360427843666) (lf 3326231) (lf 3326231))) (node (node (lf 7583703085) (lf 9372080975723843518480) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 945844441561317384) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554371571884) (lf 15570108430) (lf 138554371571884) (lf 138554371571884)) (lf 3506497))) (node (node (node (lf 96767761850504) (lf 3342711) (lf 96767761850504) (lf 96767761850504)) (node (lf 9076653869361651826838) (lf 7896161312436369653788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 11946434610) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 8560172045895129923620) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122056529404054) (lf 1116985074618228776) (lf 122056529404054) (lf 122056529404054)) (node (lf 8523341883) (lf 7896161313535881281566) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 7231871349203642138632) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 9224480020227832070194) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447385737) (lf 5756068777307456864272) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211393167559) (lf 8855337970971087274030) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023591) (lf 1107994367903711244) (lf 2023591) (lf 2023591)) (lf 3522845)) (node (node (lf 11289668611578937106466) (lf 8043537104443686584344) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5436448841) (lf 141301337702412) (lf 5436448841) (lf 5436448841)) (node (lf 16175194319) (lf 9002749780780306956310) (lf 16175194319) (lf 16175194319)) (lf 3457353)))) (node (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716797751741530148) (lf 8043492070646436053020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1522266157846519874) (lf 17248206870) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445818464107209818288) (lf 9076689879462610255894) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100615985504407) (lf 3441023) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622825) (lf 8855193846986918133790) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 14093533217) (lf 5973385289) (lf 5973385289)) (node (lf 67627146502203) (lf 9076897052742051069988) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 99517413531813) (lf 819754092724666420) (lf 99517413531813) (lf 99517413531813)) (node (lf 516145) (lf 8855256902879259574312) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 130851011411976) (lf 14967038159) (lf 14967038159)) (node (lf 3293443) (lf 135253218738246) (lf 3293443) (lf 3293443))) (node (node (lf 11879686309) (lf 6862945479326081286160) (lf 11879686309) (lf 11879686309)) (node (lf 114912455598217) (lf 8043744288718243676218) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 891802890870751246) (lf 132506789159081) (lf 132506789159081)) (lf 3522857))) (node (node (node (lf 42332338626565) (lf 3211625) (lf 42332338626565) (lf 42332338626565)) (node (lf 9002857885867424759972) (lf 7600842270470639566876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785989) (lf 747687708901818404) (lf 121510330785989) (lf 121510330785989)) (node (lf 138555110105300) (lf 1107975676205760538) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 119307280507017) (lf 1134986279256612880) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856947) (lf 6863008537417445982238) (lf 16845856947) (lf 16845856947)) (node (lf 1794139) (lf 16778535034) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 135251071254566) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100067236446375) (lf 981896874993221667) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105533) (lf 9298113868637915480104) (lf 2105533) (lf 2105533)) (node (lf 1056849) (lf 945838390622994444) (lf 1056849) (lf 1056849)) (node (lf 3244303) (lf 135255500439656) (lf 3244303) (lf 3244303))) (node (node (lf 11879702695) (lf 8043681215233716191248) (lf 11879702695) (lf 11879702695)) (node (lf 12249124504285802504204) (lf 9372081028500401651824) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722466349) (lf 1098976173398310926) (lf 62129722466349) (lf 62129722466349)) (lf 3359031))) (node (node (node (lf 1216014783430656015) (lf 3482023) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101717107859607) (lf 8043618171436002656284) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470535) (lf 17248337958) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672183) (lf 16778215450) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120958896832669) (lf 981871586225709086) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091067) (lf 9371783745845017919518) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1107960283042775048) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 135251876560946) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 89464347826477860678565896) (lf 1080983764853276707) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11953868503918561476612) (lf 7896134299634698403884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445732885817342951584) (lf 882803388063301644) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473689) (lf 9076870056433054236754) (lf 3473689) (lf 3473689))) (node (node (lf 11879702701) (lf 6862891440528599253016) (lf 11879702701) (lf 11879702701)) (node (lf 12322920488879407095822) (lf 1107974028146950152) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129856929839) (lf 16509747214) (lf 62129856929839) (lf 62129856929839)) (lf 3195205))) (node (node (node (lf 12147990681) (lf 3449251) (lf 12147990681) (lf 12147990681)) (node (lf 3825655849) (lf 9298122869240100470812) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 1107983375673507890) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554777) (lf 9224254832549881741348) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270367) (lf 918828887084204067) (lf 270367) (lf 270367)) (node (lf 4228243487) (lf 9298122870339612098590) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 97865662087176) (lf 16980353181) (lf 16980353181)) (node (lf 9445881518900173848766) (lf 129755526299716) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118009301034123428) (lf 6862873421732043227152) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 7896161322331974303790) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 15972810764) (lf 66528037642313) (lf 66528037642313)) (lf 3178789)) (node (node (lf 102816619602099) (lf 8043618169236979400728) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 10804740110) (lf 7583965201) (lf 7583965201)) (node (lf 17114718415) (lf 7748380190965030502422) (lf 17114718415) (lf 17114718415)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p35111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebe20981f100f90eb61d68557075d41f617586d4a0f71024277855e8c1b1c1c3065079882201ea83bc63d09ee1b4a83ac70b053618e4343507385ae1b0a838c529062e15a437f506f8a8a15241e6504b8a86412c078506d8b9e0da206ec105008613a406e4fb182020b4c02080dc819f000c7d880cea0d711242145069851a12a43a5c5430e9602ca7d6cfad026540de082828d095240dc03850678516057a832c8610e9b20b43a6505f83ba0ffc037504f88ae0d9a533c4eb209e299c3624ba788fa02a2544c39906c9299e44a8775905a1dd2513c399006d1df63be8a8914ce0334513477da0be2b7c0648ba68e5b1cb43be50639f8a183a830c3990069417e06580c7160d416e1cc80328e4f2244393905aa0bb07fc160505b902610ca82cc0810071415e08080dc8f37217c3cd476f82061dba82ac32d016a1f4c3aec87f0eb9414e3e9832ca02b40541965039820640e240bc75d10fe1d22395c72b102d1f1e39687c68f7f226c3df4761905a1d82828c1d30c1d413e16b80dca05f18a4817504d8e56040c3b080b6a0971de441150498a861d2e3ae887f104d1ca6394874aa08f21643bcc89b0ef140a681488128edf02dc3b780dca08b1ecc437c88710dd410e0b281268e3b1c7400141f9822207e2820c0b901593dfe0878f7ea07f115c1b447bb8f76223c43d4fc1874a0d923a7c72d0e9d0dbe1b78f799ef215923d1cfc10f4520c641885648edf1dbc447875a90bb1ca442e47f790be1fda3cfc72d0f3d0f1e1b083c6a07b0ec481dc579030940e603990378e921c9c3ae80b6a06b047c0d650339f021f9a818c1dd07fe183a817c2d10d8940b616b84eb0cf61b1443d888d911e2232815c7850fc720843f1502990fe22423b1c72d0ec5409e0178086a04b047c0bf47dd8aca1f744428830a047107c404c0031012215c38e5021804e1e24397c8850e5d3eb63c98fad06e5407e38485250abd407627980dea0370c2407d50198b3a1a2a80bc1e7023e05f251dd01705960b1c51d5017946e0b54532501590fa1f4a805c40920152c8e59180dca0270cdc2a580faa023150c37288991045403e08482dd060a0d32806c42709a1402e1b083aaa013152c2a6834ca00f0d8427a83c88c471c3c3114b7589da13bc1b447d18fa20cb2570c6090be12ac6570805900ae2ac2570cae100aa2dd27fecffd06594016396882e90fb1c9c43e4b238a861dbc4478824961f2c8c1808b0ea007223c3d150018d4e13527ffc10909fa037a408c88f102120ae395882b0a851ff641687fc9ffb1f3c44cc89b11311d963b28751910e1d427fbc32d1fee086a7fdc88f0f753fe61968ff78f76223c3e84ff589721a223b3c8710ecd3fce15d826104113fc62d0868a97d32fa45f3834c9fdf047c7f6c2e1047d03d608380f49fd70d841d94fe98a3a13427f3c4fb0dad3f96083810b13c93f8e11a8163024d3e6e7cd87509fc308bc1034fdf896e3f6a7eec22f0105031608584bb01893f6e08580c49fb3041c18480f49faf01847eacfcf0fd53f4e0308fd18f1a3f3e438873e8f93226c3e446e98e0214443744fcd8e021ba27e5c70309d60cb406e87d11f93223c3b74fc78e0e18347e2c32d10ba217c3ea4fc3888e10a27e0c88f10b5206e44d881a9f7f21643ffc89b0ffd2136442884c9f7b08f40944fbb8f1604c2419c8330ac93ee63c7875390ae1d4a7dbcfa906e11fbe41087ee8e331c640014fb5848202ba7d9c77f0f113ec67c387668e43000c38fc7210e3d1c9639287929f5f1e4c1ba8fad8e4a1fc238bc71706a21fa41ba4f9f86a63e7a7d5c0e301aa01843b2873d910e1cf27d3c47d015d07de0fb870f0e161c247d38605031e1ab27d4c7ef10421e427d3c1f70ab6152c7d2c57107c93e8e07080ae9f430d4c2318f9f86ea107c7cec7e91f37221c40341f78e161c240fb86aa9f330d7c389c7dd0e261c4638880029f27003c08e4b5782222d5a3c3c7250f0d10761a9841c900b3e044024f7b80063dec08e41f78aa6152c0fb84d098f3044463c480b9042202a41bc565083a20dc7c8c85710111e2e2b2878b110e20ca7c4c353083e07f465cc80b10421eda63cc1b50269307e0a4813296a7044412583458aca3e240fe41f78e161c2435682bf18f21c2c38486ad057e3e4c1a281f704163e5a0fbc70b0e121ab415f8cb11f260d1465c84270b4a0a8c088818d024a05045a98c1f08fa11fc7b78cbb04963e440fb4b53822209245a94cb99f260d142108f9519723e5e0c681289f2b06340924f8b9ee21eca65cc20b054604443868709028232e4337824116a72d4c0fb4cb9822232ec12581f983f22d4e3d987170f1604ca1a2c345067e3e2c11f8b5296af092c0fe4b55906e15925a9ccb90b5a0cfc1a481ad0aa6156c1e6870f0e1631345f98197042a2d4c5aa85bb16ad3e4e15181110e1e1c2c65585d3032606946268f8b17e6002c65c82151f1e04743d8877f910a1dfa7c8cf890ac93e3e10a81fa8e6f221439b4f8d888e02227c5c70d0e16112431f4f89906e1ed642b87b49f0f21c438c4f85888e0da27c1cc4d0292329a7c0c8850fb93dfe08d8f7d80063dee3bf88850e213de64198f77910e1fa238dc71b106b20d42b24f7588fa10aa7b9c87110693dc6443878a9edf0d446494f6d822204d27b5c11303f13da61fd81db0b0618327b3c3770751) (ReplayFast.packedGroup 6 0xd9a860c4cd099e157a85fc6b10dae0cbc37f50bd909a20c285dc71306b542e61058f6aa16f1fbc1b950b58db21962859c6090b1542c6126909ca15f0e941b350ad84a20272855c39906cd404e0a39012a153001c39050a784a23db2852c77b0659299e53388749ef33de41b950a3885a0da2850c4af0d0d427e05c8036a13b08547b5509b86fe42662168366a12f051c4d750958cae16140995093854642461208208a11f0dfc82f8366a11b0e0c1b9508b9f961b9a844c38706e5421e3398632a10b299c2b2507d86ca0da41bf842d20f30dcc83bcf9d083541ce0048720a0e31c84834c7b71ed5417e216841aa0a312f40435031847204a2817c20b03f540b61bf8372a03b3dac216901b8416190a80cc38506e5405e0a89013800e0462805c41b19723daa39cc065000a1c6439c8050a00f09941045005801604627fac83310de195a7f8c43108353fbe05c80849f9720ac4514b238ce6090432b4a679016106a513c7151eee0dca44dc41b100a0d7a447c24110fd221e305888590ba209243fc659083e1b6425f86b290e302e4513486782022c8a432c3fd2115217e081906890af040453348518e0640b2425c1011f951c2638490709093128c846482d8e0641ca410c705205d200e38390508e1b1c3480c47db8e1a3fc21acc34f06b10d7e1a7835e8cf71c1433d46798e0a19e2372c7010dc91b9e38086e68dc31c0437046e38e021b8a1aec34f06b90d6e1a7835a8cef1c1433b46bf8e061afa08cc10f02310dce1a88372823b043c08e411b821e046a039c10500e501be082806e8c1f1c1c30740b7820602da059c103016502d608180b48d831c0c36046c58e061b1235ec7030d791b0e38186c28c171c1c30547778fb61dda3e6c82d10051dee416877a80071f3400147b98f9a1ee23b6c7cd0ed91d5e3e687568e6b1f3439a476b90421daa3aac8210ea91cee410873a8e672084399482990be20a23fdc85f0ff51eb642f87ac902721fc40947f590fe1fd23e1c87f0f85209e4478826903f223c40f47f9911e1fe23e5c88f0f9516ae44d85aa903b226c40e484790ae219a3b4c8570ed120fe43888508e7321c439c483d910e20fa398c8870e6120e64428864905f221441e45ab908e16aa414c84b0b55209e42485aa8acb20e42b24543905e150a412c8290a85208e41385428faf20942a147d59046150a196c7d706591c8e3ea832c80071c8c00147158e2a000a20dc3530835107e1a9841e81df03fc0774071820a01c27c7c1131f1d07ee08981fa82670444099412f822204ba098c11102610dd61a8837481e303fc07843fb87f642227f3c70921091c2e38590769f771c347fa4fb78e1641f27d7c10d210d3e8608690789f27041482f4f898e0e40c27c1c4b320153dce084901c9edf041c80d4f69852e405a661c409200d32ee3858fe68e1f0a5c7f74079821a01e203bc10d00ed01f6086807c80f7043403d40df8212037a07cc10701f1188638786208c3f1c3c30f461d8e1e187230dc70f0c3532c63838f688daf1c2c36b468b8e1a1a2a37fc7090dfd1a2638686888d0f1c3434346858e1a1a12341c70d0d0503de08380f681f7041c07d46fd8e121bf237dc7090df51be638486f88def1c2437b46d58e161b52369c70b0da51b4638586d08d9f1c2c36743af821a0eba655c2e71ffd1f4e19687d30f3321fc3cc47d9865a150c80287d88f9f1f3c1964c1f865a1f6c3ec48558222307a1f5c5651ee621521f3c3eb0a920f9a653c447084d0d2e2d4834a98bf0d4462f47a791361e9a649cf770f01317e0888fac83fb044c12081fc989b044c7c44c3b87ae3e82351c5a90db61a8a609cf770f652fce7e98f6c8e8720843a14b7b88d20dd25b4cac500ae26ca5b0c6730cad2c36120866e9617195c3f6887390ae21ca578c10f1f252ae602c805b13352ade08981fc86e30d441b84a3f841619024e5c5a516a9271e42987ea93570d447d78f6c91130d447db8f6c90a721c442a483b9ee21f7a3c9c7930f9a21142c646a38d461c6e38d8888868b044c1a24135826a1c7e001871f0f211fa62b280030e3e20e22f9c265015d156e1a883750aa7000c3f488870e29152e3c5813286971b6c2f94349910e214a19fc83b0ac90cde5ad869316d107de2ad854b03ee3e941f441f7866e07dc384870b0d5a0634609870f0ba6063c2a9833f0696037c1a4855b00f618145f98cb118be32ac2b68579194e324c30483d714e62d8402089c6866f0cdc38787090ab6152c2b883e50c0a062c38585d3035e3dbc2b989ab0282330c62f8cab0b4e26be0888fba93570cdc38787090ab6152c2b883e50c0a062c38585d30aa6063c2b9856709aa0d2c809833f01be04945f98c3b1986317c6558c4d0efa3e0c0cb8b0d0d262c2a19bc5530a9613541a59013067e037c1a4855b00f61c2419b83e91876330c6098cb11356063c0e4877d0aee1b6c65d49ab8e1e1c2451f89cb18be06d44d689ab0bc226ba4e5c7090af215dc6498cbb07ae1b6c4e54a3f8e1e1c2451f805700b22adc2f08ab89567015c02c8ab4947f2acc02a8a3f01922dea559c70f0e122bd457885e315653e1e55889ba8e7f038c03080031f0e1cfa846c101051202da845c01d03aa010481c50898e0e076c2c1860ea10f07a403d50858a361bfa841c521091142060608086a0ff098c1048309014d)) (q (ReplayFast.packedGroup 6 0x62c458494d9fc60d32469d1f51156070c0df91d723a6058c46948aba3ea044c2b98579115624d66dd88ef9db60f5c76448aba42e47d42b991d7115606440d2819f0c3a15e41f3811311de3b6c4a6811323f923be30e894d23ea475c0898eeb1dde36f448a921b114e01dc7d08165126a160c477521b862e14a407d5219885a021a8fec6091dad243e27886d4915747d48e988ab037e070c0c488b111a747f41a648b1a3ae47d40b18235024122ae8eb91f51fc647d48eb818d115604940b0816500ed22ae0c691f523ae474c08981250252058416c834d061215e42b983e71b76229e45588d911a6229a455c90f1156016c458490f80aa234c48752178ada47d290ac1a50ba9484e1c1835a92db1a4c34e8962922b25b490989150bda2532909c5e30bc2243a908c51b0d521bea4b6c95312da179448d520f8a2e157c25684ab06cd477e28b91dea41b06942eb520b8a46443a469c05900ae234a904d13b0d81481e0318034a40b04a414b8124a40708d4900c173024d47fe1c4835aa3fb475c818c1a3206147ee0328026881f103c31051f985ca46fa8fbc16523e122f635b890911a2010445e51f58226044475151f389ea157a8f8c12505c2049a4b4c487015925060d1833b065e0644094812503920b940b391be920b0b9409443cf88020fa21e5c3cf0aa20f2a47fc905128223fc2de8944920b24142df85bb1211241648285c112d147be1c2835aa23f149488f51ed80aa23028f5c673238216328f4c4770855479e1c1835ca3cb109c888842a8fa7043c088801b05121f4c0ab51e3882647860f8807aa3bf12b483d51dd85220b6a052c30f014a148c07c51db8a3a03ea8ecc57907cd475e08781131ce50b6e0f382db06994756086810b23a945be083810b22dd47560b28030a3a7474c7ee811318e93f76084810b1fb9474e0878c48a3a30afc26951cf900a10727cfc4651f3d4736084810b0109280e08681070216280c4c0805713d9472e086810b006147261a88a90a38f174c2ea82e5238b13ec36951c3880a17f40f28620a3831fbc42151bf8bae174c8dec40b0c41158e2b18561000a1c528ddc44706d20d9c21384290746145c83d51b9881e186a8dbc52301ed46d604e837523671d5c3f8464f9ee23ddc1b9864f0265459e0079166a36304441249128a35f198c13c51ad895e1a228d5c4ab084212328d4c47f084d1f6e14f87daa34f400c0ce51a5850e18a433b51a383ae182a8d0c521062219ac37d519f85d2173c36a519d829e16348a98132a33712b425d80aca333164431151978a463dba8cac0c3074600ca8c9c4ef09ea10a28c8c089010a0a647ed50f58c2217520fbc1f721e943060fb90c0a0f707dc83d500f83ee403a2afc1f70abd0d360fb834ca31f45cc5824b73819229925b8cb7116e61a445b7518d8fc621a28c5c80b10d140ae007835d2056046a8c4c141024d404628a83032021461e18186e6a30b1d4c04b489b8862226a8bdd17b06bd42ce419883d2165278650e808f13c12776508809113b9460e44c86e6955329b457580c717312a8e5058aa901962a8a8c0c42109a145fe3948772a2fb05042c6517b821e1f722a5c1110a952c760a781309523044423482511f5927c65488b1d012227c28bcc2491ed545de339860912cd45d62438270a2e72e940638a86a2e31cf402f516f84ca029a8b6c00f06b50fae1f5834aa26f10c41ae4653a26e194a8b5cb5522d31ed47b5516786ba40ac899476581c603543b2809ca2cb04443c58c7895bf1a4456f51638892109a1b7c64b06dd3fd61268ff4a2c31924372515f82ca00da329c6db0ca542f685e85c6a2bb092c4d5515b801e0d7a8acc1490261455e0b28124a25f44bc0fd51559f6604c28a9c72510894546120914f84160812873c14121cd44f6087800f227945367c0835ca297449c3055149a0ee0dd28a3c6730ca545160718060a2871fbc1b851418f6e2ada89fc1b5026144f63ee835ca27722343eb51398226159289bc87316a944d60888834a267003c08c51318bb61592897ccb9083944b63c08f71026544ae41e858ca2531c7c099512790ba2282892c75d016d4136826832ca247116c85b5121a0660dc236ec1dd07fe0b5c2758101112a218436186c50c16183c33a86dd0659447e30186fea23b0a54344511b820a209441187290eba01c419380b6a23301ec03c81ed006d445e06f82e3010d44562a78547096e12c4806511389f20b7616e80dea22313b426a510f862603ea886c6730b11442e3388656a213202c20f510788c60dd2882c28f04e5308e6118c210699440e44687d0a203119c20d50ff80b201c287ec24b026543ee1288132a1f310b421350f7849a2ada87ac2e103be0d32879c6b50c61432610590ec97ef1acc35684f121912fd65fb8bf5069943c6339858c825f092c09750ef886218d2876c24b1ed518c63398630a1d7102c31150e983d6187a873c20b024d439612590e38266050485c50e190e61e3a85cd0b9024d437e05c8086a1bb181c2c550db8d76137c3ec50ad88ce42b286cc46306e53ff67fe86e6a1af0a5c0c250d584620812869c40d1f5d434622d841aa19f1ed438e4f7d9efa0462866c6b10d5a0c447f350cb8d661aac16f86d6a1930b9436b4279852a1a1a13ac279066209d2863c14f026543161cb83648887110c21450c3888e) (ReplayFast.packedGroup 6 0x192437f911b00aa015c521911f14e1446e2ec8109037618045214fc780220ec2499c1090cf22a1c2aa833d113f1acc36a46e38aaa0cf436a86b30d73153419a856924b919e60838109143e0bd4086898b06de157435a82cb22362a1414684a90d721abc371857d0cf207540e881dd1472290c54185fb21d119e635a86af09520a343818109021a262c0838a1f0a9a03f419a8c1f0f9e220c43187a70cf2192437f85d912663f1c54185f90bf629c4521805703751b8e35a828d09521ae43578703021204344c5854d01fa15741a383350c462a0c0ee83ff183e0cb444187610dc619e47e386490bb21bfa371c89702120d1c2ae862315060cdc08385550afe29a437186bf0d86189c2738a79078e2aa2371c109068e15743118a830afe29a4086898b07fe12a41468703020e287c07e85bb15521b8c2a1887d81ce02ca371c1090aba155427183c714f11ae63818109021a262c0838a1f066e153407e855d068e0cd466586e30df61df428a86b90afa188c54181dd0c123ff235cc1070212287c28a8703021a262c07e887d150607741ff8c1f0fb2220c35c867a90fb041c0848a1f0a2a1c0c086898b01fa15741a3861f0bb21b9c44f88a3114a21f460f867b03a21ae4521882b0bfa0fd453846e38e060424086898b066e041c07e855d0c9246942be867910f2220c44c8c1f03aa07440ee8a3914862a0c87485fb0bb21b8c3be51a58c920cdc6658703021204344c58559020e03f42ae8555068e188c6648a830c1207742bf85810b7616f460f8a6914622aa451c88a511061b8c33b925f234a1df43128a7914921c3c1b08459041219ac215511b85961c0c35a81070212287c17a810d13160dbc19b8559068603f42ae834722361abc3be8ccb24f2188c344868b19922a0c32486250c120774371889d114a223460f86c1050a138c524927b8c7629e293cc337021204344c5927717c2007400d8a690b4228c293bc10d021649cc2d08030a4e704340858032a2371ad42a6833522361ac437d511b8d6a041c0848a1f06de0cdc085865f0cba293c055808f0d6230aa19bc54d066a1a3419b8c998df615bc37e4b9f821a041c4ca81dd15b1298e083810915b603245314b73820e04245b94b71821a041c4ca83ff07ea2b642fc8ad093bf041c084810b13be03244f349ef950a031c58149338bb20434084898b102e0fd454185f914e11a3e06384eb16090dbe0838109021627bc06389e2866f155419e868d0daa043408381090aba0d1c085877d0e0249bc9368ad7136e2e9452f89ff0a2a13ac939836f03aa07740ec81d1066e2e845928b7121d2188c2ce859f0bfa2e8c5cb8b9b095200741fe805722350dbe0848a5f0aaa0cf434686d5174a13ac16b810715ae1454181810b13fe04344db870101fa15741a39277065a307c45288831f9a192493c8ba10c4615f41b78ba30b362e5c1fe84a70fb10dbe0848a5f0aaa0cf434686d5174a13ac347810715ae145408589ff021a26dc499870123a603f432584a9173e20ac33d83fd07ea1adc5cb836f17360ddc64c527981fa307c431810b13fe04344db855906860ffc40b87d90afa12a43448ba2a4ef041c56b85150606042c4ff810d136e1c042ac834301fa0a24140828d050a2c945c38ba3170a49d45d083ff24ee1a2492d86490cca2e747e68b9f092e3f2a93bc57d0b4218345cb8861094e20aa93ac55d068e167431152738aaa0cf434686d5020e04243be926f24da15342ae83470bb2187c5d085e107d22e6a938c0710e521c8a852c08f05024294078526f820e042434e8693231d49b608381090d222dce5b98adca4d715342ae83e8a4d30a3c13b5267a4b21fc41b85265862a18040e485770dfd369671d80e31b49498e15a8206a4c3040408280ff130a00ac50a4f7986a20e0c7bc525f8942189c33b525d8ace1bfa92dc29b0c761a2a228c44b08a2157a92cc111000516de2db8634a4af038c04b4faf9f5e101c2098604a4ab1b1c358525389de0f32928c83d0f01493e2fb84050c41493606581faa3df00248f7524b885a0222907c4ef06ce102490751dd860a04a48ee8126872b0e541b352498b4a20c28bdc34f22f5491e41a885315c120de1a98836a48b3aac2d28eac8e2f1c5c4035005832e40128bac343020e0cd408580a722ea02a2921c2a303f527ae083810b13d6024c57652419f520dc27d9cfb302310e6e1cd817e974f041c0858ba6a17b1adc85e523f81661d74829523d85ae1b0291dc5590a9a15dc2bc8490a473015460050cfa19e2ada8a6d14d0fcd48de216808aa46b0e241c18bd2a4670e24339835d1ff21632918c22f024d46062768517230148be263841ea45b00c401b84111f5d26064cd808f130148ae1eb838306e1205e0ee83ff0c19124e14684a9016a205c038448f8926151c2475229895a1222913c05505fe03c2912c29103c204dc0c25223851a19da910c52901f1487e1a78ef8814b0294104921d9fb20c2407d84792439029618780a501f6487628e842aa42f131c20e51fd8a8a15441f441ab835606a41a651f588362016402835ca3e30c44290866b0dfd475e172870a9ff31f8c421421f9ff2087a8afc40f0c42104c01a506da0da191a777c4af0d053bae39780269b7b119420d48d391620a6409348b180623e848af48aba3ea22ac0df91d30386475c46991f1069a))) (q (q (ReplayFast.packedGroup 6 0xb442518a470c76296a424c55d068e3da20dec1090cf203242ae8347037a212453041bd8f92042433c80c913be0cdc2ac854d0686041c19a810b202221e40de8a630cbe31f452580ab011e30ac375925c837b176408681090192262451e805507fe077438388cb0a12277c8e980fd0952297441587d50a861ebc43087790e9e06f4306922700e21604047813300261c7a52ec1090ab20cf42ae855509be136c2608a6514b61b5c2b38571182e30542bf84450752295243cc679019204248088a3d0f9204344c4850913be153419e8555066a1bfc37e8c230c92298c2548c2909be299436b86252446199c334887914ba292c3bc8095244d40462a6834724c930a633c89df09520a340868109019226241ff87070a1203f419e85551056220433b86250dae1ac2611c54d066a1bfc0868109019226241ff81dd0e0e14244ef8343020e03f419e8555068e042c32f8c7d149602ac52e808f0502309424e8c270c12308c33e86d71852436c5b947c9821219e4064810706060bfc17d877d147a48dc52546798cf215741a387c917423da630f8b038ace188a43ec515230d1f26085867913fe1f245d184a9051a21f40848a5f021a26dc0838ad7068603f41a381dd07fe2c0c07682cf05a603645c28b5b2072333e008801b164a047c7b4856d030d2c0e08589ff021a26dc0838ad702120c0c07480e505fe0bec3be849316de2e1c35c80110036489459240ed81da0ffc0ee87d9065a036c3a687611f26038c05940ed83ba03b242fc1dd09520a3416b885f01db03b4073923e90bf0b5c27583ff03ba12a414687d901ca217a3e4c87d0cf2042c4ff810914be04344db810715ae0cdc2ac834301fa0cf42aa8ccf0f920a241408285164a2e1c5c292750cbe2e843be83ff0a2a2c0c36b86870fb645cc3248b9709d6129c8084b03821627fc0848a5f020e2b5c07e86250c7618e45ce917309ca128c904487d8cf2041c084855d068e1c1c3808ba10efa21262fa861e8f9319e493c8ccf0f92042c4ff810914be04344db810715ae0cdc2ac834301fa0cf42aa8347065a1f44829876124e222343cc8b9710fa2c9400d8849173a2c0c36b868b22e615f42cd84eb105a057c5d081150b7a06b45ad487d8cf249e466787c9021a26dc19b927510fa0ffc5d05279820e2b5c084830305f61df432f8b86999f042433c8a5f020e2b5c19e8555059e0b5c5c28ccf22e521f608589ff0212297c08689b7020e2b5c2ac80fd065a1f443b0888d24e22e5c3ed8b03173a1394251887d0fb149c63b084a720692c0e312863722e613ac36047c9821a26dc0ec81dd164a49d45d04679866e043408380fd02120dbc33c80c7059226743e4852f0a7a14d4251849d094e12a457c8afd15ca2c0c5e18c7d0efa237c8338c1f03b2077454e911b1601419e2ac810705120a1454e8abd0c761f6a46fc5590686041c45288970dca192434386250c6e237a63ec5590a9a0d0c19a865d24b92f0e083810905e20bdc5638a878cbe1df23e4c1070cf2031c086899d05920dbc07e81090f922a7400d81d9051231f43be8a8716021c1c1ff893305e22b1c32f8b030b0240e414481d90036041c084833d068e010455180b7035a1d7c08a879b20cd24ce1448932950f0434083899d01fa15741a3861f0bf22a1c5778ab507ea2acc1798bc324e131f61b78289021a041c063899d059203f438082f712651f260838679018e04344ce836f066e03f4084833d0aaa31f43e4831d05020a341428ac716062af493a8b0107fe197c3be86df0c92199457e850d0dca228c415868f199f18e436b46df820e0424063865f0efa04344ce83ff059215641a180fd20ea1a2413c868f160a1abc2be8625199e1b04449889510ba20ac36f88168cbf15642a68343066a197c92ed25d0d111f2633c80c7020e04243e482f305e20bdc55a8ac7246e1df292fc54d066a3f2a91bc54d066a180488fc6690dfd3f2e35886fc950f15741a385fb0c3d1f2633c80c718fa0434083899d066e03f4084833d0aba15541a387c903a2077455a8b010c3e446c2ec85fd0bf62b94577877d0d660ff428886d50dce1a3c7e547c98cf2031c63e810d020e2674164836f066e156407e8c1f20a6225c3ae903515ca2a1c55e87c916061f6c31286390d1e237e3608b048f9319e40638107150e2af41b7810d133a03f463e82c920a61d74196903515ca446c58087750f9e1f2460f8819112e237c8e9833d0aaa447c36b86250c7a2be427291a4950f03f433c80c718fa0b24829875d06de2a1c05b51a5816e037421c80132175447e33c82c9018e0cdc08381090d1e2c1441686c10c5216f43128abd15461c3c0f982b2a23715741a3859f0c4540d600e80b698fb041c3838705160249d45814a87820e19e4063810d133a0dbc2ae8347003a2b94543870723322c02543c679020e031c1b7810d133a0074572820b059203f4084855d0aaa0cb43ba80dd15522a1c1e38af8950f042408592368dc7119420f467982120cf42aa810b0cf22a1c36b86e3150b18e431b808a9267006c0ec904c8dc7155419e81090cf22a1c36b8107143e0bd41b7855d068e2a143718623150624cc88d82c7058a0a9451c8a49206a28c42c08c7d046206b281ac33d068e40d288dc109021a262c0ee84a9051a1c143128107143e153407e8335183e1f3c44187a72446) (ReplayFast.packedGroup 6 0x6f492a86250b5a041c084810b14961df454281070212284c1818509021a26244ef85590686042c5b9926d09be1af444588931132217437286e70c921764344857d1f1229842ce859b157628aa583c1bd24aa189461b85ad0ab20d0c08681070212042c06580cd130a2764525877d0d3a141c17b8b01144a0b2c35f888b1126226442e86e50dce19242ec86890afa3e24510859d0b362aec5044b01821604245424a91820e042461b81bd24aa292c3be8a1f05ea0dbc31280fd055249bc157863914920a143e88ffb04392a0e08381091506031c58049bf820e042461b854d066a1bec3be855906861a241b781bd021a042c308859d0b3600e456f8a91003600844df4adf820e042451880c715392afe5328abe95bb006c144807301b2307a55fc55906861a2408689b7021627fc0de86110b3a166c5928abb8072006c548cbe117be1b6c5ed4a658aba0d1c33e8a5d8ade1882525c54d066a196c37d4879986e21e45d149ef986e041c084918e913f3e2c0994887834a064243cc107021227ba425cc37020e04245c38abf0192292a424c46320f9180e301925e9047116c054470b83ba182a370c1dd07fe221a36ec2090856099491d46b98db6196234bc233040d19e6103870b085119a68bf80728c4705dc09243db8c0649aa1e3c3490bdd0cde2d390bc86370c6c34b8693160d0c6e56f8ad6837b30dc2ac8343021a041c07e8109067a155408583370cf206f406680cb13b226144248a210e0e07741ff831b078e17641ed877d0d660bdc36a86e7144a2274450889909be0b2c446885d0faa1b0430684a90c4a15f43458a2287b70f1c0848679037a033408380cb10920f6c510461fa24a208a2d7c88d0d850f6e084810d020e26141ff81dd0216276446491d30ab20d0c2b385710ae615bc30085ff0d12283450c8a2300b230646058c17180615fc2c0864f15221c540098492878f041c0848679037a033406588491442042c4ec854d066a0f1c37f86670ad219a40558a1d1422024c6138c250c1230821e3c3c70c4a0c6c0848679037a03340868107019626144248a2107fe0774383810b13b2232419b91d301fa0cf42aa877d0d660bdc36a8ccb199a289430484df05961b046648895112e15b42b5882b183e31bc64e849d094e0a241408fac878f0c6c0848679037a03340868107019626144248a2107fe0774383810b13b20cdc2ac8343067a155436b83c7144a1ac43be84df0596332c66682f70c120f6c66484a90ad21a1c51143db820e042c08489d90ab203f43ea87d911320a0414686e51422288c3248278878f155419e86d724bd0c6e33c81bd019a042408380cb0a9a0cd42818507098a141450e877d14320f8c0848679037a032c06681070a0a286428385ff0ef906f608681070aba0d1c0de899506360ffc1fe8ad923322b3218dc67913be0f1c53184a9051a188c0838109037a284c270810d132a03f41ed877d0a0e150c3b1831b206a1d24566801b22362a4a18dc67913be0f1c53184a901fa041c08481bd1426138431183db0efa141c4158861112a228c2a1828d021a265446b833723a60cf42aa8ad90e92004c390861f0b5e176435986e70dc21b5418d86730d822dca30fd131102d16be083810d037a265433c89df0212284c1e38a630952188c27080fd07b61df42838ad910560cdc19e8555113e041c084877d16e61abc36e860919990f6e33c89df078e298c254828d0c46041c08481bd14261384086899511ae0cdc8e9854d01fa0cf42ae8555068e0cd435c882b0a86220444a83db0c3e1bfc56c86490e9219dc00986250dae2dcc41685af0fd10f6e08381bd0bfe2b442ec86230cf2277c1e38a630952042450984e101fa1ae42a187630faa1ffc146810d132a15642ae8567206a1d24566801107620dac1ed47498ec602da35cc679020e06f428184c50a0a2b5456885ff0d711aee0838377159a15fc65246b98a9a0cd41f1c6ff0a9a15741f1847b19410f1e3118107037a19e40848a5d078e1aec281850715aa31f43be4623820e06f4084855d068e1c1c3808ad90efa1ae431143c7820e06f40848a130cf2277c2ac8343094612742538ad315aa2b3463e877d10f22e7c1e387490d121a2c92d86650c6e2aec55f8b7305a20a1417e884a8e9321e45cf810715b229740868995068e0cd42be85a11526006c14480730e921d343cc886102ba183409585d90bc6072455743c7820e04344ca8109142615742aa8043078e2b3a43cc55d068e21e252ec107021a26542ae834707fe0ff456c8acd10f3166c31146bb8cf2041c08481bd1426138407e882b0fae150c44a8fc910221d8c33c8107021206f450984e113be0cdc2ac83430d7618943e4c68b0ad21a1a35dc107021a26540848a1311ae474c19e8555247a2b7436b86370c722b4c55d8285059e40d48d241bd837a155419e889f10f204340848679019226244248a6107fe077408381bd0efa1c043e4850913be0cdc07e8b730d5e137c6658ccd0c12332452e8a63051a12a43ec882b0d76220433d4a5d821a04244c4927717c2007400d8a550b4228aa43cc10d021219e40648989109229841ff81dd020e06f43be87010f9214244ef83370ab20d0c07e833d0aaa176437388a111462174306857d0d661b545b984df105612a4531868b0c4a227444688a301fa042426f86c11056)) (q (ReplayFast.packedGroup 6 0x4344ce836f01ba0c6c06d831d037a16b415683bf0d1e27bc416889524e22b94449885d05e62ad41788ac70022006c54e92250afa167c7c48a82877f30dc076836f018e037418d80db020e042417b877d05e62ad41788ac7021a267416481bd0b5a0f6454183ff0a7a2a8c2e78aeb008613a433288610ffa0efa332c10d020e26741ff854d066a1c2c2ec911e8a7b0ffc020819d0f4a400c3a6885b00e6183c008801b0afa489454e43d98a9a15741a3833510c90c6e0868107186e03b4063899d037a1c1c3818a83160a17245758043178103760868107186e03b4063899d037a1534084833503aa07440ee8aa3156a2a0c2e580dd0bf63f2a06ec10d020e30dc07680c7133a077454181bd0212075455185cd15d6172c34789ef059216b418d882d112a1dd406e40db820e30dc07680c705920dbc07e8109067a155406d852f0a6a127425184a9094e2bf457c887915ca31f4833877d183e237c346926f0c6e1b4a06dc107186e03b4063836f037a16b408480db05020a341428ac710f22af432f877d065227bc34786af24de20b444a888b11320f642868afd0cca26fc36f8a8287b304340838c3701da031c4ce80fd10560ffc3728a830c9226fa194c33d0aaa18e4167c6b30da5036e0868107186e03b4063899d05920dbc0de85ad0ab203f4084855d0e46307c3e8832d10ba225c7e4876124e22b94167893301b60ca43ec868f09d2139455480b715f21724008836115060ecc2be8ba2865330dc07680c7020e2a74572810d133a0b240de85ad0aba0d1c29683290c162a0c2cf862107b227bc361831b0bf217ec5598aee87b304340838c3701da031c4ce81bd0212172c7d88aa28653041c61b80ed018e15342ae85d907b20fa457740db81fa03b416487d1059e307c44b872310ba1ca40868107186e031c4ce81bd0b5a1534084833501b601bc296804100862a8c55485cf0b9a27bc54186c30e161a3418d85d90df90b3e0868107186e03b4063899d059206f42d6810907f20ffc5548a830b9a2a8c02091a681db30dc0de810d020e03f4084834702162b5c4ff89b7059e14f4194877110f21c14254877324aa2c1c3be830301da2e84428857d10ce493c5cd486781fa30dc0838ad7021a26dc08589ff0ee221e438284a906520b3c08481bd0ee64954583877d060603b45d085150a7a16b41fa805701b607545ad85cb13de13ac41588950d89036e39187d90e52036c0374773821627fc3b8887909521c1419482cf021a26dc0838ad7186e03f43b98ba103ba0ffc07680e901ca0bfc17d849316de212c008801b003a2c945cb859924491dce0838ad7186e1534084855d068e0cd43b9830305fe1df45b788658bf6188442bc5690dfd1dce08589ff0ee221e425483290a7a0b3c08689b7037a03f42ae834710a215f431088570ee62d6c0208bfa90bf13ac3624857821627fc3b8887909521c1429e82cf021a26dc0838ad7186e06f42d680fd021207540e88b5b16de305c2e685fb13de2e643be84eb0d8a0fe428a913a90a31c142d688510cf62e9444185cb183e07545ad4771865214f4167810d136e042c4ff8c37037a16b42ac834301fa49e43b88bc50d1615f45d18ba10e1a166c592803900362f723b8cc3724f20ca429e82cf021a26dc08589ff020e2b5c0de85ad01fa042492a8b070efa1c043b88ba103ba03b460f85350946225c5ce86c50c6e2e923b8c107021230dc0de9255160e2afc3be43298a7a0b3c08689b7021627fc0838ad7186e06f42d680fd02120ca4140828d050a212c43c8b850cbe1df428a87710c7218ec4f78b9d09d6128c3628857112a0104021882b16b62aa41ff85cd17411dc608589ff051a21e4140884b0ab246ba29ec10b13fe1564312853d05020a3442591af10f114f608689b710be2d6c0ea82cf021627fc61b80fd0ee214f429a84a91f6221e43ba927906591dc608689b710be2d6c02081d5021627fc61b8559020e04242ae8865172e1dc429b84e909ca40e45548b9d0022006c1b08b250b320eca3b8c10d136e042c4ff885f16b621945cb804103aa1894167810715ae30dc2ac80fd1f621dbc3b8877500361d7459280b30fb6039443c87050659217e31282cf021a26dc08589ff020e2b5c61b81bd0ab20d0c60b89ef0e0613ac3b9832703b207745928ba10e1a173443c8b9909520fe4021905710ce1dc4073875d01651dce60b89ef021a26dc0838ad7037a15342ae885f174217345cc83f900861dcc394806f00aa015c5b78b9b0bfa0fa23b9c10d136e06f460b89ef10be2e842e68b99059e1dcc06e485f89d61c0c167810d136e042c4ff810715ae30dc0de85ad0ab20d0c07e810910be0ffc43c868b24f215f47c4886110c621743a68c1f15ba0a04592884b0fb6197c5cb877d094e14544124c17859e04344db81bd0b96173c5d08b99008613a460b877320ad305e08689b707fe06f42d687fb077d0b3e61b81bd06460c9416980d9059e0b5c5ad8b85174a172c5d08c17021a26dc1ff810b13fe06f42d6855900e640e43a684a3095221845ce88790c1e15f492d4c1796b62e1408689b7021627fc1a18347199d2f6e36283f922752e8e0ee83ff20c52e1e084810d1316297c61b81bd03aa077451c85cb15052c1e2a6833519312aee2e4926c910b0ffc4428f888ff30fe402187d70ff20efa525cc37160e) (q (ReplayFast.packedGroup 6 0x15741a385f90c41039e08385310b5a15f4073860f0b262b62073c107021a26544ef828d10c249c42cc8acc81b701a461b81bd0b5a15641a1810d020e03f4084810b01b6032427080cb132a279c56d80ed05521f6c345870d159a15f40738ad9094e1c1c7c4886124e220ac1408507150e212a154c0ed00d230dc06d80c9020e032c56d84e1037a16b4084855d068e189492a8b0716021df45b9850724da0b5c362888b11320aa418f8b9f0dce16742ec86208553189406d8c3700d2032c064810715b62c045b982d709c206f42d686c511262174445889902124954583877d24da141c076810d132a15641a182a9063a1b9432486890afa1674073860f15b10aa631280db186e01a406580c9020e2b6c5808b7305ae13840de85ad0d8a225c44a810924aa2c1c3be870101da03f460f82a905fa212a154c1070216279c08689950ab20d0c9388acd0b42198c34440ed80d230dc06d80c9020e032c56d810b13ce04344ca81bd02122a4c00d80ed24aa2c1c580877d24da472c5f040ed986e01a406d80cb020e032456d855906861f22073c3ff07fa2b642cd8acc81b701a461b80e71496036c1a1855901d715a434540e7820e042453180cd1445036e03485590686292c3434069986e15641a1810d0212036c52f898b01ce07640ee8a31150601a443c870d0b3a2994344406981b6039c084810d131601a40ec8a3103a2290c1938107143e042c4f18343066a12a407580b5011a023c0488a4f14fa04dc336827681d7036c0738b8713de0424086898b03aa28e40de8c3714be077454185cd14da139c19285ad0eb6223418d86c280d7038c0759049016901a6084810d131601ac0348be281cf041c08480db143e042c4f1810d1316297c61b82ad01ce038c02a8057148629c41ed836f06460b14524832910f212a405981bd0212036c15680e7020e287c086898b00aa290c02b8a7107b6297c1b782c514920ca443c8c37058e28e42e58a830efa0aa407580ed05ea16b43ac875f11322174249860f0b022b7a1b7c107021230dc06d82ad01ce287c086898b00aa290c02b8a7107b61df438082a901d6038c52f82f50216278c2ac834301fa0efc29e887906de1f3c82988990eba1b9405a864909461a1c31b8a788a7b12a41469054877f0aa408480db020e287c086898b01ce01545218c3701d60ab452f82f50216278c2a680fd068e006c00e8a3114d20efc43c8705051a1f3c44c849324ca1df2249c109068e0cd437286e70c9a1764527813703910aa6084810d01b6262c0838a1f01ce30dc07182ad14be0bd408589e3119e474c07e833d0aaa1a3415486d3160e1df4380869b152221e4254828d20a61d741ec80b481cf0ab4076810901b6297c61b8107143e0bd408589e3021a262c46791d301fa0cf42aa80e70d1a0aa43698b070efa1c0434d8a9110f20a34391872900e20f6600987e881cf042c08480db13c604344c580e7003628c400e8a69002215641a1855d068e166481e43bf821604242ac8a850fb5039e15680ed0212036c52f8107143e0bd4086898b037a15641a180fd00e21d3407383bf10f21a1c1b7907524aa29245e382c506590efe084810d01b6262c0768107143e042c4f185590a9a0d0c19a8493011a023c0488a4f14fa09cc13b86dd0919039e084810d01b6262c07680710e8a22643a68a5f020e287c17a810b13c630dc32483bf10f2124c047809101ce293c53e86e50cd61df21dfc2ad0212036c52f8107143e0bd407e836f077e0cb41628a490cb60ca21dfc109186e041c380865b0ef90dbe085810901b6278c1408285149e292432f8328855b03b408480db14be30dc0838a1f05ea04344c589ef055a14b427384e3155229e418d836f0efa1abc1df853d00e21d141ec889922c114f6085810913c604344c588cf23a600740098a69217613a61b08c8a87b30c6c08480db14be27bc1658703020e287c17a810b13c606f42d68559068603f43a3874d111a0cb435f828d0c4a1a1c43c43bf820e042406d8a1f021a262c2a6855d00ae29c41f480db0212041c50f810d1316015c5388055148630dc1b7877d063603b452f81bd0b5a17642fe887d22962a0a1b7c109020e036c50f810d13160dbc53883bf00aa180c52143bf81b604241b78a7113de0ab42718a79020e30dc2738aa90a5a297c165870301da287c17a810b13c604344c580fd214a293c32f8879051a1c8c19687290ef601c40788011003a02445348a7d06ee3e0a1b7c10901b627bc15684e314f2041c61b84e7155214b452f82cb0e0603b450f82f50216278c086898b01fa015c8528a4f0cbe21e414687230e5201c400e8cc314d10ab64f782ad06371a342a68335020e042461b89ef01b6297c3498c990ef90ab608480db14be0b2c38180ed020e287c17a810b13c630dc0de85ad0ab20d0c07e86c31116225444b8899183e0a041468285149e21e4524865f0efa1454372882b0c92128c93d868681db042406d8a5f020e287c17a810b13c604344c58c37037a16b407e83470a7e14dc1fc83ff07ea2aa45418a710b9a17244f78a3b01da1b0c44b8c1f05120a3451888790b3a493a076cc370a9a041c08483350d1a1a4c06ec77d0bf21bf206dcc37037a16b408380ed06de031c06e831b01b60c741568bc310f212a41df89ef0d1e20b4448875d016e30dc07680c7020e) (ReplayFast.packedGroup 6 0x4344ca84e10c4a036c4ef828d09521c142d68acf00da0c8c083810d132a03f456c83ff0c3d01b60838acf159a235c086899509521c148e985590aba004400d801315261c8485d82ad00e60ecc43d8361102210e4569406b837a00f492a8c3700d2277c8e9810d02122624465806b003a004c52a806d09ba136c2618a57217613a452d406d80d230dc08381091426474c086898913be01ac00988cb0e42007400d81bd007a4954583877d0606142431280db051a12a438285ad01fa01b40398881110620ac60f83f907fe295c53085cd0b9228ea039c843051a12a438291d301fa19ec2c591310dc101b6084810d131230dc03489df00d6007452a801b1456041c50981bd007a4954583877d0606142406d84a90e0a16b407e81dd03aa07440368a61146e28f43ea882b0b3e172c3df889516e62084076406b820e042461b81bd007a4954583877d00d2284c284810d1312189406d89df051a12a438285ad01fa01ac0398a6101ba0c940ea8a370b9a172c52b8bdb16e5037608480fd13be04344c48107142614240398a6106060c7c1fc82cf1576295a039c1dd07fe0c7a035cc37037a00f492a8069098613048358cc6807b036c61b806913be0a342548705037a043407e810901ce1424064898901ba29840ee83ff007a28dc035831f09be13745b985cf14ad01ae0848069186e039c064803d146e04344c480dd14c20ffc28480db13be12a438281bd0b5a156407e855d0022007452a806b16e6173c52b84dd110a20942be87fb07660d541de406b80d230dc07380c90212277c0868989003628ac008803d146e037453083ff03ba142406d828d09521c140de85ad068603f41a384df110a150c072857d183e061c168811f148d00f6086810900d230dc07380c91312277c03584dd09b6296c01e801b063628aa01ec1bd186e01a407380c9021204344c480dd14c20ffc0ee88cb01b6277c14684a90b5a474c083832701c6015402b80b5147a29643af83db0e5221743be80730c16176c01e87e88637042452b810d1312007418d859914a90c9e086810913120ffc0ee90368637043408489890ab21574008801d1fd62952035c10d021201a461b80e70192262406e8a6107fe0774465850901b6277c14684a90e0a06f42d691d301fa0c9c37088850faa150c4158a2b0afa1efc3a780e5065a0b34035801301da28f42ef87e880d701ac03840ed821201a461b80c9119604344c480db13be0a348e98343068e00440098185244a1c84095884b0f6e023c0fd825281cb036c61b806913be12a4086810901ce03244c480dd14c20ffc382850901fa150c3a781bd0b5a22142be828d064e28ac0ee80e905fe0bec0388a3d1096004491240dd821a04240348c3701ce03244c4850901b6277c14684a90e0a06f42d6854d020e03f419a832901ba28ac0728543104a20ac3a787630ff622541b78a3703aa0c6c52b85c901da2dcc51d868d0d221f643be82ff0dfa17ec51e436f86520434084898913be0a3425485ad06860d1c2e58b731042291c08f80b7002200740c3859f14a90c6e0868109131215642ae81d5008a01cc1e08011003a0d5452a859f076503b619485ad021217342e48a3b0d862dca072c069186e039c064810901ba28ac086898901b6277c1468705037a041c1fc83f507fa295c52c8a550b9a167c51b80ed03aa1df4181831b059d03760de8c3700d20324194810d0212262428480db13be0a3425487050a9a041c07e8335064e0fe41fa8a5714b217245b980e50d1a1a4406e40e581920424086898901fa277c2848329064e0fe452b85c916e6173451d801b03b216b416786c301ca22443ae80b48653042426f84dd16e6172452b43278036076418fc06b0a861d3c03842cf821a04244c485ad01fa14dc1fc8a570b9a172451d8b73183e225c36140e781b630dc03489df051a12a40de810d020e04244ca8a1309c2039c549801b063e0b3c1fc83ff159e2b64191c5cd15460b4c020876e863f041c0738a93021a265406d8069186e06f42a68335063e0fe41ff8b71159e2b6437e85c90d610c7e4ef8107021a265400d81091426138414684a90e0a16b42a680fd066a1d2443185430a0a2b4418e8ad901da17e442b431d8b023e22073c107021a265461b81bd021215741a380e7173e07540e88aa3155e173456783f9059e164c2fd862081cf01a4083810914261384086899501b630dc4ef828d09521c140de85ad01fa039c3be850705522b34156831b059e0fe41ff83f5159e2b6456885cd0b92470c5518b73155e0b4c361830122050b3e61b8069020e04243be831b0a0e284c27080db13be12a438281bd0b5a03f419e85551056225441682cf16e50c6e19e85550d1a1b4c93642ad820e04344ca80fd0afa167c15642a9803a0ff430f40e780d2041c0848a1309c204344ca80db186e277c14684a90e0a06f42d680fd01ce0aa42be8593055b221456c42a9820e04344ca855901fa15741a382a915b2188407685d916e217ec56887d50a862abc3ff87630e9201641f0903500220dac1d88acc855316b42a6834301fa0d1c19a83ff0dc2150c2ec87490dfe00442bb818481cf041c61b806913be036c0de85ad0a9a0cd429884c50a0a140c5688ad501ce03b456c83e3020e04344ca828d095215642ae85d90d761c2c430886324e21d247e38acc81db))))) (q (q (q (ReplayFast.packedGroup 6 0x2042350c113098e0abc2d3871b0d411e7e0188fa1006d05760ae879f10c526261dd9212926710c48f346798cf23e2c42848df8f6e07ea46bcfd706e1234e234824d2369233e1a883d7036a1cfa465c469013923263c88f6c916316943f447dd8fba484a442c147110744b408d48818282481a43ec3510e4121460a4885090f33ee4856486786a2000a432c6b721dd215e0a090fc90a30924099484b8496317a416c465105a2042385c4310e1517162b2883510621f8c41f877f22da17142c19132905b3e7420f481d870a10c440e482b870a0dc2410c46506e91c5e23287171b791c4e38982ac901320246de481d86ba40cc40841bd87061dfc7c0882f226606f42df858a902311941b94805869a40242ac848a8ffb146488847fb84d202b23fcc4130b451f6e11f82e301091f6614d868a81a7035c06947d38c0e168a319c00f0c651f260a0811a8f4b36f4004838510091a8635b86a08efb0d343b9c30d04110f8e00783e28ee332e420d476f870a40aa3b1d0b1208a2d823adc1510b391d662348daa8e93147407b47478b4a37623a2c10b0212020a39ac11b22d21e0a386c3e50a32147c215470ba39e0d72319c77f1f0220e408d835d0b0a18ca0b6c16d006d1b8613282048dbf0d3c087833f001e000a36ec1490d851b1625a86828d87094409990e116c11afe10a90ec8d7711bc21e84268d5f1cd4422469d8fce0dca34dd12106b91a461ae903306e51a3e15f8206863b0e0c18e467b8ea2026a33cc21522f119ae10a811a8b6f20ec1ae45b5856a0d321f1c3e30b6a0d7c3f287e10f0e211c2db811c8b6b16e42da811d0cbe18d21f1c00f021e0d3c5aa833f07c6211c3c386350b820472333c6ef057a1ab2332c3c1067d197e42387828ca737842d38dd88c3f05241c1902a8c07379c2d38de28bff0e140a3902a8bfb0abc2638c4c8bf7462c31945f981063f7c04445c9901a485a2cec0092465150e0b288b08a7f044c8b5453d8b4a491a298c1131fe914261a9908489d316a432944e7869e42ea270c0e703211366383888489af044c81144c9820a1f4a261c5a5216501b6178806c80e7075403944938226000a1fcc16511a50f8e007917a87b7043c4e543d9821e42a2035c1d300d50f061a89258877f0d445bd418387fe1c2a0c0c183068206021dec51723550ece275882c80d30c2c0344377896a496a1b7c31724410cb61a8921e865312e43ed432786164842192c4fb233d0c8e27f8fb6863f193c2c6431d88620c6e86c846320ed0b3e0d28128855b00241c4835c8553101c03d427d85d213dc36a41bd870645b20cec3d7036a26aa07ec30d03c20722076c4d90a8a135a073c0b92082465c05340e588d20dca06ec8530f19036e13482048197040c14287d080db0b1413e872280d7179430640698d52146c37e403d820e042461b806b0efa01a401e80cd0196036c03685051432140c50e854d066a17fc33386fe81b71a34583406d986e01a401e80cb019a041c084806d00d61df41788a1105e648dc5064073808a0672036c107021230dc035877d01b601a401e80cb021603344ec828d095204344c28705037a16b42ac854d01fa157419a807310c6037455182c703aa01b429b84df09ba136c5128a17143617245108ba30c1615f42bf85d9142a1bfc1b08575075101b644b85ad020e03f408485430d8601b451240dd82120434083898501fa03742a183f907fe285c2e68a2081bb041c08480e480e7036c61b8069007a032c083810b021203344ec828d021a261438281bd01fa0374551807301cb137c26e8a250b9e285a039cc370212041c034803d019a03f406d8705019604344c2810b13b20a3406e8aa300d61df425481bd0b5a15341a18347066a01cc512806d104a21742e58a2103ba1b84442831d0fb217642be8a09058a1bfc507811f0aee05fa06ec2c703aa307a039c0db186e01a401e80cb020e042c08480cd13b20a34254810d130a1c140de85ad01fa0b2c3618c1f112a07740ea882b14422a8c1fc85cd142d01ae06d8c3700d200f406581070216042406689d9051a12a408689850e0a06f42d680fd0d3a141c17b806b144a137c16586c3112a225c4158c1f07f20ffc0ea8a1714421734551406b807a0bdc03485070d3a036c61b80cb020e042c08480cd13b20a3408689850e0a06f42d6855901fa157403584dd09b6285c50d85c90b9e288455181dd058e2e8c60f857d0afe229450a86e70dca0d842f0864b075228641bb8a1c80d706f461b8069007a032c066806d05ee141c34e80db020e042c08489d9051a12a438280fd00d628543ea8543113220743b186e70dca19243258a1d00e6105c2644073820e042c08489d9119204344c291d30ab21534244848d06ee023450c80b50bce0f62036c109021a041c4c283f907fe285c2e48a2080d700f417b80690a0e1a7436c80db186e032c083810b021203344ec828d095204344c287050ab215341a180fd067a0cd400e83fd0faa150c44c87630dca02d4324864d0c9602345088a1d091a09cc3598678807b036c3828069186e06f4086810701fa04244ef84a9051a00f492a806b019213844ca8b070efa141c1548069020e042461b81bd007a495403580c9160e1df4283810d132a138406d89df09521c142d680fd0ff201a461b806b0192041c08481bd007a4954583877d0a0e) (ReplayFast.packedGroup 6 0x67c0924ccba3ba081a664cf6b0f663ddc0724cc7861a07941a64cc382ce049a341c4b90d0532e6322863f09720a6c3444c8b99160d9a652d0510c85327605680a919330c3c1384c8b86d2477c2144c7d815a02bc25b85270abd3136120904098570d9c1b284ab23e530a62638a228e3f044438f4c2382ee48c25cdc0e100c12e6611e8126970f116c1bf8ba295470e140a38c5e8d430d4c35048cf8222233a4c4c00d131103f609e80fc89b3041426c4a8386a2499a264c1d909910fe61a083f893cf483c1b4406b87e601aa05bc09b15063daa04bc113012e02dc4f3838313be218c3f88b9b160e15dc6c149e797322a8a110c23d010d02de04b84650442003405b838313be20b458587ed0f6e1d4c4f382491ab5088604b822102260d3c26b8eb70706154a1c0c097170e0e0c4ec8380970f0884551800d001e3542551c0b704420d3c56a85771e7d02de04b80b704423ada04bcaa30af22e1c5518097001a0d3c6ad8c231afa15c43c58c258b4a35fa611c249173f069456dc12915b604925ccc00d044235ea5c9c1af110d2e1e4ec80969547025c0068d74932b07041a64097812e15e42ba8113069e265438a8ad51ee23afc50885711e9926562ba834f15aa377a04bcc230aee025a3cec6c70d55025e1a78dcb01c6088408987151ee21d4478b8ea7049246c409a8a3b012e431c0a081af054602c4688922d032104d608981348f2f431c41d82ac8ec30e240a891fa8a630524551409982261c743da8753085a038c04c40d1897e03421c0c1130aa508862b68531044215a41a785310afa02dc56a8ebe816f0d3c05b84d6844315f405b815f801a356a05bc009001e11941248b0b0f221edc7b68133156e3dac0e782a50506057c3ce87970ec23fec11089950e36201c1c080b689af092423281130e3a135c5cc8a3a9507082c05880868133288c067809903f514c62b6853094fb044c54145318a6200342f4c56b1ae914c62b585691726044c1a78c2108ce09342fe85310e4229f43c888751eda19642b385e91e3514c612684670c4a3acc2b38ead0a6216949228b9f0d8e10b45c34c218ad23c7a5c9c56b184210c40f98569011a09d4612800d082e023424783551aee119c1268a6708362e344038751013a03345c984ed08b2309e2a384d0984b15a4611c34f15aa3c7a610c569184200346c04c21869e2b547a84c179fb6153c06f4a438226290a5fdc5a51e312f8606b820b01112f6e0bb8126978f1b1c2eb4bc588c62e8a18dc38306352f0e3f687f10f6a2f0639290e48ee3118c3b84ba5886241e25d1c00f23e92e8611e8644816f02dc33d4b9f9d623abc7558467049a299c363841b0546201c356886f21691f2610587c8973b038c0da88d6973711941a7824d15aa0d5c585882d10221edc3f690f717331d4c066809c972f0e0c8a689de970f191431f820b0ce23dac5c2d0450cad1dc63b8841b100e20347b887b916b643b25bdc5e70cb12dce1c18b718292317a5b7c24921c52d6e10581f514b11dc6231877116ad2c96231841a96171fbc405881106ae36f2583c34f001a000a582c67d0c7d2c062638f2095fb119c3614af99d2616a47464aef8222043c71a407d83da01f2575c5210ded2b967cd841a95c31ad4339862e95bf1b1c92a86ad237e2b761998fe694e30d3c5384adb841605040fc4ad9852209c218bc3170dfd2b5e01b803303da05fa56ac467049a044c38e84d70ea61ed404e80cd21ed2b4e126846720151ae62d486b88a63119c12681130a611c7e38f8c7894bf1b1c52f925495a33dc463c4acf8d8e19124a6d03112992ab607181b515592b361258c7894f3119c20d824914f12b1e157921719722d5a55fc1a51f792af61a790729577038c06a4ab59e9216a47a14a3b822628ea40dc5a91cbd11ae40d846a956710c441b470b898e1c2a557c7e305592aa671785a91c512a8e8968118953b405433b4a938b4a3d3a548c249049a3b0a534c0e314d21c72543c5710af23aea298ca130a7e14c4542c42d14d92a0e26382af1447038c511871c94fb119c126811316aa0d143a98f91215a033420f4a79900e20347b887b90266439c8764a71801a1c82536c671203529a63a9809c8d732d5443986b894cf119c3b890f68e5b3f34078872d1149299633e86428b8f0eec2e3498b801a262a13ec64304fa1902531c0e314c31b6c4744a59a31204ca3c5c1130f16296252fc6ab14b70c2c37f4a59849214fc873813294af191452ac63f053646b2527c1110fd1292e8858642826b092409a4a37821e052451b4a498a4e0fa22e2c34f0776065c2e24a47907a162a521c24920e128f60068d4e947709248674a398b4a2b8251bc71f227d026610580d70832022c058809887d716a41f54a318f2204ca4c5c34f131528ae1a78f9894471da406a4a1f88ce09345338b609433202c43a4a158ce6119c2984a1388ce1422508c24918f1283e0f881ef006928360a48f7c8fff0d443f443df8faa1ffc1ef4a099f162ada4ffc5a51d7527be2d28f008e931d247ec836f0d65279e04e80cd156d278e04a80d493bf0e0c408455386a2154c40847dd86a21f724ecc00f001a3532465c0e3119526fe58580e4936f0eec0cb805293571bac359499d82923ecc8ac4995886236f24c5c3bb1f31202608983511011218e4088f9d1b791c6e232843120ee)) (q (ReplayFast.packedGroup 6 0x43c08982d10c52087a051c0a301d3043c6d040a381de01b403788ab23a6043c07481c502ae0964133834d056a24c405182e50d621be44b2896d1d25028e455806f01de474c074815704b20d34036813711e6099c13281c5013e248414180f511560ad449882c3021e044c46e80ff05ea05643e887cb01460acc466868d05d61be44b6896482b330bc0718c1a82af03a4077809f00da01bc45591d3021e044c49381b711ba0bec17482b503120d34481827b04a61f143e0879b1ff6055c49082cd0435055e13d82fb021e044414c829b052e23144b088f3011e1c140ab81590f2a00442c088b5075e257a0dbc0ef00de22ac8e981b704020744115834c83a3089445541b7915603bc493806d038a01bc8e9810f056a3f64905910f24360d342b689550a92149c4b280ad0c42252c32882a112be19bc2f08e9c81d303bc036806f23a607242ec80e911ba06dc493815b069a482c887921b12aa149c4b2894b05fa194416486e90f8e22920adc8ab0456056a0dbc0ef00da01bc0e4806d115603d488782691bc5056e93188aa81d303bc03788ab23a6043c0888aef01c603a46f7815b04b60d3415a8931018e2334171820682b722ac0878111188230f4077809f00da01bc8e9892705d20ad415f8189069a240c13d82530f7e1f3c16682d505a624844b188cd044e13fc36940ef80da22ac15c8772813f027c45a81d51206062c036409f80da0a2c4af81d70316240a036c91300da074c0e8895f051622d2036c91302b601bc45591d3021e044407788b5013e237402a81b70f561e643e1806d056a0ae41a6827b04a6249c148829311e6231400d815684a709ec45581130222094c12a8095011e19244aa88c50542258432689650a421bea036c9130222056c07788b5013e237402a81b70f521f2c3d3810500de474c0898931014623340cd81b912c61c0c16587cf04f601b41a6419b85ce0642036c1131226056c04f88dd022203bc45a8055036e1ea43e58931014623343d687a7020a0cbc0cd8927126206e44b18703059601b43e78921050201fc46241b989fe037a0cdc9311226056c07788b5013e237402a88ab00de06640878111062209844b28d9b1b2a36dc44380c7033625b204fc91302b603bc45a810500de0aa4088921b12ca027c0dc85d90bc617b44af894b080a292204fd21b12ca1c0449888ab23a6044c3d587a90f4e1f0c3e582c905d20c3c07a80fb069a027c1348547058623143e782b3051a0a144b6896120ea2482174c20911550b26455811302220cc413d80f5011a096c45042a982b601bc45591d30226044415a82b91fb20d3407d808d04f6096c29389271296094c02c87c50f5a06da0adc30105fe259490d88dc81df03bc489811102b606e2145c06f199d03be03780ef1225066645591d3057e1acc0c886b1040e0824174828f06220d320adc91300de22ac3d38859055201ec7d0894b07da155c2068413126e24fc4af85e500d6182c658857d0afe16ec2df88f312c2258c481829f0d1618e40c6820681df056c667895e8147031c16482b080df22ac088833303960cec077891300de22d40f881e903da23cc0cc828b11ba03d471a921b058e149c4b286050602319c051428b9226044407f82ff0147028c0dc419b864623320ccc06f116a07c44af80ef1226056e2ec85e30bca25944a584070a4a0fa2051c95f0e0e240c08787a90f4e400c05188cd05a61f3c0cc819b05060a2c02585ad0b7a24844b0893f12c618e465d40a39206043c06f84fd09fe258c47f82d5033501be07789130676072c08880a311e6079c0f7890312be01bc46e805505fe06dc3d7874d1f26010402288cd1ffe24fa051c333014603d41a080a30f9a03bc48981cb021e044446e805505fe06dc3d787ab0e9a1e643d08d9b00e2056c0ab83fd0afa0a2c2bb89371f7625823e6c01b1b4623123d0c14119990fd614187ce814705040778913039622ac0878111058e0fd46cd819f120601bc46e8c0501450fd6077891300aa01bc46e42c784ca04fa051c2ff011a028c3ca8eab118901be0778913066622ac052921b01f6259428085270a460fd44a5895500de2332051c08d020a044402a82ff036e1e543d787a7118a1dec3e780f104fe143c49380a312a903be19988ab037e07040f281e303c2077c4af89030e0e1f3407d88dd01de259437f86fd057e24c417a82c7041209a43d040ef86661f340ef81e3116a078447981e512be1c1c07d88dd120606fc4558303031e24c416387a1011a03bc10344c99cde39c436d8e6c81df0c0c26488c5039603ba3d0c8b511e60414455810f02221e84490822f15de366c0718dee9b47004400f80c5126d1e860e5810f02260a0c7fb40ef9b46145418181051156043c02081990f42400c3bc87d101de09fc063892703fe24c2755c2cd05a624846d1c07f11991e56455810f0226044400d82890992055c16682c70f2a248449887bf03fe228612989268f9b078c45a81e103be06fc2a28903067622ac087811101be23340208d49045e04821fac5450676037a037c3f50396043c0888059060217b40dc87af0f5a1d343e688a100de0f84374804108c6240c0cf8da29c6b0ccc07d4de7817202a26f1c547022214a42b9852312ca255475f86490c9619444b089270ace44726a7d1e3114d333e209807a8df70ae415f86fa999b) (ReplayFast.packedGroup 6 0x486c48a815901ea0b1c0f7812082b30ccc090c56d0c4103e607d82c904c2099407c4111821e3a847208dfb1b5a038c46a88e50c9a23a2075c2550147028c19c80eb04ba037c4558223040a0a4c04140eb9156088c13d8163031a0482065ceb91d4a0eec6ad40a39156474c05180eb056a0ae41a6809f01961b543698231059d032e03684bf022213dc06540eb915603ac114820681d7028c0ac806d097e044436886d3034a13dc07580cb8852044a051c1b701460b4406588ab0412027c13090090346066a065c06d0222044c16881b70146152403684bf115610ac104851f0a420b0c199830d110e064416980cb21d10b4e08889150c0a3aea168c1b7014622ac11788ab0572474c15a834d013e01b425f8111040a044c161c42b08f211dc13b41b79156474c1188159056a0ae41a6819f025105664558231040d028e45591d30146067c0d1834d057206dc186822f02b106de45582b9034a067c03684bf0222081c08f81b7022610ac21482090956098c33691a1092215c41bd856b1d76187448a41b784c204fa051c8ab01460ad40cdc22905da06dc0cd40a39156474c07580a30ba60b0c0f28cc7069a0b2615c8208858722ac8e9819105720d3410fc1ef024903ae45591d3013e0d3415c81c30321028e03684bf1156474c08880eb022610ac214825d0956157c0518401081a037c09280a5043e229c0c781e10ef9028e12e80df0222028c760425d80da12fc08884430225028e0888eb91ab61adc05141139d6a3b042638e4281d7044475e40a391a22514025890880db22ac05182b500da3dcc08980eb057e22ac11791110111087e0888db71b6a36c445e8d2e843713c426a411382260952055d1a908fe09a406d80810155044e07588ab01460ae407d8113014601b42b980688227028c0c78112826f096410f8204822715cc09b8579022504de07588ab01460afc15c82b500da474c13280a7058e0a7409b41138436044c0758577092104de1a681ef03da04da10dc0eb1156028c15f806d0247153c26a411381d622ac05182bf0546043c2f9857702460f441f48405080e15e410d825d022636ac6fc8e3f1f56038c47485e311c1086e08788db12b624444ab88b30bc601546d34113821e097410d8d8f022637ea10dc10f08d238dc7428a631b3d048e45585770be6043c2bc821a81d722ac05182b9056a01b48e9810f0a32146c28e85170586048c10280eb0af215cc2f9857704b20d340df821b8436097448a91e3114e367c3ac8d8e84bb37d474e84691d0503ae051806d0a32146c28e85170586151c2a488ab057e0ae415a82a323a62bbc164825d069a0704075425d814601b428c851b0a3a0b0c4558aef0246081412082a3021e044412d825d052a37bc7378d9b0eca038c474864b11c90b2608781110592366c8f088a6824722ac05181ff044a028c03685190a36147428b82c30a8e22ac15f82b9056a0a8c8e9834d02460b440e081bf01d62bba168c10f022204fc16481f1114e366a164c10f0222181448a8e6c824714740f081ed03de048a161c8ab045e22ac15c82b523a60444102818d02420a441a681e103da07bc4538605122a05846d9421b821e236c4a4895b122217b402d8da681d7043c0888d9b1cda22ac0d781c9068207940f182c31bde0acc16489530436036c134866f046603aa164c10f022239b41eb80571cd223042ba821a856723a415988d88587038c7d588e90567178447042a9841249a41034255821e044473540a3814609540878111055239aa158c10f12ea24ac463896f011e0ac2154c8ab0146070c0df91d30552055e1a6825902ad0ac63268df885530aa411588aa8553081c455428b821e0a2c15486b71b5237dc5318e9e8553043c6f98e9b1b4a2982145ce3b0d6e38f213dc8ab044609640ac4255915606dc11788aa84a73f84455421f84b60a64053421b821e044426441d184b6055e112820082271b6c48d91ed11d1028e03680a31156474c104811323b6055c0c88207051e0b841a681e903d606840e8810f0222075e2b98e6a83a3048c455820703a247f41f384d1223e1ab45fb863d06f6109a0e8c8ab021e04444538da71b36245413386fe8247043c09141579156044c8ed82090146474c0878207051e0644170834d03d207ac0ab81238a32146c302812282af03b426a91e5026e15448d0860506f60f9209bc10f09aa1bf48fe8123914e24546d34113814622ac08781110412098473540a391560824089830f0145044e4558207044608a48e9834d01df067c0c840a3915608244438191066622ac088831104c2028c07784d50a92146403d88a7019636cc874891481df081c1188bf6814715142a880a31f4a032e5818604814704442a891fd00f643a445389151b65027e0b08ccc80df0b141fa406d9156028c04f8157014622ac117809f02b201bc8e988ab05720d34051806d0312088c094409f814601b403788ab23a60c340e8834d04460a4404f81231261027e037806d061a474c45580a303a20d3414a89610e0a096c09b88dd04460a4c4628921013e044c16282f5019603bc3e582b083a308a40dbc18f040d056610088aa82af0ad4114820081df237407f806d061a028c04f806f1156474c1a6827b04460a54148892112c203bc4b1815702470624091415791ba24c406381b9119904de18680f481df))) (q (q (ReplayFast.packedGroup 6 0x178e5f7800b18890e6e0fe916f068604341a3810b24e60e6c01845339fba07f21d5cfdd11ba310a02ac107021622d40fe916f00aa300c0fe916f116201547ee8c3f000e0eac1f1c45b0f350eae02a81fd22de231c63088dd18aa3f7461f88b1000e0dac2ae80110ab20eac1a3834302fa234463684270e8a10b4224820b0d3631ac3438533121e0f5c1f185a318d218446324055820e042c41188b10022231c1b581fd0ab215741b98c5f0fe2051c3928f6d0bc61c3402a83ab11ba23a202ac10d020e26f402a8ae28e1b07f44798c148bc722c4468836b03fa15642a6848911e615641b5854d11a212241b987f10e4a3db40d788b10022157446e83ab0e1a178a458c8d106d62334083810b10461e6c4588bc9001a23745e848b183fa45bc4588beb001a237462a48c791a20dac2ac854d020e042c20b88c6924300145f2491b83fa45bc6188c61245e31ba48acf6d1f520dca489c35111fe04c20fec1fd18e924460ff874491ff3dc438a468b91fe1a2c631490f992e2f646318c890bfe3142484c7ed10e62d82481cb15166e016c55048ff828e053c62848f39fba23746008aa3181122ce1a988b291d33f7462748e59eee1c1a470c00f023522ce45e841e83fb07f44598ba7191d1e6e1a8879a906b1bf483441fd83fa22cc0838109021620d2305c54d0aaa13520fec8b303e60d0c0838335021610ac23f81fd0ada23920fec8b311c22e9c2ac810d0aba042c1d4803311662e9c470860b007a10ac22d82a306e61fb43da81fc91cb09c405341fd820e042c0fe80a691c322cc46ec1090216111c04248db888e46a246cc05f1fa204c246ac007028e3dfa3b7c4310edd22ce459836b119a2346083810b014e19b405448cd8ab21534083810b118f122405448b39166042408580850e8a10b410581070216029c054824108b6402a462c39706cd230600286fc917b000c40648b39166325245ac241014d22ce2bc81f322e922c6086810b006200cc455c14106fe317a43ec46508d233121f2c54d0aba0f94083884b14062e240478aec8c1721f43058c80914f09241288c7e914b0e1c450c673233921f63058c89070e2f42433cb6110b321cc39f484b991e0f5c657484186e2000c3f84837820e27ac561483581521084042483386a63282418c351191d207e37e878480db01b489441b780da06da3ffc06d160d1ae603686b88fd301b4538466580da19923eec06d13151f360368a128f9701b455947c780da29a23e2c06d11611f0e0368a0c8b8b01b42e247c180da1ffa3d7c06d0fb91eae0368f7a8f5301b4433455380da154a3d3c06d1f311e86036887c8e2701b4389479b80da289a3ccc06d1ef10cde03683368f2b01b43f4477d80da20da3b9c06d249114f6036853c8eb301b44e544c380da130a284c06d0a110fae03683ea89d301b427446a380da1a8a3a6c06d22611c5603687148e2301b4388471980da1c6238ec06d0e390cfe036833e8e7f01b45aa473980da20c2390c06d1069159603685648e0f01b441946fd80da1c82001c06d00051bee036873e8ab701b42ad40cf80da033a37cc3d706e91ba60368abc8dcf01b451146d1870a139a345c151029e30fa326c06d0e7118e60368c288c5308f43a245e3821a041c2f144e780da139a306c06d1455182e91a8bd9070a325a2f1cab10bc626a402d89968bc704340838f868b6b02f422780848a831134229855e8a670ab48c690868a3f0a7c27fc1e7030913760b18223024d132e1c3858d23820dca264c241088112de118864283d305bc0f4803889630e0c3484477824e0b6c0944441845e0812203c51b0855101636886d7099a13dc21443f5908e2102129c6d1121e094c36a436f8892190a197c4b1096e109a195c36907510c8e2568f66864312ac27b855e81ef0c3c05680f686030b9436942f583fe4412176c40107920f2c27d85d285d339345808f1485a71374168c7d7103e132a164c54106560c8429985e10c1a449c37342c388160f22159c40d07910ac67e8805c8527067c145c16f024909ee1188cca84bb0c3c56c41e983d2049212ac0b90105094e2208428836f0d4c390419b8d8e4954356851b09da13420ccc86f1ee23ddc231824b212a43620c4c0b92459056e2248429084e299428b8ca509210566041808709f2037a0abc463109504861028207024e04a412d826305b50446003814722aa046a03ac07502f20e9c01c410fa49a107207ac1c7132903ae7238efb098e3c1a051c2bf1fc101b603680a311560afc129825480db056c45580a3057e474c03681c3037e055a074c2e524c501b6455806d097e028c15f86b3200e0dbc08781990322027c0f485730af20f9c4538da0814722ac090810f00da028c07c820905720ad425f8429040a475c07a80eb23a615cc2b685770af23a3437c837707ce03a40df8189069a46fc09b8299044e187408882b305160ac2074c0a31156043c07585790ae63a3407483e70242082415c85770df203d46a789148243043c0518e391156043c03680a301f212fc21591a101d6099c13280f502b237c46d080e311d204842b98e8c82b3043c0518e9282431b6c74840f99c723a4c2638e8681eb03ac45580f904c2099407a40f9915603ac07c85230242070c0df80f5015a22ac8e986e104120a642da4121915603ac07c85490ae6476408780a31d1a) (ReplayFast.packedGroup 6 0x122c00b8c0317fe302c60a84d7180d00fe46e8042802f212c2a6855d07d222b4085883707ca025400b403b8a9a155446e84d0802f02444fe40158aea1232009c0130086005400b800b000a0e6c5e54017802a010c5f3800707362f2200ac04306860cf41a3833511ba3f7400a8bed17ea005c2b4804306ce10b44568bfd14f215b45f540178086237400a88ad072e033c1c04015802a3f7402188dd0ad200145eb8bcf115a00642ac854d06860cd4139848d17be119c126803e802b010c086810b074a05dc01c40138bc6004c00a8043115a00642ac854d068604340838109066a042c46e8fdd007609cc246801680773f7402188dd115a00642ac854d068604340838109066a042c2bb857504de122c00bc017007e02444ee803b12f900fe0868109149a00ec4d94017915a04340838109021602544f0803b1301005646880138bc600fc009804306ce10b44568015002e2f6446e8fdd08ae2f5c5e78bdd143e2f7c024857517a5012645680190ab215341b58465091622da00bc04311ba042c021810d20b600642ac854d091622dc0858043021a416c01c91d51fba01243a24015808604340858bc911ba416c1c04013820e042c00b8013002a27a21c0c33506860cf41a38bf5115a00642ac854d09162fbc2328822807f010c4568343067a0d1c19a8805007e23745fa846508ce2fbc2ba8bfc807f010c01f83612399012608f88ad00921194630838118f501264568c57070231c201fc10d020e04240248985007e285a024c10d020e012401d8998900b232440288b69193178c4118805808600641a1833d068e0cd446e83791009208e08a88ad00320d0c0868107066a042c4cd89ed00262f2447491d517da09bc5f582491589178e02188ad003215642a68343021a041c19e8347066a042c464800b000e2fe45e488dd20b649cc5fa848b0bc60dfc23288110fce1fb441787531236266c04e89ed0502208c2c5858d07fe077425490389237232400588d1915a033e0678be29193010c45680190ab215341a1810d067a0d1c19a810b17d200145e588dd20b6313c24585e308ca22dc4568c0101c630b245bc10d020e04244cd803b14391e9e1c184e6808715542ae83c9008518a62d285648703092456d4043990a010c0068bf0819f038c5f2404b88ca156a021cc37019e2fc41c088ad069e32d460780e30096010c31483bb1952069462487ab041608543478c748c530d3c45b87a68097043408381090096285c0208998809704340838109009601144c24381915a303c0718381178e3ef40218ca9032e31221c0c629032622b41a78109067a0d1c08581ad18921eac105808b089232840cd8381057e31d2067cbf1190a2344464854d0aaa1354006834f115a246c61b8c0f01c62484067842b0096116c3e38fdd04823124102820b1169246e006834f123630dc493cc0f124332844568639197d246e2a6855509aa10a4216800d0c19244623288b2921f119c4594043821a041c0848aa51416010c4c948f3870a2a0a474cfdd17cd2346151860b00792336234855a9193153419e8555066a0b0426a803c918f08cc34748c38f0e0cfa45bc42d239922d600587aa915b006460e4823828200c2399c0030fc9134e1bf8366802f0434083810b132e005c4bc43ab834a04921cdc10d02160e9401941fd842a1cd2064c2bf0411015637e88c8803300645ea805506fe49ca00cc1fd22de00640648c5a8033004402a81fd22de0d0c08683470216005c00a8019104625ea064cc3700220154083810b07362e9c05382410756134c39980c9003a230c0364733821a04240858987003a276a269c1fd22de0d0c1a3856b030903261cd8ba70756041c08581fd014e0904008916f068604341a380c910462642064c1fd0a9a04342aa80c9018e04cc3c886fd115a474445b43ab80aa07f42a6810d020e04242aa810b003e00844bb89790192031c4c191d112fd0e6e02a81fd0a9a043408381090aaa042c399839b003e00844bb89790192031c4c1897f057e134c1d58fdd18890eae02a81fd070a0eaa1cdc01103fa45bc1a183470736208e7ee817c87371ccc0fe854d021a041c0848555073601540fe8107021600744f28fdd188a48e4489473380aa051c1a381fd22de0d0c008811502fa1534086810702121554399801d0737261c4c880c70192267c1cd89a48e6707f42a681070212155408589db13ca031c06489f313ee0e6e15f84d480ab0d1c0fe916f06860e6c0088fdd02fa015408688230e662fbc62b85e3188a01940a388a911691cce0fe839b1fba45bc1a18107067a0d1c19a810b174e029c120873317ea2fac5f38353028e001c03648b5804e1cbc388473390460e6c0328005020e042c0fe80a7048202a422d8ba70e663f748b788b5116231841a9871d11663e4425f8533123522c60a388b0916b042c08381fd0152116c5d38c4f116612fc263803d057e314a458d02102651cce1cd882303fa3f748b78107021630c45f28921185a01940a380a7004e09043998a30904707f47ee839b00aa45bc083810b18162f8c6018c01174e00140a38c15014e06dc1208a308a670afc01e439b80aa0e6c0fe916f021a041c085853318ae2f4c0538241006220c40a0806c8e1b131c45945338216041c0fe80a7174e15342aa84d1122200f21cdc5330bc60e6c5e4800b1795)) (q (ReplayFast.packedGroup 6 0x13cc16e49e7847a02224f2c387228626924f0c13322a223824eec3ab081e48524edc6c70d920f324abc9570695272e23482510339271e1eb913f036a1e3442985f086bf02e4019416987464654061807b02d200da029c7371f02014c1af80d724951bc637686f10d120d0431049bf85fe0f824dec1ef02fd06e617581b88037073c00d90fe93671c047fe46c58a16143459c46378c6e1b12150c4bd05421a2217ccb0f05fa0be458b49a98e020bdc8c1806e86070c0c372448b8a92155c245466f8292220a034c2090cde15bc034453d836a14f238bc3d70e2d04261a98108888b111421449a586a2159228fc23d1f7a2e6428f8642896f435488e84b690bf0e0c3cd46a78456498a1fdc85f210d061e0c3820483ab07541fd463b8d4e18ea239c473090a041a4cfc5690aea0ec24ccc383093642324cbc44506cd26560408204932702e4053498b845e004a4c3d041017215dc2f1922906cd22c600388b0930b119c57290ac9307103488c49818e62008a4bfc1671731021605c8087047608dc04290410ada15dc8d681b90c7d25f611980da92f708cc102497996c202744bbc75710ed25d611e844920d6191404482eb1ee525be004800d19b525b600787fc87df0e0c1f74965849a33224b1c67308d209344df4961870643624afc40d0ba91536128854c82e305c4092495b849606724abc9c706e92556070845b015d254e1208834929b16a42b2494b819e06ac8fc8128929314642008106928b0d4c38a40b78ea61ed405b4187860a04a40938291030d22f645e841a927f0efc60990f6852b0a54331893685bf191410382df011124de2ca8fba92630eec8f7492b8ce644ac38341ff83fe4332493c26305720802490d031024e04a40f380ce8d171a2c098491b8496431a1fac6730c620fd42c648e9853a061246ec3610d39149e29380a883d30d8405c905b03d2103403d48d1810e0a3c3ed44fd995613f4468812891b3153c05e869c91a30b8c06f48b7817222da464c0b90856379c28e80f6916f03dc6f348ad817200dc018841107511f6e3ed8086914f0e243af48a18ce60e240a888e110fb49442c6475f8496228224dc45b21f20d7211fc33b068208fa146c14911c102ce0a8838702361e047bb8731107a0dcc1b88029004e162c2c6849b051a02cc2ee818310ba1d7a42fc8390e711cb63968e2d08fa3c7a396c47b08fe386234ed117010906f61c48151037a1a72345c059004d19a61a980050e3902ae05280aa8a2b461438e42df85be06e2253c2d9060a41721fdcfb1008219a2081c10309ca1d2a0aec3fb003e160c0ae43e18a2a016c2f6872c80d701ac02d82ff0d150bee1f985e500d63efc1f040f185761acc1888208816b0bec28980f0803b007414084a70169205e28c83e887ff205c83283fe84f709ec86a484b857a033a41bc2d710bd167e08084eb22760eca207c1ef0b3e103a419c59b1f7520c61d083668a0b2d7c55c8b4e8943128428248238a26412a32ec2a1097a3f6a2afc65d21410ffe1ff855e8e4f0bf437246c18e4e1b02194c645065120761059218900b0d4447290d88ffb00240068cd48e8b0f5c0da88d88d17411c078463b88421912305c5230911178e29180a7091d141631582870ced0fbe472837081ef03dc07d42d38a0a0fbc169455f83ba01c22aec447068d0b9e05c808305ce05622acc0e31fa5155628e8523085515367b68fb9013915062d49164878f18241e387068a6705a40b580ce891b0e741b24477884e1ff42154451888a0d1a211c339052e05621f2c4ab09110e6e0418085041610b4805435987060d621a3c347084d0e06098834d9f520dd2090c14f0b39004e009812084f7004c13d43478026322a07ac01301e90d0e0098c2a867b004c2a0432180260c8219ac01308ed0b6e0098c7c84df004c4a6421f802611420d5c013035507de00989e68353004c8dd418780260b6a0bec01303ed05b600990c0821b004c83d410b8026407a083c0130abd033e009834c813302e40b6409180122072024d0990a11010e1348208807f0494093836506ce17342d18569096a18ec14d8686807b06a410f403b869e00661af8f810e71005e0a08022802730dc01f88310a9a155400984d50092156400c8491007a10ac04840138086237400b842d007e323c02488ad10fa00fc41880130e3a3e4420d8ca0802f22b402485590032153401f84910076108c01e82a31062004c1a1810d020e0cd415f8273013221f42ad80cf16d2005c453857318b50266456803f0092004c64d8c71192a30cc605809914cd00fe2b5803b007a042c021810d20b60d0c1a3803f20763e52067c049002622b46038c1917fe3054047c35315a900fe19a803f003201241a182730216010c086905b0ab215341a381870af209bc04788dd0919023e04780ce807700ec021403f9fba042c021810d20b6012400c85590a9a0d0c1a3803f091a15e40be8381067a023e04788ac8703153400c8559091a042c021810d20b60d0c1a3833504ee05f4067833d8ad609be3458bd9179605245e640cf915a041c08589f0811f023c04a80931fc9023e4568107021627d40478a9a8093010c46e80cf009215342aa84d10a6504264728820819f182c02188dd186e20cc01e80918546004c493404980320d0c19a857704de004c45685590a9a00fc419856f0aea) (q (ReplayFast.packedGroup 6 0x23490e862504760b24082898f1516042c52242c98d7a0c0c2968a7b14de29040358a1a8477222c449877910ba08ec140c1db0c1d08ee5398a51144226340f8c057016907560ea85490d8e17440ee8b05012a159c8068a5e83ab1b1c2e881dd160a025431f85950869042e2f2805907fe36cc11e81471b4d04165d48b8b16fa272403f8bb482071ac428d86ac81ff0fcc30740958ace07c2038c4011292042c3ce401d8d8e18fc0ee8681160a15f42e88acf00560b8414d85ad0c4a1a34038856b0ace15b42ca82fd03e203fc356879d02fa32ac020851707da1034248808d012a028418480cf039600740828b3f169a2cbc5908a3313f61c0424f8281166e14440814105860620dc517401d9122224c3ae885d0c1e2cb44fc89a7003a2c7a07fc57d0b5a1a34384815d0a42041c24883ed081a02346558095812a14b407f885b111a1af459b8513154103fe07f851313463e2459a40ff953e200c5474095812a28b459389a3166a2cc459b84eb093e136204ac0ff012a2d2458a806b154103fe54c8b1300d62cf204ac0ff060608ec445849f0ef22a545889227134101c60ee86c70c7e16543638acf0c7e0a6c0ee8b050ada159c17e857d0ba200ac2d686250d1a01c421b83ed081a02540ae80ff020a2ccc54d8b2916762d142898494820b0414285850f152d041608283e1166e2d245978b1512060db417d410596362a645898b3103aa2cf207fc0ff020a264204ac43707da07742b380710d8e2b3c31f829b160a15b417e857d0ba200ac2d686250d1a1ab40be8cab05f20b243628095060e1c0c21c865114522c641938b1a887310e45a042c996662d1c5948b3b168a2d0c1648511092b127c11d443783ba159c82786c70ba22c140f883c8860f2d343288b2080e3077436385d10e12109c03842fd83fe4334182827082fb0c1c0be41dd8d8e077465c8acf0c7e0a6c34485d1209e0bf221ad04f079107763638acf00560b8431f829b086a199c067407f83ba01fa04ac49516762c6c54c8095086d125621c86e5113a228c446877b06062d145908aa112062cdc04a80b488732d1c5a68b39169628d424b870307e6167a21bcb4115322c4c4df8b30886b068401543e1892e08ea193c49f0b3d0c0e27186bc84771c0c271823a85fb153c2ab83c885ab07ac310423b8fae223435e41f18a8a13bc52f41d5812a01aa0aec31502f901fe13f812d02b901c63ce84ef1fd101062778517020d00ae36385d30c7e163c5678233178e08ec3ce84ef05aa252436385d30816041c28e863f159e0a6c3448a5d03ca07c40e583330a02198433185750ade192425f86ad05b20a8c03f820b0b5a189434681d5015e3dcc1e480b10cba0d54827801106fe0104015832706060bf42728439101e206444c8777086e3ec45ac8b6b15562d8c0388b508607138c21c90290d790bf653a8a8d144a2914529807185fa0f82015c1070a021a3429a853b092e00ac35e888b1126225444c87290eea0c0c0388a810e4e2932181c99b0606274a038cfb10a0a01c2020d12f126a358c53789c500822d72193c3270bea13942718a25012a294a193c439101e206439588990eee225435e8327086a10dc7d88a8d0e4e294a21bc9d70e4e26d221acb59012a2aaa193cb6713a23ec453f42d5978e08ec3ce807f082e0b5211dcbc70d8e174c205863f159e0a6c19384ef04750c9e5e386c70ba6102c14d925505b20c2c06786190c2a0c9c32d8a5e864f151c378423b8a36041c340867f064e1bcc30a823b019d0c9e56e862080ff1b1c2e9863f0b1e01fc35886ad0cb60c9a03fc6c70c7e174c2c7807f08b62f1c2058acf054608cc11e8427086a12f415085770cb615bc52e85750cc61e740f284bf09de041c28e83c9015e413c1bf8e23086e3c8c7658e4f1b9a3aa41248aac886f0d4421b8e951cc637946c4800b0dcd10de6ea83d706e21fac3b38abb1ca510d603f845b084e2b3c363863f0ba6163c5e3840b05360754199830b14ba1e7434482d589de309a0eacacf05b21b1c31f85d30b1e2f1c14d80cf0c2a0b540ea879c85ab13bc34e42c389de146426841d58cb61a242a38a5e80ff1b1c2e9863f159e0a6c11d82c3092a01fc3ce92550616033c30c865b0d1101fe16185350a5e12545678bc70d8e174c205863f053616b4312868d09de041c28d851d0a2e01fc5db8af717721af4445858f11321a24324830280ff102c24a84ef020e145c29d85350c4a1a3424f84a300561af44488813086e0d541e4402b85362eb45b38a051066267c03f802b002229fc0ea89d085872b3c11e823b178e1b1c2e9840b0c7e0a6c2d686250d1a12bc280854705860d54827837f1066166c32486ed0aee1e744de851d0a2e14647b9899f14ba0a540e581e503e200c4930853705aa10d4407872b1132225435e8aff06062ef216acb8d16fe2edc5d88bb916762d9417e85ed05aa09fc4d945378a7214dc2fa8bb70b3e29da257cbc70d8e174c205863f13e213bc08384af201917d627284e314fd0c9e36385d3064e17d456f49f1959e08ec36385d30c7e0a6c3ce92550616033c30a865b0dfd0b0e2a28bc70d8e0b0c2e949ed87ae16a4472837493d742dc4d247a7801a1e9a4f4c3a5215e2f6c0bb905880d30814215842700d215a41bb41238a2e048c2484227844e08b406742dd8466081c224906b0116) (ReplayFast.packedGroup 6 0x15ac77e867309b60944419436f90260d3c24086d108f611d423e836f0ae2006c1de8a5e86df0d3c24086d105ba204c23d8f0508fa384c22d84ab12f608cc12084db0ce20dba3fdc56b1df913362b888128887133422142dd816212041a7881305ba3c0c2b58efd0ff620ce2bc8ea48ff720dc240834f10261b4423d8f0508fa384c22d86c30282053c01b8d0885bb0d3c24086d108920d3c24086d10162006c16e84ab869e120440986d108fa384c23d8f051d8a093478385790ae209d45758f010db624ba240c81309560d4c1a8845b10660f141e1810709021fec23a84831c462104799837906a615e475a82510ad63cb433986c309b605040a780b1006e3462420d04f106f0de4409483390260de41b2482386a635e468c80651ba9204e1a8835310263c5240fc5671e352066339887c902b0f0c1cf836490270d44407c34f1007157477c44db813625dc32b44ab895a12ac1b3834f06a60cb42368efa85a3136c16847fb9e6a11d478f47eb8a12426c40247d58482032221fc43f099a10a20b6c10702da11e4215477b873242ac0408ad68ef3039c100450b800e142a3bbc399209d1dd668385a71a05024e459809313011d76017869c8ea700340048cd08e9f10b405b473384120b64102472b801e28f2394c25121f6438432c4727801a0f82389c7130016001467747139a96001c66c4709829e162a381c14711c105860b08163019d1c0603287448de338742188e1a8ddb204484d8dbc8dcb2ad42d38a928da30d4c77d46c59cae389c76c80971e5d06b60d681908d83052433344bd8a0a12f215ac1bf056a033a1e3c6db078d17ee21885fb1fe11af635a90ee8d5309442348689921242322cac34f0b291a06245868e8ccf0d3c39c833f0efe1c944f04665a2a204ca331c24104091986218846702f919761838c932111196e2188bc48997054426546518172056231cc0b90ff518a600784310c661c4230ccff114322d8230ac7a10f09183e22d90f904dd17d610a8f7e8b3f10b4389459b81720d7c01b81ed02fe0cc407d4597848213822cac73304dd15f607282512366232a2acc54f0d3914ee13883410f3d14e60fd853785460642202c45b22c5078e0a48251110500c601b803103c63e82074c0e908090a0611982808a6b0e145d2452f88c62694405922e8a5b038c2a64529836a1564508409d81c6119404e45198d7622b2288c7030e0a18ba287c0e11325142e40f90128917082c87981fe802b155c2a48015091514161488297040901e620680788a030e248fd405586a2015404e87530e3901561a883c10fe20dd402d805489d719cc42c865489cf115c04344e5a4c6081412c80ce89c70824358820705ca0a3c06744d98d4e033c112825b0409135e0718984897b05e406744b5800e002c66b43c78b4a0f1a257ced5092f131c77044958ce6119c1268b85216112460db83530ac912260f2861c8827092c209446b8f6a490a21cd159086f3dc44a24435860e0f643c2443390de3e4443f4413913e4272208c1c3019d0ffe0cb88b487e7020411a80c506cd0fb60a7913e87c30eec27343b3842a0c1a1b6c6410c8a12d488e4327870e053c41e831e8647001c44243178b7e01ca161c4270585061e11781871fc108de11b9080860f0544003811a86070d44420419b8336006a17fc353142905a62ab816885f70d444f642f980121b4217ac3530c710bbe1a884d685c30d4c53e41db869e076a0ecc1d902510b7e1a8873e85af079c81242c986a22302140c45705bd09fe1a8862884df003c1ae423b860a0bd20f8c403064507ae294831683bb0d4433241db80121c4a03ec09f04dd00b6208802d00f907661b491d70bad07564ee836482fb0d4c45e415d9eee0dcc7b88751013600840994105832e404a080c579030103fe189830d014d02d61eb8f42812b104c4af407f9a8209246b4406b9c62092c702405786a606dc89c402b82da10aa00ec46b0fa9006e3638acf0c7e0a6c01582e1003607ac06782bd0d8e1ab437786f30b1e18842ab868880372b3c01586c70c7e0a6c2d686250d1a17440ee857d160a1a0404a80710b2e00742b585670ada165417e801b0d621ab4081870902ba3f9c08390d305de0fb40ea90830922105c0468cab00fe03fc2728101020a01ac219880f102a1de442e828116122e5405a805713a901ae297849f15d22ebc0358b7882031394080817d05ae0ecc13f86c1111614bc24f877913622b049138b6c82fb1c0c16b83b31126225c42e8c1f0502073c0ec89ac821714747b740ff82160ecc44588930ef2217414081f080ff08ec1648a6b131e2a2c522807f14a502862908a5a803707742b386c7160a075400d80418f3a148452f401b83aa1b1c31f8acf053600ac17085d103ba1a04582809500e205f4869856d0ace0bf42ca856b0b2e00742be85ad0c4a1a3402085170d5232ac1f684890922105c04682f905f6041408584e501fe02840ed8433103220543a7885d050227545c1801b140d076e251849f1401042e5d58bbb1722273c03f8b8081ff040431284e505fe076c07f88610e5610cc24f8b790216270a17fcb09175e27545c18bbf05fe015c24f870110450bee04685ad09d60ecc445889111261de4409885d05f60a040f884330a5e127c4e08b77244e2b9a0f8cbb315f62e3c0f889cc85f70c240d080ce85f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c2f089510b0223c202dc3dd11f500b6200805b03be103c016810083bf00541a783650da104061a9801506a23c541a786d11512208c1a9801506a23c541a786d100b6431454484011e6222e41bb81d50201016e200834f0da20d4c1a88f1500f200542058d1903ca07548628e871e5a0544475805b0baa077c41180771151016e1a9840b1a3200541a88f15069e1b440f290c51e5a10040ea8e8702a20ebc02d41e586a6102c68c8401069e1b441a88f15002a43141a98f3106f20d4478a80791e5a187425581e511d50de61a983511e2a15ac796837706f1102e1a786d106a60d4478a8015151110061a9835107d315c478a43dd8b0225ca1b7c01507ba0dbc2de85c112850dbe00a89470b7e25aa16ec2af03f501e616e807906dd0f7600a890b090e24021bcc4ab11e90dde1a98f2d0c123cba03cc57900f20d4c16e83dd1d690b7614f834f00f20b7475281b51b850b761a783510af23be203cc34f00f23c041a885711df10b6e25982da80f301e425b42db895a109a161c56f1e3d0a7e223801506d101e62ae83530911016e41188a8802b0d4c1a880151e2a15ac161805b06a600546ea83511e2a109403c83990ae215e42ba836706fa3cc48fe8eb51e6a06d414f8f6d214e090416d8e22853f0d4c1a880151e2a016c03c842507320df4161857107d214942a385791d6a375479881b5102e0f441b3842d0aea3cd48fe8f2d0f121e3441c885314720d2c7978f3700e21aac5708f3280f30d4c00a8d191e5a0d4478a807910460b7414f81ef21d617342bc861b03010cc6357802685bb0d4c1a8801505ba3c5214fc015053e0d4c1a88f150af200541a98f2d06fe34644118dd506a23c5475a857f09110a7e03c8015104622e41a98f2d06a23c542128579115e144c2c188a903020a7c1b3818506ee079c09442c380b60d4c1a880151e2a1004316405b86a60d4400a8f15084a016c161840d0ad641847968d1910460b7625588a885870de42124015802a329c212401586a20b0c21282dd002a016c19884a50aa2152420684d5088a16ec01a8d108663102c21242c3884a0b0c198840b88120de2198c4250c4e0b0c8db847b00b6005416e84a50aa2102c2b589971dde1b3c1988dd71caa389424084f68587109431d8521088e0b0a31dc37d0c761092313c47d0c4e0df431dc361084d189e2008571102e3dd2212c34f0c4e100421246278c760d3c212c62706a63bec21283c88c770d3c31383511df218b6204837c8c4f0b741e5461ba1ae04a2277d1631e39109627784f5084916ee1a880151e42016c78c8f1d0d9e1adc45f893d003e23e22c2c95d0bc225622bfc00107da053c810455f864a241436a4521888e1092289c8b9115e15fc45d44f781c6239a26dc40907510de61bc84b786a60d442ae8f1486f30de425244ab829e15e475a44a586ce13d416e83cc891315c479844878b76241a236c4871c550cb622390aa80b711b41a7805b065a11ec782847d1c2605041a780151e0e116c196834f0af215c47528f010db61ca2243ce270d6e38ba240cf411e721adc79e446d8aba016e1a983511e2a15ac1a983511e2a0de41a9846d1e6a3cb41a786d105ba3cbc00a8f3709023ccc77786b70ce625c436784f700b512061a7904f0da111b61a883530aea3c5202dc4fb06c500564098579102615c400a837b102615ac1a981f71e6a3cc416e8f2f00b63ccc7968eef0c3645da1bdc575102500560fb83531d6a204c1bd848703ee0052210c56b1e590dee4098571084215ac1a981f71e623cd416e8f2f00b63ccc7968eef0c1219cc1bd442186a607dc40985711e620f760da8dd483ef204c2b881f686630cc44b3893b0b0623da198c33111da15fc47a43318b0a160449c42738d62028435541f7888607da11dc29b214107de409847508f611f402d82dd069e0e3c210823b23e2028437f86a504120cc42af81f71e063c147098ec5049a122211dc2dd00b6204c23a847b071e108425f846d08fa116c1ee855d0d5a0d3c7818e471e0a384c15e823b04e615e41a78e131e0a3a9412884810d1e09d2139c34f05360a3c252423b869e384c7828f030d5a1a1c139823b094b15e47528251091324a44968627124909ce1a78e130d5a0a8c139820504821d946e14273869e384c7828ec504e60934240c92d124a18b448f43dd85ba016c409847508f60e3c23681070dae0cec19c856b00b6204c23d846d0d0e0b74210861d07ba0e4c1b343dd869e3bf47808f031e0a45dc77f438fa196028485f437b923212244b340d381a602221b7c35106a63c520f5c39f020d016e02d8351101e0dba02dc36f090211ec29082dd069e0dec1bc85790ad615c437f81eb06620ccc18a91ad0c3a413c77f8efd1e020d3c1a886091272238c48b8967129e1294289858507e2016c47a83dd030a200400887f5071d12061b7855d06de0cb423d856b20d61204356842114aa18ea240c36f05ba0d3c77f832d08fa11ec835842108da15ac77e8f051c2635ac22d86b509023c0430483790af23a9412884ab0326065c73a84b715b63b12255c34f1c263c1475282511dfa00042b085c30a62213c73a8f7110de12dc099865704ea161449144818ae20cb21b7c35306a20dbc78a43bd82822e621b7c34f0da20de482742dd88b6204c240834f0da211f4709847b1e0a0b741b78f03069e) (ReplayFast.packedGroup 6 0x144c0f18e4d05b637a4234823a85b70284729909f084e10ac27683a705b6041c28dc51d1bcd144e050824104a213de8208de889d3394c0509162825b33b40a3812d02661e443f180a103c639347298427085a0f441f1c38504dd04b60508e53048209441258de91c8a109c10280810159028609685771ca60f441f18e5b1cba0284096845b03c639342b686891ca911462b68e5487c7394c1f184511c8d0f8e00083e3014204b42748165208609ec2b9820b1c8a396429f84878b4a121a274c1e31c9a3974050812d08b633b480c87e70fda3e043da887309d2195c338856d1caa407415644e987c609ec72244cd899629b432e44c98ace396225bc0010a7d0286096824107c602840b29157031604fa050c12d08b6078c7268ced0142396c2b68e5521120e1c3f387ed0fde20bc43984b70aee397225bc0010ce6451c2c3874d043715cc72c40a199da04b42bb8241014239140968e531cba09346f484790ada0f4422d81e31c9a395484487e71f0204b47298799055a10b410d85731cae169472c44899efe103e0058d4687c7103c71c848907c63952214d0f124a223821f1c1e31c9a0e0c00783e28437295c214801b043511ee1c1800f099619745428690888b000422240a1840a08bc72983d1000238e4096845b0142396c2448e550aee39742b986731cb213a423d40a1840a082409684890ae615dc72c81e31c9a39541c18e53014212dc21691810c7a09bc35587e31036269225bc42914ae145c2789000891315b4096ce53025a0f421edc5eb1cb104b62448e4507b604b472a81e31c9a390c22d8383211a2dcc62f87ed1c7205043da90b889131224255c1871c711226729845b1c8604b472a83db03c639345b983d087b7078c726845b1c8604b472a82411ca60f6c722820507a2082c84687e70efe0a341178e38869308541918ced088e42ba096c40f1c86078c726845b1ca604b41a48e4507b608ea243c3ab1cad0f6e12582491cba11fc6f4434988b6078c72684c90477159c2438e58825b390c22d81e31c9a38e42b385691cb23974244845b03c63934243800107b639740f18e4d08b60904102823b0faa397c40d86db13d61c1c333837f0692050409687d30bdd129610a8a4280eb11bc0b684d9017201d21edc5691cba159c72c81e31c9a116c1ed84899c8a092c24343db8ace15a41ed848184f638e21edce5d08b6394c22480011cb2078c72684811c8a092c35c8e5f0036395c2d283db04fe1c1c43987ef1ee219641ba85ed1ed9120672c81e31c9a394c2408241090f06746cc4481800210a425f8e5904120a8c351847b8192397a222c8e520311096551824112f5078e0f1840f9c8e0dbe2ae8e5283fb0dfc86141e38af2078c2b58e551ca6390c0fe85710aea396472e91631cb6061c722824b114e33b41b78de907462b6c1eec5a507b9102e000871e8803169c1eec1a51cad07f60008e431ca611f423d8de91cba09442b88e591a8e003438f8d9883c715ac72a8e531c72003c0f18e450af215d472183dd1cba0524125916303fa396a1eec0011c860524007847d236237a214fc2ad10762c720f1ce531c7215ac72a85790ae215d47218e591cba05240f18de908fa109c216829f1cb61d6c4648cec853f109c333829f1035078e0a4800f03c6199c105868f10350f462ae8e46875f050491843a380021e2a1bdc5771c850de62238e4686ef15c472c436f88fa0d4e2bc8271a082379c187920304e10d461738128869f00042318866869b0e0c39341eb874607aa14fc68f057e032431e857121990a5615f804284b704cc1c185b683ef282409941e59bae3cec1eb8f1683bf092c1248e2c823b094402a4101800226ba063d1230f2102a6382821504222a7203cc34d02650176000913c80b703dc054402d8416014a00ac38724822c72009d18109da3fa405740018002064c1a7835102023be40168079002a15842b885790aea15ac7808ea51e0a3bf40f28f6d0f121e3441c8853002617c42f786db1e0e07dc213842d00b62f1c2eb8ae11e05016e016834f02020d4477c85751e0a15c478086db1e0e07dc1e880130ad63bfc02d91b906f9016e016834f02023c1436d8f0703ee1b64000819306de161431b864b12cd004e1a7810106a23be42b58efd0ae23c040008193002a181c30485d51dfd00061a7835102023be44198353069e040402d8e1303be39d46b5800105260174762825b04c6004c11480ce80bb01e40f28f6d0f1e1ed47b58adb04160b9a000c34f0202016c70981df1cea01e40f28f6d0f1e1ed43c887430e7634247238dc300ca000402e80c7156e262c762405b80f2079402d829e80030004032804c80b70d3c080805b06a23be4095808d0aea09d202dc079069e04040f28f6d0f121dfc000805b0d1e082c08e822f1ce9016e1a781011e0e00b41bb842b084e01e40f28f6d0f1a214c1a88ef90ac211dc888851b099a3c041be85750ad60a547828efd0db624742f780fd00b50dde03c834f02020d4477c802d08b611ec23e8f051c26153472380e31b850d4e0f28079053f24340c588fc83cb0d3c1a881011df200b40f2847b08fa3c141288e1283cb09041a7835102023be4016837b1e0a09441258e131d8a3e9c21380c90856155488841df869e0d440808ef900f200042bc8ea5133a1fea0ecc1a503b1040614f802c80b7)) (q (ReplayFast.packedGroup 6 0x24405c9218825f000441a409188c62c9483c880706fe3dc442b909e80bb00047238e39001e397472180731c8a092c01080390ad639540a48735041646c46f480b9010e10b4048817906fe017413787df0ae23dc441e8e59025e177c2c5417986be060484f409182f22e1c82040738072390c03980910042391c72e8e5b184639541438de9055b08bc1a8428788ce094430c409180e6396c72e8e471c86008471c800f012239540a480a1050e0e0c72642878042391c71c800f1caa390c0a480a106fe00e43308de904bf0d7c84f8179030307b4148817e82f341044c984830b35028689b8ff921e10246723800f004201cc72d8e5d007215ac726865b06fe0244050909f04c605e426c40919cba008420b8091014319846f44091817241044c985e30c160f942ac4073890202447238e4300e6028472a4091807210b4119809112f502860a4800f0142096c726812d03c502860008241040a082c146861f0efe3934096873880e7397401c897b00e610b411980918d2e021c0608305017209da039c56b1c9a008423185090142132201cce471c860084676803900e6396c21885691caa024412f407380e600e47238ced1c8615a472a85751c9a0b6c048c14f07120024156869b0fbe1cc47b8868b1b3101ce0108091007233b47238e431c72051c0398e5b042a0a1a039ce471c72390c6768147012200e432480090ad239540c0838906921cd43cb90c70a62078c8ce88b104221e4425087e310f60d6c80185b900e50d260008ced1c8e15a472a8389028e00843248417186a091412185751c9a0eb41a4842d099a106459580ed0ade006c72c84c31cad0d261c481470bfe0ab414f8ba322ce1f7c22e81cd107a02a42c641e38002152a048c0391c8e33b47218e4503c6396c255802108620d2412082691bd2024472687970ad639521a4c1470042081410582878ede097e2ba8e4c83c7391401c8e4704f61894722864919da002472180211c7225ec12081e31caa0e243cb85310cde467421782cd050e19dc3dd821c83c725ec1348de919da00840f187a500d1078e216823314c900e67238ced1c86008472e80391c72078c722824b04be396c2188b9f1a8e1f7472b425f9c86092c67680391c72097c72a879705b710b428f425f80d200e471c8021070a0ef40ab41e39c8e00840f18e5b0862048472a80690477118c29a41e38072120200cc0010776006201cc0010012051c01c817b91fe43f201cce450072396c0a380210862167472a817b0416081412081330f221f8c1f1806882f7051c01084310b3a39542ff80698ad6393201cce45007201a4726812d86ee028601084171036169472b82bf033501a60108463084900e600081470e0e1ce47b8877f02664544381402186de00e41bd800100d202846f48249004200e43c58adb0ade0f7472c40a183c63934723817b1caa04b47298039014246a421690410a3209040a0825b001a351a096c0390aee33b4729855d1c86394c03480a11c8e04b46f48249084e10b40bd87971ca905ee2b48038825b391c0008e53007246a421681e31c9a0e14004869b06ba1f8c2b285691caa0a7c2f580e58ade396201cce530aba03940348e5d0042078c7268e47025a37a401c8e430ada39541c189650416410a01cc069025a37a472e8e4701ca078c72680210142394c8b18e5b0d5239543118bdb02ee0e8c200820b046a397c4b2842b084e133c1bf84ed087a020408386870ff200e2096c02101ca078c729812d02ca15b428c412d8042039403481f3014209c2072ce530aba391c096856d19da000472a80090b3e0392096ce4719da397403480a11ca6390c125812d1caa43e43cb412d9c8e01a472e8e43049633b40f18e4d070a0024072842d0d360d743ef87e31ee226947b6810d8bd61322072ce530142109a034ce45030e00860728e550142394c0108427085a01a471c81e31c9a458c2238e5b1c8e085430f837a80d3008471c80a103c639347298e45084e10b42bb8e4300d209040728e550292111c11d8e4681cb15a4010ce3903c6393472e812d01ca13a472d856d1caa00846f4824d08d21d8a010c0e502f6391c274802103e602841e88e52804338e40728e5d09d2396c10a81e31c9a33b40108de9021a39540a88307070e2062010c007042a093423490b112ca1cd43d980210cf5043667680011ca605ec7238e39000e03942748e5b042a028422383690a42430c418810d0a3a254c057417b9cba03940f9812d1c7202840f18e4d1ca60d5416d817b1caa0e0c2748e5b042a258c2148de90282410412f88ad017210f43ed42db81ca397471c8ced09d2396c10a817b114239520bdc56d025903960968e390142394c21383791cba13a472d8e5301423914213842d03c639342b68e55070609bc3ef87e11eee211c07290871bd2082c370412d9cba38e40508e531c8604b40bd81f3049613a472d82db1c8e0d2472a86791bd20f4605c9041088e234216dce3902f63974721812d049613a472d821503e60284007888302820b6c12a8de885b7000400784e9094a396a12acde701724104187853a82f738e472e8e43025a02840f18e4d1ca6109c216817b1caa05242238e470a2608ee007825a82f738e472983d11cba390c722812d001e144c11d814102f605e4441820b040a081c182900f04aa09da11dce5d025a) (ReplayFast.packedGroup 6 0x1562bb80388093118c80c403980aa00e4024881b01c90126034810d007201240b9816f02ee01540c38e451c8615bc72c85a51cae252c0d28b9f057a09240c88de9017203fa024c05501ca121c0864039800201a4010803900aa04340c38e451c860d640a0878b0aca1c1c6f487ef1ee215d472681330482410422d902d009100be11e904f005e139a1acc00100d2043409281871c8a390c3c581891bd101a6676806900aa390c2b78e590aea39346a387011b310d4e16781a5238d01a67218ced029e01a472a433780020cdc35b83b5214618d2156c141075504b611e845714ca147a086c0011c72390c0348e55025a396c0868e45042a0524244410d855a39340008e43021a37a40108e3900d239540a4803900aa0d4c216836706fe20443f387f11eee20bc39287070b1645642ef80e486a704346f4802108ca390c71c80691caa0154284841b2292201c7b8856f07b645621a4c0011c72103c3ca410d80aa09a408680e7008504b67218e3900d239540a4810d007200840968e45209e1ddc0f6837f1c9a37a4143c4650492317a0f6c0b908ae0da47f7808705c63ffa096c12d1bd2390c71c80691caa052408680390042413c3bb897b06fe393412081ec825b00e4143810d9c72390c0108ced028e001c0968de900d239541128e45021a396c1568e4d070e119443184cb0c561972156c57500a9089600091b083db119462f412d9c7204b4722800119da001c721814700d207b401c8055209e115c1b484090aea0ec42a784bb0d3907b62fa8e5a825b38e4000805501b6082c0468ced000e390c0a3811b0efe01a472a87390aea393405985a501c901a62b480558072390c0108e5d00aa01a40968e45039a3934855842d03da29e46f441ed80aa00e403480211c8639740968e45039a39340f4ca8903d242aa096ce5d004204b46f4846700d20154721822f1846049c13d8e5502821b0c72d412d80d20ab402a406980aa397401c8e43004238e40348e45025a37a40f68e55092a214472d87910eee413c3f78e4d06fe43620f6c021074a42bc2168ad3042a413c72d412d9cba390c0348e450042015401c812d1caa0574726819903021ecc864412d9cba390c0348e450042015401c90af0ad610b40488e4c80d338e401c80211cba390c0348e55029207b46f4846704a243ec36e81e30f22396c405812d2202393421684d3239107b67218e3900d239540a4803900aa397401083491c9a0a1c72d82d306fe427c1af817903da1de4112817e850f02e4143434980aa00e471c806902b90b4e8f590d8850f115c119808682bb0e6412f406980aa008472e8039215e15ac2168e4d164a2034721840f078101560108e5d1c8600e461a8c3919da01540348e5b02ba39141258adb039a39342b58e551236053c3af86730f221e243c781e306fe0e2c1c6880b105e20e43da887308020d9c8868b5716c2195421685db05ee118420e862f09be422a0e6cbc30399093e231838723d642220aecced02ba08bc093812903ce06141488f97040105767218021007215ac7268463075e093c6f4825102ba4724403908e849f48c40ba8221845e249c49040698072390c676810d1c8a092c56d80691caa246c3c787b521da082c09381e7030a0a7427340698072390c0108221028243f43c887ef00d1088601c8e430042049c10590ed0f663ddc034c069039b1dc40bdd09b21b10436140803880f30f5c0da838080bb0004461810480ab00046768e39000e390c0a38e5d00aa05ec7224055800200e46768e39000e390c0a38e5d186a30e41408e5b00aa395402e8219042e142c37e87950f22210c8638b1d21e2443412781cd0716177c2d98fc5234501ce23184ca80bb0c1c3c08783107a211c878909b210d015671c8e4319da051c0108e5d0ad639342318055048204cc0f180790f1e21cc32c85e70991015672e8ced1c7215ac726914f0002008423180071c86051c08d81110f021dfc7bb8739021a0dd201cce430072017402a80211c8e105c61a8c390ad2395403982211c8a15d47268383050e396c38d8ba51bd2116c22e80b91bce0b4c1058087010613e422c854701ed0b4e0008431070614fc7b587b30f6e1ec47bb87e3101620e41b88359083a43bc34a82d2850f2e640a0813303c61e443c487ef105e0dc42c585dd01c908860c3805480e715a472a80210482110472282491bd202e4820896908b639341c19079174a10b41108e5a80ab391c71c85751c9a01cc72d800f050e01546f4834901b615a4105866f1ca90d267228215025d0156010846500a90a1e01080731cb610c400782410ad239542588b9708b613da039c02100e639140078287025e082c2b48e5502922dcc12d8465085a437c6f4428780e639140078241049237a405c904108b615a472a84b1211a10b43f380870efe082c1464073804208cc4bd80db048237a42328b730ad2395202ec0391c8e390c0108e5d00e6391402e82871c9a0d2472d84310ee10d2672e8e43007201cc02e83491c890a1e72e8e45049600842b58e5506b6396c14386191bd2116c1a9435b869239721a8c001049620d437e820b0f22215c09343498496008411e8fbd17320b9c0a08de921f6119c3c8878f1016417c05b405d9c720174723800f1cba390c0398e450496008401c8e4d08c604bc10581811bd2015602a8d988303))) (q (q (ReplayFast.packedGroup 6 0x15c43ce92550d8e2f1c2ba85d106161bfc16ac54905a90fde15f925483830afc0d081c103210dbe1fb836f1e291a261de828d07210dbe6ba84a11f2211cc434878506de3b24348868886df025c70c841d06de10b42188f1900363c72348c4a11f221a9c7b9841d085a10c478e823301110fde78a84bf09423e442558f8108e621a43db8785098a13046488c8d1aea1a2476480971c320dbc78c86911e3a10c47f886bf226e0fdc8ad46918036495421682a322b609bc20d8b5707ef0fdc24c801c86df041480283e106de3442344c2bf040e1a5c358820b0d7a3c72343c00d10bd1a06006840e8a1f00140328387029e0e6e77584aa8223085408843778baa0dfc86e42e38492102a011c377004506061eb81b51112235c120850e8123092c23180b9012206041cd842d05c63ffc1b4467b9b3a003469646779cfa00346aa4501829e1402333c0051aa903860708de688330d8c1ed837f04822452069c42d0832034a330c24b025d195e0cb84de8cab1fbc405817a8c9b20a4391453d87ae14f2325c149200905ee0bd8b248687051c1a1463d840a082c1de463b8482067231bc00f028e20ac1c2868a8bb711a42ed402d805a137a317c2511195168e1c1831f878212b4422831e881b10341af458f801e006c363842d0c1a0ed45e385d10326163c51f84de88e300d48f185a2817f11c405f805a844f0a8c113462d801e002c6b745ff8292003c2ff46298b4a0cfa313d0fb01c621e2274c19709d1186e21685618ac21072305c5a50b8917d60c985f48bff06dc2aa87910cc917d610584de8be33b3427c8db88bdf003c27c45ed84820c8a2f5c24b08150ffe10a83fe8bcf001c0a385e187f644fa2efc1490449176e12884f68baf05241c3865d22a2317a113c1490aca0822101c13d0386089c1014523842a148a2e6c46303390d2e0da834a8b83112400d429b88ca0bea13cc68704f20a6c10245bf849a0d122ded04f08ae07b41b4840911b20ec22ddc463116516e630885d28b6f19cc0a8858c8b67002c207459f841615522cec19308dd161e23987b684cf099c06440e981d21a3c0ff80c88b0b093409744a9907a11d20e9c21f0c7d02a60038378805305240038387060e00a4384858d0952074c0544583876616063c3833e8aff3ddc23a45658482078a01cc0c90d1e090401c45238326148a242c47311bd03ee02182690572264c820848501f5015612480548ac33e4425045579f02121a1fdc4730f21000600083fa87df00041f7450b8002142a1e3c001078d15560008f7e89d70004275453d800214f22a5c001212d0ffe00083fe886b000421a4541800218a229fc00110cd14ee000894c8a2b000428a4535800224aa298c0010a81148e00088b48a4300043734135800204d228ec0011485144e00086b88a0f000451d44f9800228da27bc0010f8d13ce0008a4e89db00043e244e980021f0a26fc0010f55124e000849289ab00043b944d380021d62261c00109850fae00083ea8997000489a44c980021a8a1ecc00107b112b600087148957000438844a580021c62250c0010e390cfe000833e8913000439f448780021ce2240c0010e4111ee000856488eb0004383447380021bf2001c001000511be000864c88c3000437d434580020d12228c00116a51106239904086f30de406444258a0e26ca207c0010f2910061bf836287bb0dfc82743db932641041b184ad0c150d8e0bc89932082148c2cd412387b6111c7e18427024611bc23c84d50aa2464c27983631fde0ec21edcf85088e3f0c8c9842708ea1352034c00100d10f4610a83bd800223521d7c0b922320d7a1c6c47d20810e2e1518381832606421bdc19315e101b6000814900d90de612082bf040e082c337436f86fe0d6e0a0909e814f02e4053860b01590d260a4834384960c8e000806c821b116c820408584a2078a039c24b03c501560a381e28073082c1914021804200e41a480550ada15e42bb85731caa393472e8e590b4a206c72b809f034a455c8df8ced0d8e0e1c72d82d30282049202ac3490072008471c83431cb6015412080731cba15b42bc85731caa393472c846310362d84436887710721ee484e86811c8901ce000805504820d0c72d8e390072099c722909d0f6e351c00586fc80ab00e42bb8e3906b6395404283431cb601541a480390042105c72e86730af215cc7268e5900e616946768e57102a03247228495021a37a21a1c34900720dbc01c834900aa15cc72c85a51cae086e22b801a810b0d241b7803880ab01540108e470072397404282410436396c1a18e4d08c61864228421b9cba391c01c83431c9a0d6c72a821b069200842d2881b1cae0c6c216801a86ef02c40ac408381720b9c041808722260642042ce47010a38e21bac0a7241602b21b7c81b0435021601c80210af239340428e5b0cb60e0c2284085804200e42bc8e4d001e0d6c72a8383063610b41b78ced010a154c6f4436f804200e42bc8e4d08c60d6c23d8e5486b715b401c4349807215dc72e83431c9a0084072834886b308f47de845720d90d2672380390aee00040108e5d0692396c218873f1f220d0c5928e4c8693008472e83490686393423183590f3239521acc97f00710d0e2bc803882df02e482089930bc6182c91485570685043605c90410bc648a41a140e588c61faa034c0070f29) (ReplayFast.packedGroup 6 0x35fc2b483f6833b002c231824b033a35fa0e8c01d020a002c14a81d107fb15bc6c141d1803a002c0038cdb020a0fc414a846303a2118c1fe8e0309ae426c2be43fd857e159c34b8d7b1a7a1b746c041d18172358c15f86a707fa41fc0e881af019e0ffe0c881e703110a5620c82951a7a11941ff42959ac60a546c1441988c60ffe6b18d7f0c7603221fec5670ade0dac095841887ef10040c043f18016003c6b543e193b632e208bc80d0f72201c7b890fd022e43b2122c6eb1356090e35684f10dad0416082801d0ae206c2106cd631af605766c086791a79041600e810502b906c60058d7482bb003c00580071ad606c41068cdb025642ac2168d8309ae057469e420d825615ea0d8c00b0bd1041600585751ae900a66c08afd1a7900760148dd5003a00a40824145a43602ba082c1051e5a05240a28f3506f23b5411284730432090a0a2c1051e5a052425683791ee243f476a4105820a3b542568f71028a15a479a4145959a0512082c105028b159c7984029803a05140d88dd707c20de46dd82ef1b26052460683c1036e12b44898555108a1e143c88731035e082c1068855048a00a40418ce487c3052423183e11b76092c209815716e637741bf904f1b8506c60d883df8ad2377a0d8cc11181a06c46ec84630b76156c3cd817d09da131426083f1093e0f7a1f0c4630782203443b82bf111e03220d8c463078205f43f8880d085a006c6ee843102f6370a0a2c01d028a0fdc3d081b10c9208641c082ef048715bc256873110861e443c28f3b195a38a40a4885522b2046c1218245035e00a410580831a3d0e062b78eda843312b439e83d7036a233c27c840b0ab601841c88e2483631e843c2868d07c206c41c082191e7e3d1c0a490051b0508662568199194608621c0c7851db23b5c0a490051ac506c634685ad0362066c00d82a307010fde00e81450ad21a341f085671e9a3b6c656821887c312b439e87a90fe20f5c0da88cf0816156c88380611c5a0e46120895487031ea4406842d164a12b439887f10f421edc3c88edf05de2adc20d8e2d0482116c22b90411e0a18dc69142198f4221d43db879108c616ec262842e828b1e843c882bf0192081c06cc24104163db4047c1af00a1007600e8dd5003a023c78a856b01b235e42748f2c81b33d5c27c85711eb90076047801d01b234d40db87851bb2192c6eb40d98ace37642768dda803b023c00e856b01b208640a240d9836e1e1410c857101b1086627c84ed1e7103667a1864b1e750076047801d01b235d40db87851e32192c78b40d98716036410bcd751e323b241ff8f1c81b3159c78d85e70bc2036468881410cfa0e9423840d988163c7c1258ec8811f023c6ea808f1e2a03642ba856b08e6085c3c882190ae23d640d98f5e843315c4773421789f2102c771824b1eb5023e00e8217043215d46ef83811b76023c6c9821b1bba085420983bd028221c467243819bbe15ac2b88dd702920afc10382090336082c6ee811b0cbe122a10ccdcb042f0e442ba84730f6e1e442d6868d07c215ac1fe83f7036311cc3db87910362085c35f821507023cfa10bcf3d1ea206ce0a490fc836311cc3c8800318ee31cc76e8ed70292456419f8555036606c4414821704321c8a1fbc57507ed0ff60cd85710aea0a8c1fb8edb16ae3d321fbc4f91dae2b3479f43e188e61e442b58571020a3cec0a487d502650e46239879107223c5c0a484f90aaa3c6c105856f0d1e3c7c87e8ec887231edc2b48f1f07163b2435f8b571e3a0a8c0cd438b8ace3c6c082c7d50815007600e81051ad63be423987851dfe40140a487fa820b00740828ef8870305242aa42d5835e0e2a082c4730f6e041476282d51e061afc1b7c5751e090b560cd857505462d5c78241058ad60de477e401d86de00740828d7d09da05162b88d7e820b35e469a84730f6e04146b181451b02163c2b88d7b09f235fa0a2c6bf0aea360a082c56b0bfe35ea016c02d095501461c084de803b0dbc00e8dd508e61edc0288f2f01b23b540828f33213a092c2ba8f34820b163c2b88f2d09f23cc206cc37908410146255873708e61e140cb810507760f8480280511a320dfc440401d86de11cc25587b70e6e036400e8dbb05aa37740a283fc85ab1afc10ec5751bbd05160cd82a30aea2d5c6ef401d89561cdc1fb84ab0e5e11cc00e86c50d4a1e443c28501051a456468e820b035e020a00ec4a11f2212ac7c0847310d21e4434681450c1a09bc1da83b707720b5400e85111fe2087420e85030932085463988250fee0e4427c8829081d0e4676b83910ace179c76d401d99663b7465b8097083610742818499003a15c45668f4a85ab163c00d86910d8e15c422a8bc70ba20b54268414588e61edc3c8868d085a10c400d8cb31dba32dc2ba8f51159a43f45ab840f028a050c15282ab0c9910be1258acd21fa2d5c8768659028626a21fecdd907ef065c3ee89b709be10b45f040d989423e441b780d9083a03643ee85ff0d4a130425f80d90c1a0edc2558f8104de1f742ff868d07ee1a5410e820b0d1d08762508f911fe2126423988690f0a137c34490ef032a16bc3f940d98bfe07cc255873708e61e14216842f08621a8c0cb810507760f844db900509be014406c814507fa08741c887f70f791a8e35186a58ad63ce2351c01b0d2b15ac79e46918b1e)) (q (ReplayFast.packedGroup 6 0x6b407444e384962e7a085c56b0d8e0db408544c59eea133c23e805b084e15ac0e880bb010213021b6c2fd06d9130609384ff0251127e0d281d50756174c0f791bc89330e64544898320b511562ab835c85db06941769214888b147410581270282089221fc235024d0dee105837a86f30944205426188fa458a12ccaaf08f507fe12c826106f2033c17281fe8553027c06782298452498a116c207091608220d6c68f01920afc118822d05520ccc18681ac885f08540004423849a13da085cf751f4e486c08586ac8843085421a441985462e4a209c24109ed0fee0068500840706fc10140bf8a8e02fa00cc00d003103c607884e2853b0a7421143df801a1d82096c02f02590ad60e182b487a713ec2af43799fe61392017c02f17310d164b6871285af00248ff4297852e0b5a18fc1150039014e006805285fb0a3c17e42f784ca261a109c4730a75083e12584b7068a14fc27581e30426083c17b850d029626ca168c72f0955085e1938cfe83d73d1c2d28f4c832f194469e416d9a3e169468e415b88c6119470b402d832e0eec0164117829209240f140a987a60f5424f82d080eb15a468a40398aba3c9200ec01d0041008e87e8f04803b0074011821700ea00e46eb80d91b860e1c00381470152106418f88db1bbd03661c2800700061e6c3f2845b21f20f8a01cc075028e085c011801d007236ec06c8ddd08260f7a06cc55d1b8617048b185671bb2116c6ed85a5088901d6011810500ea085c011801d022e0dac6c980d91b761474105821502b6377207bc4690db901d6011801d00ea003c005855d1a6101d600e8023042e01d40b680f719c905b622186bb02da15246728dbb01720e9c02d909f08e611fc0a0879121fa377a03ac01d0886085c01180a506f2003c005807503d6334203ac55d00ea338a1bcc01d014a110c10b802307f607ac1bc8ce687f7029403a8ce48677205421f832d868e10ec0b64217804600741968dcb042e0cec0038117822e106219dc57508fa15742139163085a375c6e18ddf02423772196c0230676002c668800b001e008c00e83fb065a34c21fdc00b1a650cee0118ce50046007419d821707f6008c00e81d10833364c6eb85df1b750fee2218db91b9e05241128d9101721aec0b6854900b611fc6e9824b0e6a082c10a80870892374219dc023022e085e011856b1b9508361fd90fa822f0de46eb40238046045c0d9c00b000e336a011c117003a008c10b833b095a3dc4106814721fa1cc400187f10c6e15740d9420d895a3dc41068d1b1a3e052487e83fd8ade348a19dc4ad1ee21cc400187f10aba0cec0a3863721fa06ce0d983f18ade3c1219dc4ad1ee2159c68f8acd043315a469142178046045c10c833b095a3dc40a390fd0bce0fc42b882171e990fc61fe856f1e350cee1068d110ae2347a10cc023022e12b47b883f1028e43f42b58c208047045c00e8023095a3dc439880030fe2157410c81470c6e04cc120863d1d89086606c8cfe8047045c20c821900720cec2b885e7028e11cc3c284ad1ee21cc4776843522b2405c10581af032606440118d668677051c2398785095a3dc43988ecd086a456480b820b035e064c0c88d6100470adc03280228433045c20c8219067610842b88cfc88430de42b88d128833106420ec56b1d91106601c83f18ad6344219dcd0506f234a210cc4f908161f5468042178aea1062106c5e709f2346a0d9cd090bce3c0208bc01d041a007408b84ad1ee2085c19d80f7043210842b784ad1ee206cc2ed88511e7d06ce71281b31c590cee2568f71067610742b8842109f22844712433b895a3dc40e883fd0ade106210bc117003a085c19d8569085e11542ed83f088ab159c714442f895a3dc44678acd1c590cee2568f7108861aec19d816d074e427c0a088c921fa11fc1f8c5671e99085e1f882170ad6386210bc55d09261f9422181f30ad602e435d8ef90d3a05b46ba842d0892456c10b8f1d076a185c29185d4884338a44288f3a867712b439e83d70675107670c88511e2d106678d84f91e2d0ff678f81b31e2d0fc62568f71142215ac40f40f7888602e435d81eb0d3a05b490d921d0a921acc8c080f6822f0fc408b81a98016358a08bc01d022e0fc41fe8ed7043205241c081a91dbe168c76243fd87fa380c46785671db50ff62b384ad0e7a0dac4778edb067706d45cd833a87e3007410680d887bb11a4128897883d704ac6f383dd06c611e40f543dd86d604ac6f389930a32116c1b1824111550cee1eb855b0816116c7da4117803a045c106c00f001615746b54117822e083419d8ed709f20e2e2b88eda8677007409580a50d1e0afc064820b051e09040ce857505520c340c881930ae21dec337847308161e145788f0c852b05fc3cf423f867608fc0ac420d822e03647668149095a17c42aa8f711d9e456409981af041a3804128856f1da50836105808281b31a3c06482bf095a3dc406c41d19eea11f405c819d099e03da0cec47d1bcd01d62218074822f15ac1c58ec880eb02e483f80751bcd0246005800f1a610076048801d020b002c69a4091803a002c6bc801d000e002c66d801d020a07440ce800b07fa007408283f103a207cc2318117083610b48578091001634f410683dd0af90676003800b033a106414a8cda8833002c6bf8d3d07ae14a214ac12b1b06) (q (ReplayFast.packedGroup 6 0x342b58eb7000200ec10582cf019513761e38097091615e46ad8ebd1cd62afc75c8019085a08f486f44c9803a15e45438ebf022616bc76044c581a6107a23ec6df106509c62b583c7012e04ac0068d3d1af615d4138847d1b0510060958d4d08021c9a24ec5a71e8111f6125845b0c3111162d1840e878f007476a85750af23cd475a857104963cc41e385a90b4a3cdc797831f173e3a1a1e3c01d0af23ad42ba8f3504960f1c12e8e86878f0c7c22882af1e6d0e36167808109310bce3ff8d64858b1ee45e04283801a13ca035ca9100d637fa10ec295041b0a743cf41db9a3e16a469241cf829e04020ddcebb0b523b02074c0e91e0105ce1ec8cfe806f0014239401d83b600dc10e855d006e00746c981731bc206ec2d485711bb506ee01b8dbb003a364c0b985791b5e14046f0401d806e370c01b8dbb049a3034608801d0af236bc69a800d0cc204d41068507058a0a0c17981cf0e462e7c20787ad1bb216940dd40378aba00da158c2af0b0d019e4b7840e806f15ac2ba8067006e3c147aa85711e9a16a423d87e91b0500de03382b1006e04ac00e8575098a38b2158c571011a019c01b801d0aea061c7828edf1e9a077c205800d1b05019e2b88066855338bc2d38e26850b36142d38d7c844f169c77f4067803a061c0338037003a089c76d8ed71dc206d42ef83c704c305041d58ed8844f00dc0338261049600741428227067e35fc0068492850b092c5668f71044e11d2130cec51e0213947834227973e1b92033c01d030e019a0edc1870039019e00e81db00ce163c701406783b6019c01b824b044e102c0b98e28844f0074006858f1a79076e033803704a2076c76d8c790f221fa46b141db806e094400e8b9f088a00341d1819d984a35f2033c037025600747628067098a384a074c6291dfd019e7808acd0f1e1ed43c88755036a092c6418c87025643dc7b582c5004235ac0ce80e305560ac400292570a9a019c24e8285209900de1138571003a061c01b80e90af23a9475d8eb71d463b0436d85a9067e098475e84eb04820e3467c8009092503a601b85791d7637f47518ec10b5216fc1578020806f192400e847d02e600dc074801d09ba3fcc15441738b1e007201bc5791bfa11f43248ea504ea3a8c1268eb71d7a19cc324801d0042038c4bc845b006e33e487c81da806f1d2456582a10d061a140b9803688fb007413d801d0b1e11f4245c5791bf911f624585790a5a11f2245c5791d4a3aec75b8cf90012076c276842d00363ae223ec02101c619242bc874904ea170475b8ebb1d721824564861d2372283a23bc14f0bc1101e22d8ca686f315c474642278af20de20e8c3d90a7500762ae801c835b2bac20386f6803b15c400e81ad01563dd42bc84bf044e3a346d08e751d2239ac0e88e930992424c29841d188fa15e4735856b1d12109c2168da1036a0a7c0e88cf0844f00740d685790ad6089c7808ebb1e76003c0a480a50bda3e9a113c01d035a3dd425f85790ad602ac23b8ddf0a7e36bc6f08dd7099216a41134477803a06b42bc856b015611dc75f8f050bde3cfa23bc1ad003a02947d3824108fa109c21685790916003c2f5847706fa0dfc1ae87df0fc63dc429d8c791d8117ae00e81ad0ad611f42bc80a51f4e09042458427085a0c7c75b81d1063e11f467c91630eb63af2245cea5063e14c478341ad835a3a346d0848b0aea3a42245cdf10af239ac12885a3081506b62bc81ad043a0dbc00785750ad63d3475f84f91e7d0de62ba8ebe835b15e40d68ddb1b8614fc0a18de0835b15e400e85eb001e15ac0d68379091637f455486c11c49122e23987910a7617c475d41ad863e3adc001886b0c92032434782bf035a433424586c71d7917c612888551e750de67a78e2f06f23b022f5cf011c263a9418f810b1e0d17a62b78ede8b0f161c5ab401d8ae200722f3c5731d7d177e0da85a9020116be15784c889cb092c29842e3855e141a0a1c5a90dbd00762bc85a3003a3a347398da11cd615d42f58e90803b15e400e81430af200741718daf1bc2376c2d485750a02377a171c5a30af2007417184e51d7615d47a6824b00420abc239914089cb16a4249833e85c73b047a785750bd63d520cecf0105c63a920a1cea31dc23b6c6dd85a9036a04040a4856b1dad042e128853080df050c037401d8b4615e429f84e509ee15d400e8e8d1ce63a442f58e6a803b11f4213842d0aea15ac00e8ea51d76356c75b8ebf0c163ae40858ebd033a1d6c67c44e58042168c2ba853f08e61e442e8808d09ca116c2d745d19ce639ac5088e8c8b5f11cc3db801d1d7e3a8c8b190b11d79168e4ec8d6b001639d229fcdaf003a368227bcdf1003a37f2272c4f709ca3afc296c24d1d45139618f8e8d1d2237c40da852c81d3139407445238a7e148a158c2b1214d163e2bc84c48afb092c12ec1e321ce12da12ac96f19ee00146ac419d88fa0674820825d04a9157e3a98ce3000a34c2048c0910cf5155e1258ada8a7f00240068cd68a4733ec0028d5e8a231444687800d19c1144600280091ae5140e28185108a3b112428f451199d60034669450d8a1a34340068cde8a1b00140048d708a0700240028d448a030084157845089ff002c0078d3a89f739fc0068d5689e3399c0058d5889d300340078d4889cb1a3c06482bf044609dc1868886835b) (ReplayFast.packedGroup 6 0x3e674382f71ce60d3c0668355062e0d1c2d28e8b01f20d2c2d1869a86970e0c2b48e88868f276402b431793b20d2a17bcaf9019a0d5422240198862006207cc42d0862006c74740cd9d1a39d474380cd01f20bdc064834f048200841348465236a038c6d042698192090418b834704d237c21a3cda11cd617347484317857e401c6f842f7819a39ca07cc0f91d0d087e32a887481f3087c1a780f91f3d087e10f82f706d615a400a421f843e0bde2bb8df11ce60dac07c834706960bdc18b4351849a232a066ce8706a203340f9834f10421fc439285770ba236821b1c0051a990d460668df10ad215dc1a88e6b07ee36821a8c5691cd633c46d0814d1d11074e0da828282d319fc0e940cd82d23a1c748834f1f3e234c49f80cd00410d3e1eb8da082d339d40b48e871d22118c6d0895b1cd505a674381f31be205a42318e9082d30d2c1b58da11a9a0f5c002914919e210b40f680b911a205a21a5ce9108c60d0c6d043479876368210fce9108c63684749821f1cd5037657c840e81b72b3406e80da86870f5c2ad433588fe10aa17bc2650aee02e417b90410bc60f920b4c169014d0c5e3338cf485af3f5402f4283800a01948b884ac84bf0f5c025421f87ae06d44ab40db87ae0d2a015c3d7220d005674080151ce6312c6238e89005639d41c1825f0bb2087c74380db0d1a35343d386870e4e0edc1dc845f08ba209c3eb40db9d0e0e0c74982831d22008407c882d1be2036c1198e8f13b21c2a141c96108c61fb47c8922f0041087e744821f1ce9097e1c1825f1d19087e4ec807080570054739802b0aba3a1c7358e890ade3a4423182811d1e09cc6788da10042087c32a8df110ea2c8c1ed4273829e093a015ce6b1d123a3457c85a51d160afc2bd8d4d008637c40a28cf1102a00ac7438465019218ec6d0402b81920d1c336843b005505f6406817a802b3a0400a8e8905063a1c0be8e7507062014139417d9d0e09cc7358e8902fa2014678837f209e0d8c7478df104a20d3a141ce890aba39d41c1879908b6109c21685a308a909ce2b78e9084e3131c2dd4261870e053c002868b06e101c61c18070843f038c1ee40159cd6005410f8e8084bf36844ec8182843f3a346d08e89043e33c41eb810907ee37c210fc14d1b41060e1eb8302802b39ac7408e731d123a3474380211b420f5c0da801519e2087c73a8383030606046f8421f9b420f5c0da801519e2087c6f880ab1d220fac749853d06763a2a10fc1b507ae45147e784ca828b00140a241a3800a103a0c1c3d7173905f61938474829b0f5c0da8014828b053c1c383c11506244c42285e50e1101c6255879b1f02126a036c0070685009e00381510712405c16b80270b160c5c3d1818280833264820403b849a119c250874f02f9004e010803b1b7600ec00980411ce60f1c2ba8edf07320d9c21685791d46135c0f48e02808300ec2bc8ea300260e641e3801d063e3b84257857106ce3b6c21685a90ef900ee2ba803b002615ac1cc83c700820d9c2b8842d00da01c457c86e5059e475c24f4071878e004c1cc856b007601042b88367085a01b40388f4d1d2216941c68f4680e30f1c00983990ad600ec2b88367085a01b454484f500e21ddc1c6801d20de0f3c268838f06f901c6216812b1b42135c038406d863e01b479f8ddf1e9a3d54074c1490bbd01b618f824b158e01b405fc00b1b0901c612f84f68083004c01d8399078e0d9c2b8842d00820f1c009803b0ae20e641b3842d00e20e641b3842d0ae22a2419f85090efa1ee422d84bf06fa0f3c29286b305460af422881fb1d22082c900833480e30c7c020c33f0efa1c942638de11eaa2b347a7403b8aea00ec009856b07320f1c2bc8eb71d7e0d9c5448571099210b44ff8eb9102a01c475e80bf143e010473540bf9d6e045424a825f1bf901c627a844b00e21b1c10f837d0a2e09ca01dc57500260f1c2bc803b1cd60e641b3842d1d7e1f34020c1e91bf900ee2b58eb71d7e0e641b3842d085e1ddc75e401380263b146b1800d007639cc6dd85791d4613cc1c585a504c2178201dc0131d8a358c00685791d460c7c77084f30b520e2a009c5750ad6004c01d83c70082051405f80e9029a3a4c2d182b0817f01047488d83001a052c1208293017240c407381590f3e0dd405f414b8646439c09740e980261a341e3803b008203a40a2814d0295065e3a38dda829b092c1e38adb0346053433081b704161e4452c414d878e025c0068271032e08f46c0414b8496311c62585a31d12368420583230b0e1004413814d02960aac15287d0828b15ac007831f028a3d5479f84c702920c8c459810d848204320a2c24b001e0ac4036c31f00da3d02074c013007603a41418d8281d3092c12e85a309e501061e38097025634f4716800d00820d4427b4041856238ba01dc57500263c1401d8e7500823c1205fc11f032101061258b9f058a15c4074403b84960c7c78382af16ae1ecc2b58f7110aa3bf2009c575003a010441983c7012e122c2bc8e6b017e0a4c2b5803b0ae213244ff8eb9034a004c8df81b90d9611647f74041807620cc2bc8575078e025c6fe801d1d7e15c42b584c913fe3adc75c80131d7a10c410a86730c6617ec3d8845b189a4272009c01b0d8e0db4009879d0082051201dc575078e20cc23e84dd086215e46ad8e6b1d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x196c0304099806205ac6e140318ae600c201dce0d12c2381a018c031027205ac1b589351d8a15b418183831dad00c62b9803b04fe04e40b5801f0ada0dac00187e50fe21e843db80990062108c1348f3b0706183c3cd4031842a427426f85550482064c0a0813f037e00c48af832f0baa464c15984db0069108e7a5922b1e790266780834308b612b43a8840f0b523c1c04c80211c260d4424a40998856133c45b403b8ae6108c00f81390aee15b400187f100763cc49158f2c809711942318e2c8077000c3f8804b1e9a43644b0803b06fe3cec04c8e288097000c3f883d7009648ac01583031c5a3cfc1bf8098884705ac09c857700061fc477d8f0100563c1213fc27f1db209fc09c87a1084509fe09c816b08a215cc13f8f4300061fc4915856d1e7109fe2b987a104fe00b46bf44519dfe15cc24986291e01108e13f845087bb27bc77f43079e861c9c6bf416b82d60c1c6dd438f800605f2183c573060e05ac09c836b126a07f418143078ae605ac09c8ed5060e3b6a0b5c55d071e37541c7801f0ada04e41b58d3507ba364c2de816b1bb90f76404909b0aa50e3e2b981390ada1e84434838f1e5a3cc40c1837f209e0d9c799842d042a421c2bb8f34871f04e400f800302fa0084211838f03da15dc1ee8e2c884704e400187f1003e08542bb8d83084605ac225438f8aee0e3a25dced90b4a3b6a25acedb0b523b820bec7f102f912be77b85a71de5126e6e485a71b8d122e1a18f4e88fb11a41a1444b9c5200ac716442388ca16142174405884635fa1f1c69f21ed0e466c1856f1afd0e3e2568f7708fa3d8a170c3d71e95007e00f84b505c2007c6dd42e1803e04e41c8838f0f521fc476a8cff1d8a012417043918aba0dac1c8857311dd0e4676a87a90fe2441c170438f99fe0364762436d870e16da183c7a90fe200ac170c5771dbd09a6202834280bf0f5c415401f8366008409c801f00be084c225405f855e1e843d484a10f6e1fc440687691f1e15cc02f8f4b1a3e09a479891630aba116c80c8f0084d30b8406a8e2880bf1e8429d401f803e378400f813900be157467280d91b85017e02f8ce51baa370c1c2879b08c601862bb8dde80bf0e3c6728dd51bba0db410a8785060e15b46eb401f8272017c00f85731e9d007e0c1837f0686116c1eb87a10f6e007c8278d25070a3c1a00fc01f1ea5017e02f80610aba15b42b982691e01018609c805f072215cc03043918f421e141c783910ae615b468f83b31e750e3e82784570aee15b465c838f06d10e462b98f4a84d30e4468f40619e621ea478087f11a3e01242bb8f4c80bf04e40c1837f0686116c1eb87a90fca1e843db801f04d2430c1f1401f895a1cf410a909d0aaa09040a0813f035e017c2308061003e3e8c674426983061ea43f8848b04d23bec91583850ada349a134c02b04d212562bb8f048917060c1bf87a90fe2413c2bb847c87c7109c8b1842d1a420f8c78142698ada09a223ecf3300563d421eec46507ba10be1a18f4c827304e423e8e80827311f473980130272007423e8e871b420d8c01082e1092611cc250842f1be104e623e81391d2510ee3b487b5087511f609c85791e4215cc78d85a90b6635d222fc2131e350d1e126834688bb12943b384c7019a034c459445989760ec2168c00b05a111462b98eda889f004c67f417382e611ea225c5731bb510ee7c880d4885f20343db876901ab0abc263922f01aa2ada1c8c00f1e760e240a883f71afd03561c880d4884716a46c24401877611ba1fbc06507350fae73b800d1aa104e609c85791d910f762338422827304e42bc8e8086c70d8c67841398af235d42bc800b07ba04e478a83eb1a220fdc78e821b0ae60f0420743f787b21e141d9856d1e2d0fae00583f71e3a07b41f543f7801605ac1f5ce1900760f962bb8f1e82d70854312800b017208fc3cf814102d6046c39a87db0f0a0904216880b21a241021eec3dd0af235d21efc54508b6016a1eec1390af20f7477c83cf1e290f7677c856d07ba372c0058d111e2e0b4616883de87bb15dc2b685731e2a386478f8f1b1e2e182c78c83dd1e3a006c0cd844f057a0adc29988ac87bb02e431282150ce608fc2fd879f08b604ec82043cf812e008209cc55d027200746ba41398aee002c00e80211e3e372c77c83cf1c3215cc2b68f1b1e2e182c78c85c11e3a085421a8d110a3204e409d829d01063fb427043cf803a1614211821508b613ba016c00b00590f1e79885a51e5d0f065fd8f1a873310c45cb42c78dc21f24163438f8812276a1c6c6f11c210d3e7818efd069e3c121b6c007036d0d3e2318b608697118c43f434788ce144a18bcf370b523cc217bc56d1e5909a61c183851a35033600185c881573a3405582f713b239d2055c317015600840668da106da39ac46784f6819b0c5c05580c9048209942568da115a239aa055c2691d260d3c6d08e6b015637c44678020815706d4066831701560d2a134c269068e39d21c5c2c7026e0ad21b6c34f057e099c8038e91119a37c207cc0f91cf10c5e746831713b20c5c7398021068e39ac6d0834f060614a42f0837f070a37c40a0909f19e10d1e1a7830307060d1a1a5c3eb1d210d1e2b68e88862f39d417bc55d019909a60668da103fa060a066c0cd1d1903e60068d52819b3a1c07c80cd05ee09a41a789d90095) (ReplayFast.packedGroup 6 0x3cca197cd1f1e360b246bf42f7800a015a16bc4d30bbe211c0a08127024a082c0c98336858f3f0431190d313d10ad622b904f173240fc11e85a107a6191a035c1f300d50a7e00283f684cf18b41f5426583660d8a0b4c54702d108fe27484f0843f150c00d41ad847a139a0bac3f90035048e0ba843e81f315ac3bd40dd8ffe04e2055c01b0a7d02466d081231d0e006c73580911d0203742b880ab0ad6231c00980f91d1a33c410f84771d1103e62b5903f209e115c1c9857507c10376055857101f206b410f857101b906b60558571209e1ddc1cb8e8d19e23a240d683ec81f325ec1208281047e13ec29880f8847f102c746421f9cea004c3fe40ab81223a04055821f1d1e39d4218823f002633c42b88e8d036a0a7c2b58e88847f032412085a308160de210fc0ab003615c474685751d22087c7398013159a06b60d68790843f0afc2b58209040e0904147840b0ef60d8a09bc3c508a60da2055c0ab1d1e39d42188e930b4606fa055c0ab1ce63a4c09b8e8d15f20244740847b0a6206b412090ab132a1262109c3b50b3906fe0668020815704dc0488e8115f202aa09bc0910ae23a02055c1f3002606b423d409182463a1c00d8e6b0036084c055836b012202ac09b8e91043e39d40df8061849606644b087b3100e1fb40308b56843f092c05585671d1206643d9880716ae0a8c10f834a843b11ec3f7837306ae1422109c01b01560dac04881371d263a44231824b035102a600d80b9075e08fc1d2821c813b11943f7875510162084408809d083602a420f41ff88621f720dfc5671d1106c63508020835b0d8c23941a98bfa00820adc82b00ca0b5a0a1c3870ebd048e2ae801d1d02048c73a413d887a1a7209bc56f0155048e05585671d12168c03840918ace0052028c493027100c60558e80803715cc00d80ab0af23a0400dc1bf0062006c04880510ae61142048c0310121014634780c9057e082c09e8050806315cc2bb801b006202940ad8143035206b471481231e02003c2b681370f0e04e479d41ad803600c40a1815b014a06a40d6800f036217cc22d86f90fce1dfc09b41b195521f020d6c01b0062050c0ad80a5035206b42ae82650dc217cc104873308b6084c1c582b90df214cc3f383450efe0b1a0d6caa91c26101c2bf86f8835306b40078615035106b6064868f057e09940ff813d041606440d0855d1a7613fc32b8e1482b715dc018801d07ce056c0a1801b014a00840d8800f0f421e140d4842f08b6109c21584bf035a038c29082a3040e475c7aa8f4d07ae2bd43498af283631574782415b828600c40ad800f08d2000c1a181390ada3cea0adc14308d2056c0d881bf8aba00c20adc1430062056c2ae85a2828715cc0a14137801e099409b82c7056a0822091c56d0245050e0df8143001e00c400e8422837f050c00d800f08e61e140d4c0c90d1e0afc09e82f6828700c400e88028063050c6ea8573028600c400781a9037e0c5c3e041bf837e050c13342f786f60642133c01b04ce3cd2116c5671e5906fe2b981a90062050c0df83171e620f5c1f782f6837f006c0a181a90c9200c4007847c82b711a40ad4143845a050c0df8de10aee377c2b98269065d0f9601084c7122106fe0a1801b037e099c6ef41bf8c9206fa116c45f028715dc1168031037e3d542b981431e9906fe2b981be85bf119c4a28433094108b62b9822d0c9200c400781bf0042118c386848a837f00c4007801b01920afc10381ff041606fc02842998d2e3d2a0adc15b003508b62b9822d0af20f92116c5790062003c00d802105be08b470c84c904ca0a6216fc2df121e032458041d19c5e38a40e88ce88993104c79042038e1a00820adc203019100c60188efb0062370c2bb815a865f14bc010415b8062168c0d4803102b603ac2dd8f0483633c0417d8f0682b715cc00d82bf200e056c1a18f00806306a40d8800b1af2002c69a85730aee0cbc0058030865f006c0058d83057e05f480380210eae34f4848809c836306a40d88573065e006c2bb8dd508fb0afc8038e231e6211f479a42998dc208241098581058d084e13282b505320dd20d8c5730352006c2bb81b1071e377a0d8c1b1071e084a0d8c2bf200e0e3c0d8842e892b119432e41b188ca38b20d4c1a90af206c222fc5791b951146134840e835315cc2bc81a91e29108e22f8f20835315e40d48f210922104e2d48f1a865f0c5c20742139e9a084c7aa41a98ae615b40d442df88ce080e2098020835315e400d81a9057e080c34785f5032106a62bb81a8845b0afc8038e188353000c4358f1d1e2e0afc1168f1e82731f943f88998820b3a4c2d38e8a803f1ed416f401b8272006c2b980aa8037007c082801a803f007c0d4801a803f006c2d1855d003d0ace232922e806336146bf8d830b52039200fc01b0b4604e400d800b003e00c42bb80211b0635e440a884902fa0f143ab83511a7a05ae05c88dd075d00c600d8139006215dc0058d7901ca360a018c01b001615cc0ce401b827205ac018801b1b8615b46eb8383056610b42ca42b3884e116c42f401b8ae6006a13fd21906b9006e018801b04d212446ea42699bc216a46ed40998776014a00dc099006204e46ea856d0035018643982a30695006e134827f003610b46eb831b00c109fe6ed8dd71bb216942e28d3484d315b46ee8dd70706)) (q (ReplayFast.packedGroup 6 0x154036904f207e10241bf828108ae02cc0258569076212e4321820b04ca01e407480fb05aa034a07dce2f1a4a12547a040e99e42386420981171e2d01e67018cff1dae1254764404b80f216a4074804b13d503a67648e19068e3c7a059c05500da413c81f840906fe0a0405985690762153c0b485b505d6037a069cf171a3607946eb814706e202fe7d4913e816701e405f85a901ca377c0598d22817f34446e580b3828e177a03cc3631e410156036828108ae1ddc462807900aa052405f80d30b520cfc39288510165034e7178d25000e089205fc4b502e501567a08ed71a3638942d4805480f3099401084a100f213e413481b680f33d0421d8ed680db413c1bf828108ae3d3c76d80791e3602fc0f690af1c5201b479d40bf9e360a0476d904f207e10241bf84571a3e051c00381571e9a15a41d884b90b3e190a03cc4570eee23141fb8f3a80db11941248b7080bb0174014809100da0c5c7988f371c4611d47b88dd5036a042c8ac8f350ad23cb2036c07900d902a67648935021101e605480fb00f216a423a8f71017e034c0748dca81a7034c24440e9836a042c8ac829b1e3e15a478b40bf8b5215ac207800b1a6a03a46bd40799bc206d405f8f2108ca1c5c03c842d029242bc7a040bf8ad63d0405f843881f72aa47178d930bbe11d40a48f771c4a15ac70c8569089502a67148f4f1afe002c4a284a11eee3e443768f1b0ad60b5479d406d80da02a40e840d39f220acc01040a9815216a423a806901a63ddc6728d1107ae2082069c5a900d233942d484751ee206d42a591590ad6346a059c06919d101b668f80071c523d3c03683e51e3501b67a7802107de15ac79d405d8052024402e83171e623cdc6ea81b50bbe152c0a48d1906f23cb202ec029012204ac059806d01a6017468f8cff19ca177c29881490496086468d405d828e001c07d82691b7601746ee40fb828e177c7a583d11db5034e7a78f531dc2378469281b5022102ce0148091025602cc1bc80fb06b215ea059c0a90166347c67285df0292346c2b58d1105f6118c10c40b38152051c003806904d2008420280cd21360a7a054cf4f1bc234940da8147000e021621b813080db0de4054405d867e1e1c33540298122159c014904f050215bc1bf805d1e5a3b5479a8149049601b471191c907d101b6827837f03da375468c88b100ca35e202ec029050215bc827837f0ace024402e8149016601b40258c5f03be06a476f406d812200a422b82810ade159c02e80b301a6052403687771d923c7c70c885108ce1ca404287910d324422036c09100520a042b7857100d906a61288e0281a73b847aa8e2f03be214423380b70f1d02ce0a480b303da0fda059d04f06fe15bc1408ee11eaa055c2b88f2080bb3d041408ed70ade3cfc12585711e2e118c0d440298ace024409580291e5a3ccc79b80d31daa19e410a8e2301523464003805d0b0602cc1f440d38ace00a47968f330122034c71185711e2a03dc0aec56f1e69034e2b380291e5a02440a48f33025637542b88f1501a6346407d83db073e3cd2069c1491e66001c1c3856f1af23cd4032833106d900a6048856707c2080c01480d305aa002c0ae8d6281a704ac05483ea80530244101814907c2159c20383f9081a00842b780d3001600a46c1440d86d6052409580fb07b60084120817901a60dfc0058c5f08c6360a203c09104060f842b88d750042002c06943f9840602441f083f780420fbe13280d287d706cc16ac02101a7131c0a48473094a000c45985550f0a1e443b3880d041604648ac921705aa034a101c3e10122159c2b88f170ade3cfc2318d7b0016080a1f0cf530ae23c8404885671e820524095856f1eaa09cc1698afd1a4a0dfc1bb8e2e873f09040bc867310aa0dfc3c940a9815215241cf859b02f2264a1b1cee11eaa0d8c692406d9a223c7c0368ec887a702ec043405d8b4e01746bc43a59eaa169c7a343979e32169c790438b88c6080a1bcc3a51f8210341d7437782f20f6a1b9c37706c90d8e0a3815686b302e424c41b788f609940db4357848204dc40a844086530f0c246432588ae3ef48278b99207e08f41ac8325065106c6002814a825b04ac2d6812d01220ad40d8434b866e049a15ac02f056a06b219bc29d098106c66ea8de1030e06c2130c47504c212220d8cddd036236ea16bc565040109867c88f770dd904b60488373025a0b5c1309203005e061c818834b0b4e0cdc19f87b906c603d4010825d05ba09040ef820b05ce138219bc5a708ea12247bb8f911d923b7c0bd8ed484c3061c1a585a708ea0cfc23d8f770e623dc410b803707260b1469182611b05085e7648edf042e3b5a16bc12d06e602440c380130256061c0d685710b5a1b9423a8f7106f20d5c7aa8f411dc2246c69241ad9f7a2e640d681e711d104b61b980910aea0e2c095812d030e15bc19b839707a60b5c29e81b11e950b5e78e82d71e350f4e79e82d71e750e5e7648edb0a7a3b5a01bcd75006e34421c9cf171a360b246bd438b8ade3c847a0853d1e9d0dee3c887b716dd0de679e8f4b07da34820e7c1b5039d0dce04885ad056a15a42b580c50ace0d8e2d686e506960cdc1ab8f511e3a073476e435785ae0cfc7a682c51db50d2e7aa8f371e42073477040c5a0620b1c091822f044217e40ac8fff018a0d9219bcf3105ae) (q (ReplayFast.packedGroup 6 0x1ce0398f1e80af02cc11e8b9902ee050401485690ace015c12590fd0f1e21cc05783c703c502ce01485690166159c1e08ef90afa3ca46bb8f2700323c92059c1f30ad200a4095856707ce02cc0bb805d091e09d407980fb049615f40cb83c708c61dc45c4843105c103ee0f583a31c5903ce1ee8038816702cc02b857d078e05b416287f10091015e2868f3503d6015a059c3dd0166092c1ee825c8167143402b8f08815f092c3b88463085a292a053c24b0ee2118c162842d10ee292a01fc00d029500e61d18e12806737542188dc280531574014831f012200e40198187007e3b2476b8dbb1ac6004c67f80050ae211dc76d40398066061c01f841c806f11341ca4033806e092c5cf80330ad6029c01b824b030e004c01c80af0ae205b2057c24b030e004c095891b0f1e1ed47b5820b0695029e2be8037806e00cc0c38013025615ac05382cf0756082c86b81e1110e0a8c0fd87b71b0611cc0028d22814f00dc01980a70ae207aa053c033030e004c01b81028073346c0d88d7a806700dc014812b014e00e4057803280eb41041878de68073029c01b8075025600fc16781a50756082c11a8adb030a092c0f080391a2a35dc443846b0cd1029e01f812b0052031403a8037030e40c405992030526033c15e80a701d202bc1e040e9867e0e8c1628e1e81673c7c1258d111aea3c5c0a78005064501d601b8029007e048c818804b019e0b1c15e8075059e0eac443820b028206bc098878f0f6a43b478f40758ace0f042be8075034635da01bc56f025615a42ba80b3059e0eac1058235006606145cf81e10492221c15181fb0f6600dc3db40b38aea15bc01f83c108ea0e8c23d80379ee200fc78d8e191b9600dc059913e818b031402a40b3828201760c4812480ab115c017851e807f017402a803f00520c7c048818702560404059856f015d02ce01984ba80ab0174014831f012204ac07480f300aa02be901802f030e02ca02ac029063e02440c380af006704dc019805506cd02ce818829301ea033c15e86f3014e09d405940f381d200fc014831f0122480c017802920620a4c07980ce81d300a418f8091007e042c6ea80e901f5042e01f8029063e0244085810d039a3cb46bc850f1a3104366918f3f0a1e360a085c029063e024401f805d206204ac0d6836b0ade03cc084810b059e05b4287819c821740c41058235019e067c092814103c203b429c41099a3635ec0f281d31e7503a62b780e880bb00a418f80910212480c017805d030e3b5413090310526380c06782bd014d042602e803f00520c7c048818702033b5c67f8d630a1e36ea059c74906310176014831f012200fc81880b3005e480c14980cf01e60172053c0b901fe020c3cf870f032100ce14982cf03aa2054040836100f600ca02ec029063e024481892030526033c15e818706d604040e68ddf00ba03d437983a304ba06447d78e2d0482465405341018afa3cd202ec1cd1e7e3d3429e81b500ba0ab408040f3857a1bbc35986ad16ea134436b85470a2e0b3c5cf87d9161902ce079812b00520c7c048803f035a1a3405985d9020607347968c9f041e3cca081cd830346348a059c029063e024401f80b301f503ce01f856f01e603ee6eb8ddb19ca051469a40f380520c7c048856f007e02ce095836b01660b3c1d5820b046a05040c281e1110e0a8c0fd80ed8f661edc7b8913f065d02ce1b580b308f60cbc29e839281d307346ef40c782820a7a01fc029063e024401f80c5a09e16645cc403f80520c7c04890310246012c06782bd007e15442a4839d065213440628364807f00a418f80912062048c01f836908a60cf406381a521ea0752063c31f0122012c06782bd0dae040a057c3c7097607340f5403f80520c7c04890310246012c06782bd058e0dac01f837f1f060e8407481370756221c06f9191028206bc189830d0262031c05740e9a062048c02580cf057a494c062ccbb0d6100fe014831f012240c409180c50096033c15e856906d60d9c229833d079a1bd42b382cf007e221c1f38081028206bc07f83130262123c3c8852b101612fc0698ed50dc6380a069c1df173d01e6079831880db34447648d75000a124a02ac75d075500f624e8f38805315740958029007a2afc15a403d80520454096812b00aa00f40368f2e807b40c41d58137059e06940ec83c3053a1b4c076822f238e127c01e91e301ea033c0c28887002646540b583090616041c2b7848f0bee14aa036c02900da1b9403c822f024e05047cb82d680f300a408a812d1bb201e403686e5005204540968055016734747a181cf1e7101e60368029022a04b46ec80130dca00a408a812d1e323d247a182610a620bec0868e2680db01b40148115025a15c478c406d805201540368115025a35f46ec8d1d0a1e3ce2036c029022a04b42b7818700263c6402eced9039a3d1a02ac02900aa01741d582cf034a05042b591c70c0e184418b8f311e2a271c6ea405d80aa00a408a812d1e5d0156014805507560b3c0d28593238d01562b38029058e031408a812d0dca35f476c82f71a39012e0cf81708053017414084570052024402583171daa01a468c81ed215e388c08b8f2c8097413c1bf828108ae01b402a804b03da42bc03c80e9016605241438e2f0bbe364a059ce251e8216a413040799c0612d41308ec88097) (ReplayFast.packedGroup 6 0x3b611e80190256019c2b480dd01bf15bc372406b895a12847b887b500d503760d280bf8756471c0f790d6815f03d416080ef019d028e21880cc813b383c4328e0880a718447804051801a02ba019cc170bf100660518019003a014476480510032007401980531b96006400e8f171aea003401f84ad0482092412587311c321cb41fd90411a21014e029803380a2006400e803280a30064028809d1ac602fc0428ed6817f358c00e85670ad23b6c49a8dbb1dbe06d44e5815b1c0633fc0bb805c813b03cc028c09d0032110c81880df01ba0074095805301da01442bd80bf12de04342c387a10cc21e445ad40ed9a6a02146eb40dd8892279a028c0190ade40c40288145057a04dc1d58b9f110e050412082490626264c0b44051803a04244b7805080a7159c2b480dd1a6a377c006805281bb0374125803f173e067412e40dd9b063d3400684f30bc20ab40f540bfa062480c0a280f5057a1bcc44380b2813b0064818801d005204ac05f8efd01ba15ec04e8f05029a092c0a28b9f057a038637980b281bb00a42b78f01004200a46e183d70a7a03b42948eff028a384c0d2826d025902fe0148d6b0ace15a47808dc31e0a06d41eb89cb049645741418bf31c26116c0708d08813b11248b1823d0c86147c84091ac810b003406e404b801a077200cc0a30096006476a404b8146012a02bc523081d012e00c809d0096004c095810300ae15c402580130052148c09580bf034a0eac167814121ae07bc90a82ed0ba60ed436583c908120df422d8085113636fa042c085036a3b6a025c0130052148c81881230096033c15e81110756221c0a0814e8223048c818804b019e03cc15e80bf01ea06440c98ed91b76113c2008d62817f12ec23d80130052148c239409d82060064014903102222afc1d5829d028205ac7648dbb1dae027405f8eda82d705040258177019e148c15e8887029f06bc042414b9d9236ec6b18cff0e023b6a088c1111d923b5c76c834d1ac504462b48567097624d423a8f7702173b248838ede82070064079c0291d8902be0718514813b3b5c1c18edd174a118c2f4404182561c6c5d2845b08c638340208de681370f5c0ad40538496014a04cc40f001a002466e406b826210640fd4057973208f419b4053825e11cc255820b0f22049c09481410326069487e8f470132360a00cc01903e600a4029801300ae25bc239879100d635ec66d8d3512360fb41c8406b80ae25bc255872f08e61edc3c8857521ca3cfc69183fb1bbd015e77e8d6b1a12053c002832304960dba029c56b0033006478a801900ae014c0198021012e3862029c12b0066014c55f8171085a3c643ee8d7480a700cc02983ab1e2e35d40a08111001a15bc6e585e11e35014e78c8f1d03fe35d2019c0291df100660198b9902822afc00c8029013a3bec0298f2f070604ac04d8f310ade01ac09987910fc6262469f91c91b1502760198b9902822afc00c8057005204ac0b8842d1df63cb46bc809d001a15bc12d808b84963cd2019c08b003200cc053c0f3173d00ce00c8f2f003200cc029834d1af1026e26a8f81131235e2045c0330032014c1c1808b034a0eac6bc8adb028209040968dd5053e3462045c09b0066014c00c80570052022c0a78d190172427c45684b30ab10276797838309863cc204dc03300a600640a0808b87063cbc04584c30ade3cc2045cf3502163cca029c01900ae3cb2019c0291df6006602b8019157e3ef45cc823d0326050405380330116389c7168e250296169426a8609105e21340814033847a029c55f803300a605ac79f405380523c12019c12b02e210b45cc81411f7a064c11e8abf0066014c1c1856f013a02bc6be8f43001a0d7404d845482e308f486f851e815f0e0c0a084c31bb502761c180bf060d014e79c8d7b0776003402984aa806708f4019811680c30a740c240338052370c81880290ca203b200cc0570d1a00a4057801900660f3c71280611c5900ce77e8e1304920d3c7828c83190e3c0c43a8a1f013a00ca00cc0af005200641d58b9f028209242b78e1302d334f46c98e29001a17820a5c56f1c5103b66b5850f1a1102be02b8029025603b40a581a507562e7c90281290482092c105812d030a02bc0f087b72486221a0a5c05701da05a40a5806102d70e0c6c187271e8d05a6076805700523bf40a6802901723c140cc87b3100e43b440e8b24829b3c1478181431a1103b602b8029025600640d283ab173e04a40a082410ade082c09690d703c2221c15181fb0f6e11cc076855e825b02e41ba84e08033015c096814b206204dc0a2801919b60d3468e40198ade053469a8dd91bba065c00c414d829a143c6bf414b9e723cf40ff8d7a825b015c0968116828b40c41499203019d04de15e86ef016504b60148eff0052370c29e856f1e01045e0148efc822307cc0958f1d1e3e229c1258d110c32480c05c845b1939042e87e915321e1026e04d869a817f02fc915409b8bba291c3ef408b849204cc3c8878f0eaa202c3da8465013636f420f8ab7016210b425f82a3011606e435841038b86162435a86710c8104066bd81991b0503ee78e8f19003235d2079c2491c4502ce12186b280af00a4091903100ae06941d5804b0c4605040678569057a221c0d781310f22138c057c50d08e5015e0598b990ad2050402b85670782)))) (q (q (ReplayFast.packedGroup 6 0x5e0c38029007e3b1400f803f0046006400b803905260074014805100ae06941678623238e037c309856f07520ebc0694023867e0e8c39280291c26005c00c802900ba01040a08022807f00fc00b801d1d9200fc025801f028a006408584b5034a071c2b78887060a13846b1800d1b76380c01085db1dbd012e01f804b1ac500fe01f801f002e007400c8029028a0a4c01c8061072e06941d582cf238e015c311814101be184c0e383a9110e0ebc151807f1c31018600f803f00c2005c00e83a31c31018600c8017003a0174020814100e500fe00f8019002e00e4149806100da00fc0d282cf238e188c06f856f01a500fe00c865305521b94124837b0ade00fc3aa83a50c5e351a02bc0c300ad01b600c801700da00e68188abf04a600e2036c33f0e4a0e8c0308293003201b40d283ab059e471c311814101be43f42b78e2c80db120441f847b0fc60cfc3dc83a300c2006403681930252188c105808b05ba1ffc6a1408b9bda34dc4c48dea80db34f4713846d0b8d01868188145025602e402e80ff02b205dc14b8191060a138202bc54f0279010619a91a908fe146c888403988922e8200fc067003e40c400c812b007212d4057833302160eac2b38060807304ac00c801712ea007c0148041098203747628017003e00e2020c01f00523b1400f8019002e25d400e8039034a0eac0948141238e18440a54039803a0cfc036847b0fc633fc76c89311ac5007e033802900820064095801712ea007401c8dc91b82365c02b84c10416037416e849b003d015e01c801900ae026201cc12b0032005c4ba8041005200e4260820b01ba014404540398032005c4ba8041003a00a401c80510ad2069409491c70c223be47838f0101b63c1204cc0290abe103a020c0670256005c020851d00321304105809912de0374372856f0cc20e9204cc04102561304105808b803200a4045406b8c3a0f9c20a40578ace09a2020c0390ace0064372896f034a0eac0948141041601aa01cc5690071002600488f2807300a419f87250f7243942868492802f005c02080190052051401c822f057204a40938201034a0504120805103c500e601480411df601040148ec5003200a4020801724060a4c0a290310072069455f83ab0252188c0a091c701be03d444382a3060a138403f8e1280730064014804100a2010400b8019005203ac23d80390efa202c05c842d083e0f7c34e4039805200e200bc0a9002d014e11a83d2802f40c400c80290082014c7638dc51e16342c6b68e4900ca001415784ad090a1cc41058159024e02c400b4053808200a476280570052010400c812b00a2069455f83ab0252050410591c700d607bc28880610b52014a02bc02900ae00a4020801901d60064014833f08f6103c12e808b0efa1db44058503041607d4262408b867e103c3dc851105ba140a028c2271e0d01060458041013208bc07680192062051409481270442056415c81a5028202c4100824103c6039c079860300a20aa2045c099008200640a282930116069455f86230252471c06f81c7110e0c140968ed50082029a045c01900820264009808b01e603a4818803f0492092c15483a501de1942079cd8d0b4e361a045c04101320cfc179804120620e8c07980b902b2082c077808b096d03ce70d804b1a7d02660208019025603cc0d28abf075604a48e381ef00c2184418b809881e7010400c80f31e5e169c79b40f380820262074cee90b4e3b92073ce650b4e3982020c187008102a6117903100ce088401940418082004c00c812b0152043416740a98082004c4b7840f003202762b886e480ff09240fb4041808208bc00c90310252049c033819f034a0504067822105720804120807f072e078a03fc13303c61e447b882a91616251203ac2af08e611743db902e806700cc0ac4067846a0a740934041815200648188067028a0104093812902b205040d280b900fe01d40748ec880ff194c1548109095e189c0104041847a082c0339203028a0a4c8188019005202740d291c70c46037c07a888705460c14073804105d203cc764404180ce051404e903124060064149823d034a471c31180df01ea221c18280e70546082c054807f1dae0e0c0208edc80ff06945cf81fb0aae1edc3f4807e813b08f403380a9003202741cb80fa813b480c0a29031013a03d403a80190202042e76c85a71dc1040600c8101055204261248097007e351a080c20b00ba050408f859703f101d623d8491001a2c2c10e8d3d08b601d204ec23d041600643728475013a12447bb805d001a04240bb8100821324d40854067803204ac08481270252079c03081a50ace019a084c0a9003204ac105823d021a04241cb82e9067e1f2c3dc8f2921da3b42086c23d034a0eac8e381ef0b260182084c23d041600644b7806702120774257877504763b72084c40f0cc2159c086865280cf1b9403340f3a25e10c41c680971ca103b619c80c102b102a60768019206202a40938129028206942b786510dca03ca054c0ed003208f407780a88207037c8e340a984160a4c05481a5238e188c2b780df8c4246f42a88301241902a606f856f013b040c054809c82070e8c207800d1a79027604e8d390fd221a2079c169074602a2077c145017209b407f805d023e138204ec09d1c1503b6076812b024e04a40f3856900c1) (ReplayFast.packedGroup 6 0x17632b8d5a806b006c01a82bf0412081c14788c70d4e017412280f500c20ffc13b4035857e0824103828f00360704078817f052a44543538081019e03d403981910d5a3ebc2e785cb006a15c419584030c09015e00d8cf8806300c400d8cf9063e33c2018c01b0ace15ac018831f1d4e015c18f8eb51d76356c2b4800b1d7e118c1a18dae80af006c2b380ef0ad600c418f8ebb1d4e035405583d71ab6002c2b4801b0d1e032410582fd0d8e015c2aa80e9060503be07380ed93fe3ae2074c27902820dfc23840d3803a005c09585191bce264c282817f137a07840bc91a103e2181204cc01701cd01562dc91c521e900ee153821103f5005600a8029007315cc2b88015007600e475385730ade3afc072838e8073075c2b9801500aa00ec069856f1d7e3b0401c8eb91d8205f43dc82cf030e082c01082dd1d45015601d80d30ade15cc75f84630ace3adc04c80150ae2061c02a8ea31d7a03a4403886f16c20904126816f1bf903a60c38ea3164a10b41b3836906fe258c6fe80a189fa3fba04cc68d01a6005401d85710ade159c2b985d91d7e3adc62c8cf908c642243f387ed10721ed47c88873164a107c216836706d2102422c81871d4601540438ebd0416093c3188b61228e07ec0aa81530596091c212406d80da08c4347403b8ae600ec75a408ba2fa049a01dc029002b005477d80150ade3c1404580b100760054045831f1e0d00ee04c8015011603a40a480a108c6008491788071eee3dc419390fb00764362050c571002a3be204cc0150ace3bf200ac56701323cb4074808b0ade15c404c80a1002a3c5400188450fca05241c1826f0b1a3cd4216864f0f0203b2050c0170e55026604580170ade028404c800f0ced026604580170122022c050856f0ace176479f8149063e3d540108075015e0262050c08b002e02840488571002e27642b380ef06923c5a077c01713b215c42b38f17017e3b22050c08b002a118c050838312c241e43f3842d0efe20bc07480ed851a0524105858d0ce2190a074c0b10115028604580170142039e18f80908143022c00b8091001e159c1c58f408117034c2b98ea50142005404580e70ade159c2b98ebf1d6e118c01088c71d8248bc4038f7712c1022e010856f0ae6028400a85710ace3a9404b8ebf1d6e37f4231831b085a05c473584cd19f208dc7f781b901160dda073c5731d4502862b98eb4802b15cc00a8eb5002a028407385731d49039e2b9856701ce03a42b785e681d30c7475b40e78ae63af2069c57300fd02862b9801500ff15c475340158ae2005477c80150ade3bec00b80a11e2239ec231831f1e2601fc403922f1c9501fe0508015002e39ec2b38f0f029215bc7888efb1eee3dc419390d921f601fa050c0150ace3bf400b8091002a15bc7828149002a3bec07b827305a601fe00a803b86fe005c2b8856f0ace15cc68483771c25005601d8f33007615c478e80170ae215bc2b38573002a024403f8383002e0c7c0a48f6502ae47242318ef51c662dcc2eb824107b634aa03fc0171d320c7c7b040159e7a005c1c18f51100a169c00a81491d1d00564b087e7105e3e043bf84630706005c0ab8c5f002a0904007828d023245b42c5820b03260ed430382050baa3bc201dc5670ae215bc069807f086202c400781490142187c1cc89330962096c10582150fbe116c1208f77040a00ec82082168143003c2b8856f0ace15cc0508431037d02860a4800f063e10c400b8f2b0242028457e837f1a2e0ddc710407f8ace005c06985710ade15cc1f480e700fe3a5c6798143002901fe0a483831e6a01fc21482410496082c1028ed481cf0e0c00b8f351d0e19cc07b800f029216347118429108602e410587e304fd034e11685710ace3c5c2b3856f1e7e159c00b82670862034a070c001213614d206ac11500363a8c015c0d50aea00aa06acebb005603540738ea701c2356c005821b1d7a08542ae8eb50ad23adc6d7825f086a04bc6fe835719f1038601585691d4a038475b40e79d4e3ae42d287c101cb002c6ad40e18706003c06ec1831b5d0356753802b03763b042b4833f08f61db43dc87ef101603742ae8eb50dda008406a8dfc81bb3adc23d87ef1d4a48ac6d7406988b606f2015c11500363a8c08a801b005627fc0dd806900263ae467c8d5b01ba3a9410d856b1d7a108475b40dd8ad63adc1688dae80d3045400d802b037627fc7538ebf1d763ae40348dfd049a03743d9909d21ee3af415185c1033503762348f7710de2dec1df4069822a006c01589ff1d723aec75f8ea7037601a475a84631b5e356c005834281a72c943d4880c80d3170475e855d042a3a946d7800f030603642aa837f06b633e2015c02b022a006c009806919f100ae08a801b00563ac423d87a100163572015c1150036034c7538ebb08f61fbc6d783d700560dc40fe8eb4816f37f475a8ebd049a02da06dc7ff1ab5034e08a801b047e103a05bc44908d202da061c029002e111205fc149015d02c600b8090815f0c8c8a88554814f003c0a481390f0e1c94332811a81330e0476f408b926e18fa03fcf351e663cb44528d1880e70c44064406d857e08a405986010d1e0644111819f00c30384067405d85760382025c2bb04c6082201fc1a5017e0b3a01cc5a701c9008e2638020803f0eac44380f501f9006606781ab0515)) (q (ReplayFast.packedGroup 6 0x8c6ad8021001e00d40028023003200b4018806d1d4600e40c98129007b082c11a8239090a03d429b4039800a12ac39b84730f6e124c406806508de01341da80cb00720da4105842d088e043c75a4039876a032c1b2812706fe031a01ac0231b5e15cc018c197006a00c41f383c1005a008c076809f001e004401c83c70ada18742ae83ad033a01dc1e58065138226ec4dc85b1016900e601e803100720f0201ec00f000a067201cc02301da1e6c231857703d500d601a8031078200b4007837f070a0f741b281250426067201ac031078200b401180ed001e05040b3819d053e0e1c79d85a51e7100c6011857901d900b600d802d00460054076402d801e006c0118e6b000e00640168eb91d461a3c105805c805b0074011801b01da39ac0078eb91d4e00b475e85670aba458c75b80691d4900b6007801b004639ac003821500b9008e04c80198dca00642b8839680331b9400c85731d82169c75c40198ca6003c0148051002e04140a3800700130e14004839b00b2244a007c031003200d400785a71d82005c0488029005a0142007c031003200d475c80170122011c01c86e5005201440078f2f014e159c01e400f803200d475c8017012200c40148051001e011c7a480390042008c05189110b763d14154897d074900e600c8031021600d401880411d82006401c402d805a0a12020c031003200d42d38eb91a3a005c048806100a2003c01082b1055e0b8c1d2848505520104105845d1e5d018600c80350b4e00a475c4047806200641cb80310032027201ccf49005202c4028802d1b0900660238063003200e40108091006234940d9806119fe0ac41fe4061808e018c00c8091036600e42b380bf1a35011e02380611ac601d403d80190072159c76b855d010a3b12030c06100de011c00c8073007200841578473090a1edc1058b57156e090404382e7025901d603d806100de011c00c8073004201d46ea8dbb05de128421d8d9280eb01ec030806f008e00640398039004201d404780878ade021a047c2b10bb6380a043cedf05c638b203ac029002601cc0108075085a033476a82b102b901ee030806f008e004c00c80730072008476482b10585011e00c8061008e01ce01485a2808f0064048803900c201ec2b38047017e045a023c00f06aa02940188073014e375c0698e25008e020e2b78f3e80e7003c00e807280f7006400a803880eb02e434e854f0aa20ebc2b383a880df01840188019007202440108d850bb216b42d5806f1dc2002c2b380bf1e8101be0058cbd198211cc3c8856f1eaa19842c390fd055601ba039c0bf1e2d018601a80311d8200640488039006a00846ad800b00c201cc0098ea31d4e0abc250848504160854041845d016e15bc75f4073806a01cc75380190122356c0058021007201d475a85670aba030475b4075898e09c445989111d7e116c31c8dfc80e700642b8803880c301cc0c780190072081c030822b01e901ce00c8091006a356c005802100723a8c157848504160854030845d1d7a03d475a84490d9a191200cc0350062005c0dd8063011e005c03182cf05b2069490280190572004c1848031094e0a8c14586230756050410580351d4e3adc0108d5b1b5e3a8c0fd84850f661edc0068751107a1dac7528373132620541e28dfd00f62aec1a89195097e044c75f91e9020d018e67c80358036018c0d291570ae600d2031c0310ae61b92023c469023900ae0f9802a807300c401c84b5003606ec01a82690122008402385a91afe00a40058f0100c62aa405c8073062e03342168431010e08cc7a54073806a00c4048801b037600840238269007212d42d48d7f0016018c55480b900523c04372801d0d76029426480a720fe379c79d847900e60e9c2cc8591020e06248c985d480e70d7c84f83af097a069c04a40638b5200a478080310006018c18b801d099204e42ed80719e7615a47a6406380523c0417a80cd054610c414c404784d23d3c6c2800b008e2aa44678062808f36140058f4f04d2011c031cf210ad613e47a0404783020dfc1af909f00c605043a24039803600c40dd80390052168c01a85a90062008415882e300ea3d345548041062d00e600d8031037609a47a781b5006a07cc00984c90052168c2058343026a090422d9041155100d60ed8031806a00c49018070806b00d4018801700e6011c67c808f00da004c00b8567015600e42ae8ea481573a9c6ad8eb9069a3ada047c887038e0512023c03100e600d400b80ed19f20694443828b035e07241868313062a032400983e71d4e04b475d8d5b004236bc6fe83d701c611848a28aa70e82011c359876901a101ce0188057052601c60188035002e33e201ac031006a01c40b183ab00e501c60188035013e015c038888700e715cc0b64071813e070c0e280cf128205b202bc2b7109500d60ba81650756027c8ab91f703160634067813f06222e640594031806200d407380570122035400d8eb71d7603b40558091057e00846ad800b00e23a9c1eb8207041601cc0748dfd011e1182074cd5b01da0cec060c0851d4901ce75a825f030613dc1bf804306ed01c600d801d1d6a0afc0cd8ebd01220824103820b051e03e42a08ea4806b039c01a406186820304106403580ae00c400d803500263a9c75b8e6b00c23ad42ae8ea5001e01c2030c4170029) (q (ReplayFast.packedGroup 6 0x1efc86b81cb0f9e0a94010401f81420da200cc367024e409c2604017885a0d9c1bf820b0c56022a000c003001a3a9475b80291d4611ec405850908b6005c75f8a1f00022c946fe820b1d4e07a409384c10176006200bc0030efa105c0898003001a3a9423d880b0fde15d47538d5b003e00da006c00d0046005c735400d802e39ac01284311d7a09ec006402580063adc12c8cf9004a3a9c0148012804b000c75b838302be1152006c0171cd600940098ea7047a0032012c0031d6e33e412c801705b639aa011c0270046356c1638cf905920042005c003004a002c0178e6a801700a4005400f83e6002e0098ea71ab6002c0074037859233e2013c0271d4900d62b380d48063000c19f402d9d4a036c19f402b8aba3ad2012c02519f100a600181871cd60394207401d800615d400e400d800600bc55f8bdb1ab6032c7528eb7001a1eba00fc003018a05ec901814520623afc09b82bd04c206946fe801f0259009e6ad80030d0100960d18d5a803b09847534019852202b200bc0030dbd005600184a922190046001847a801f000c3e040098006103a003d205007d000e00380030012003c008801b1cd63ad400e8ea70aba03647524007801e000c0088009003639ac00380251bfa0054064868f057e090410582df086a00aa00ac0030022002400d8417002a06ea008c00f002202a2001c027005200247358ea3001e002400c8d5b034a000c002803d059d000e0078025001237f46ad8005095a3ddc75d81bb0042000c7528097002e0074753805f1b5d000e00c80090042003c6ad8005004a12ac39b8003101a11cc3db8011059e075410583f3076a0f142ae869d1b5e3ad42168065021e013a014c0190036069404f800f0252481401680570ae6101400282a3005100b604f8041110e250420840298416006c04f80570ae6121425a40278012009408a801b1bfa00a400781150036001c0048ea31d4a035423984ad0f0a3ddc013802d1d7a0ecc023402d801200642e085670ae23ad475b89df1d4d009e007800700061f94256873108e6210c3db87850bb2045400d8009003216b4760803b004e011a014c00f022a006c00380091d46035423987850f6e00a475e83b3216200ae75b85691d7d00a623987b70012006410d855d0ade3b0475a8ebf07c6243a004c02901620c7c0128009005600b455485711c3100b600780b1000e051c11280210dd20c8c28584a10f22064c3b48131035e06441518031005a278c459403180623b2400e8ed4806302c400783bd0416001c0a38663064500b6010800f0162051c18f8007015e125a015c009001e02c40a3831f000e009477c8e13003a35ac6e18efb01d60c8c2b180650125002600780b1028e001c01280091c2608940578ec48013003c1c280b1028e001c00482f90736142c0228d34802f3ad400b831f1d0d00960168567006e00d40168025001e00ac0a380110062005c1a280490f0a046c0259013059a1cc4021404b801e00440188025002e0d142564043801e01240088031002e0d143c288430bb200642d680430496000c3f28083004e0fc2021c0310086003a024c00f002200c400b834508e5010e6b18ec51dae0fec6dd4037804a003c0158147002200c400b8345064500d6012800f006a00aa016c02500560c7c01684b5001e00d60088031002e0d140078147015d00b618f8405001e051c0088031002e0d1400c85ad0a1611cc00184ab064606543c288430fca1cbc12582690bc23c040138070805702c4012c035005600c4752802d004a3a9a016c571037500ae01a8019001e010c01b802d0056356c7518ebb057e1a3c463804b09b2082c75e8daf034206440d7809b1d4e00742b58eb50a823ada016c035003239ac1d58141006a00dc0078011006209546ad8daf004a0a7c7538389003a15d475b8eb5005a3afa021c035008601fc012c035001e00440188255011a356c62c8c5d004a36ba021c035006f00c47524035803215cc00d8067157e15b404f81a5007e040c0944031803200c41e283c3006e0cb4014803500863ad201ac029006a003c0248d5b1d4e00141c78ebf0ade15a475d8eb7070e0372024c019006e010e00d8067007f027c03e80570386221a01bc029006e06ec0218019034a003c00883252062015401f4043801e00c401b8d5b076a36bc032800509561cdc027804301ae3e340448eb50226186a021c20b006e06ec0488043008f159c75b4043886a003a01bc01b0ae600da020c1c5110d00de2b68035003200c41e1800f00220eac24f82cf23ae0b941b38161076209ac8cd40358ae200d40148579037500d6014801900620f0c2b88037008215e4735856b06ce127c167803501020c8402d4041806e0dfc2bc8d5b1cd6006400783ab02820a7c6d74037803215d401883c5078615c400e800f022a006c06a868f01920afc2b5820b05fa066c35a8037020e00d41bf8eb71d7a3afc0a883f4806b120c1b3837d0102149a018c369006200a42168035003639ac7c2800f000e3ad40898560806b00c40ec80188063157400a855d005210b400c800f0062006c73580d50d1e032415f804304160bf40cd86b507b23af443486348063075400c4025801e01941c284ad00060be414f83030e621f941db83b907aa00941ae84a305121d2a016c0030fe2003c02480238ad63a9a00cc0310ae6) (ReplayFast.packedGroup 4 0x1801900023f8c005800d000200640038cc3013e15cc2bc8577206201f409381291f2e056401981c3028204ec05e82a10036001468f8d1b1a3a348469186090029001600480051aea35fc69a800f1af5003600080192086002e00c8001013e082c11a8239045e033c0e1800d0026087c0b28577003a02e409f80110482002c3f78e031dbe3b2449a83be801b00342b68000801b0064000822f013e08e411a80cf003a00040e1820b0032005c08f8579027e0904005800c802f00040e1819100621ee41518579002d006e320827d0b7a1b2400d81070dea01e200ec5730001001e00c80010ada027c0d28abf059e001c902803f0ae6037a00dc3cb00ee0eb40354007803200040d28abf000e0d4a00cc01b0001005e0fd800d926a3b2467f800d1dad003e1eb800c8007000c061400d80062792005c003096d0006001802d005600040118e6b005200d2000c00d1d4a00040058ebc8003000c75b80291d4600047358583001e33e2000c0031d6e00a4751800d1d4a00046fe82ff003a3afa000c0291d4600347528001085a007c67c8017024a064c01081a51ab600e46d74017800600347528eb7000210b40148ea3090e20bc00b84b7003e014c00c808d067e1ee40fd82f106ce0dfc62e8c59028203842c6867504ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35111 : (runProg 6 (evenMask 217) (s35111,get4 s35111 0) p35111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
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
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s35111 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5019,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),(R Z6114 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z2831 115),Z7344,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u74 Z501 74),Z3863,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1419 32),Z5182,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,⟨Z3092,(R (R Z7531 u37 37) u101 101),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4335,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1581 32),Z5303,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6833,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7744 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1038,Z4745,Z1038,Z1038⟩,⟨Z1820,Z5570,Z1820,Z1820⟩,⟨Z2646,(R (R (R Z7013 u37 37) u70 70) u101 101),Z2646,Z2646⟩,Z3489⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R Z1333 u10 10),Z5069,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2110,Z6270,Z2110,Z2110⟩,⟨Z2891,Z7369,Z2891,Z2891⟩⟩,⟨⟨Z545,Z3884,Z545,Z545⟩,⟨(R u96 Z1458 96),Z5206,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),Z7566,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4449,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1630 32),Z5361,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2433 112),(R (R Z6860 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3326,(R (R Z7775 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u85 Z1125 85),Z4789,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1858,Z5743,Z1858,Z1858⟩,⟨Z2674,(R (R (R Z7087 u37 37) u71 71) u101 101),Z2674,Z2674⟩,Z3527⟩⟩,⟨⟨⟨Z261,Z3797,Z261,Z261⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨Z2168,Z6351,Z2168,Z2168⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7410 u77 77),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4045,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1515 u77 77),Z5248,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2302,(R (R Z6627 u37 37) u101 101),Z2302,Z2302⟩,⟨Z3181,(R (R Z7611 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z989,Z4605,Z989,Z989⟩,⟨(R u96 Z1652 96),Z5402,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),(R Z6930 u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3386,(R (R Z7807 u37 37) u101 101),Z3386,Z3386⟩⟩,⟨⟨(R u85 Z1178 85),Z4864,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1950,(R Z5879 u70 70),Z1950,Z1950⟩,⟨Z2754,(R Z7128 u71 71),Z2754,Z2754⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3831,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1397,Z5144,Z1397,Z1397⟩,⟨Z2201,Z6422,Z2201,Z2201⟩,⟨(R u115 Z3033 115),(R Z7469 u77 77),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z724,Z4237,Z724,Z724⟩,⟨(R u96 Z1556 96),Z5269,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z6730 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3232,(R (R Z7711 u37 37) u101 101),Z3232,Z3232⟩⟩,⟨⟨Z1016,Z4697,Z1016,Z1016⟩,⟨Z1749,Z5484,Z1749,Z1749⟩,⟨(R u49 Z2500 49),(R Z6983 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3437,Z7841,Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1232 96),Z4915,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,Z6026,Z2002,Z2002⟩,⟨Z2795,(R (R (R Z7151 u37 37) u71 71) u101 101),Z2795,Z2795⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5057,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6130 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2841,Z7348,Z2841,Z2841⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3869,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5186,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,Z6546,Z2236,Z2236⟩,⟨Z3103,(R (R Z7540 u37 37) u101 101),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4361,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1601 96),Z5308,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7752,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z4757,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1834,Z5681,Z1834,Z1834⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7018 u70 70),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3498⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3761,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1338,Z5076,Z1338,Z1338⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6282,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2959,(R (R Z7373 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3987,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1476,Z5217,Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R (R Z6610 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,Z7598,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4503,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z5376,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),Z6870,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,Z7794,Z3335,Z3335⟩⟩,⟨⟨Z1134,Z4816,Z1134,Z1134⟩,⟨Z1865,Z5766,Z1865,Z1865⟩,⟨(R u49 Z2692 49),(R Z7092 u71 71),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3538⟩⟩,⟨⟨⟨Z265,Z3803,Z265,Z265⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨(R u74 Z2172 74),(R (R Z6370 u37 37) u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2999,(R Z7446 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,⟨(R u32 Z1522 32),Z5254,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2316 u37 37),Z6670,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3190,(R (R Z7697 u37 37) u101 101),Z3190,Z3190⟩⟩,⟨⟨Z993,Z4625,Z993,Z993⟩,⟨(R u96 Z1656 96),Z5413,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R Z6946 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3394,(R (R Z7811 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R Z1199 u71 71),Z4881,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z5954 u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2774,(R Z7136 u71 71),Z2774,Z2774⟩,Z3589⟩⟩,⟨⟨⟨Z359,Z3848,Z359,Z359⟩,⟨Z1402,Z5152,Z1402,Z1402⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨(R u115 Z3043 115),Z7492,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z738,Z4249,Z738,Z738⟩,⟨(R u96 Z1560 96),Z5275,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),(R (R Z6771 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,Z7717,Z3236,Z3236⟩⟩,⟨⟨Z1021,Z4713,Z1021,Z1021⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5501,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6990 u70 70),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3446⟩,⟨⟨(R u96 Z1241 96),Z4927,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6048 u70 70),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2802,(R (R (R Z7299 u37 37) u77 77) u101 101),Z2802,Z2802⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1312,Z5061,Z1312,Z1312⟩,⟨(R u112 Z2074 112),(R (R (R Z6139 u37 37) u71 71) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2867,Z7353,Z2867,Z2867⟩⟩,⟨⟨Z519,Z3876,Z519,Z519⟩,⟨(R u96 Z1444 96),Z5196,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,(R (R Z6571 u37 37) u101 101),Z2240,Z2240⟩,⟨Z3108,(R (R Z7544 u37 37) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4397,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1605 96),Z5330,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3317,Z7766,Z3317,Z3317⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4768,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1843,Z5691,Z1843,Z1843⟩,⟨(R u115 Z2660 115),(R Z7059 u71 71),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3765,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1342,Z5083,Z1342,Z1342⟩,⟨Z2144,(R Z6298 u77 77),Z2144,Z2144⟩,⟨(R (R Z2968 u50 50) u57 57),Z7381,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4017,Z565,Z565⟩,⟨(R Z1487 u21 21),Z5225,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2275 112),(R (R Z6616 u37 37) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7603,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4533,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1644 96),Z5390,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R (R Z6891 u70 70) u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,(R (R Z7799 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨Z1154,Z4839,Z1154,Z1154⟩,⟨Z1869,Z5817,Z1869,Z1869⟩,⟨Z2737,(R Z7102 u71 71),Z2737,Z2737⟩,Z3553⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3813,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1380,Z5134,Z1380,Z1380⟩,⟨Z2179,Z6378,Z2179,Z2179⟩,⟨Z3018,(R Z7458 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4181,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5260,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6713 u70 70) u71 71),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3206,Z7702,Z3206,Z3206⟩⟩,⟨⟨Z1005,Z4639,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2478 112),(R Z6953 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3424,(R (R Z7815 u37 37) u101 101),Z3424,Z3424⟩⟩,⟨⟨(R u32 Z1209 32),Z4892,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7142 u71 71),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3615⟩⟩,⟨⟨⟨Z378,Z3854,Z378,Z378⟩,⟨Z1408,Z5167,Z1408,Z1408⟩,⟨Z2224,Z6498,Z2224,Z2224⟩,⟨Z3052,Z7500,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4283,Z749,Z749⟩,⟨(R u32 Z1573 32),Z5288,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R (R Z6798 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3251,Z7724,Z3251,Z3251⟩⟩,⟨⟨Z1028,Z4723,Z1028,Z1028⟩,⟨(R (R Z1788 u3 3) u51 51),Z5540,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z6999 u70 70),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3454⟩,⟨⟨(R u96 Z1247 96),Z4940,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),(R (R (R Z6070 u37 37) u70 70) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2810 u51 51),(R (R Z7312 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨Z157,Z3715,Z157,Z157⟩,⟨Z1325,Z5065,Z1325,Z1325⟩,⟨Z2084,(R Z6162 u71 71),Z2084,Z2084⟩,⟨Z2879,(R (R Z7362 u37 37) u101 101),Z2879,Z2879⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3880,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5201,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z6582,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3119,Z7554,Z3119,Z3119⟩⟩,⟨⟨(R Z906 u50 50),Z4411,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1624,Z5353,Z1624,Z1624⟩,⟨(R u112 Z2429 112),(R (R Z6856 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3321,(R (R Z7771 u37 37) u101 101),Z3321,Z3321⟩⟩,⟨⟨(R Z1116 u21 21),Z4775,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R u115 Z2664 115),(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3510⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3773,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1350 74),Z5097,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),(R (R (R Z6319 u37 37) u77 77) u101 101),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2985,(R (R (R Z7403 u37 37) u77 77) u101 101),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z593 74),Z4035,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1503 85),Z5234,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2285 112),(R (R Z6620 u37 37) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R (R Z7607 u37 37) u101 101),Z3175,Z3175⟩⟩,⟨⟨(R u115 Z969 115),Z4575,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1648 96),Z5396,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),(R Z6921 u70 70),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3375,(R (R Z7803 u37 37) u101 101),Z3375,Z3375⟩⟩,⟨⟨(R Z1170 u21 21),Z4859,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1942,Z5842,Z1942,Z1942⟩,⟨Z2744,(R Z7119 u71 71),Z2744,Z2744⟩,Z3561⟩⟩,⟨⟨⟨Z310,Z3826,Z310,Z310⟩,⟨Z1388,Z5140,Z1388,Z1388⟩,⟨Z2183,(R (R Z6417 u37 37) u101 101),Z2183,Z2183⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7464 u37 37) u77 77) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4221,Z679,Z679⟩,⟨(R u96 Z1546 96),Z5264,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6721 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3211,(R (R Z7707 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z1011,Z4679,Z1011,Z1011⟩,⟨(R Z1733 u50 50),Z5452,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2483 112),(R Z6961 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3432,Z7819,Z3432,Z3432⟩⟩,⟨⟨(R u32 Z1218 32),Z4904,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,Z6006,Z1997,Z1997⟩,⟨Z2787,(R (R (R Z7147 u37 37) u71 71) u101 101),Z2787,Z2787⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3858,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1412,Z5173,Z1412,Z1412⟩,⟨Z2228,(R (R Z6504 u37 37) u101 101),Z2228,Z2228⟩,⟨Z3077,Z7527,Z3077,Z3077⟩⟩,⟨⟨(R Z773 u77 77),Z4307,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1577 32),Z5293,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R (R Z6810 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3259,(R (R Z7733 u37 37) u101 101),Z3259,Z3259⟩⟩,⟨⟨Z1034,Z4734,Z1034,Z1034⟩,⟨(R u115 Z1799 115),Z5549,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R (R Z7009 u37 37) u70 70) u101 101),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3460⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z4948,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6078 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2821,Z7318,Z2821,Z2821⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3686,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5030,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R Z6118 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,(R (R Z7345 u37 37) u101 101),Z2833,Z2833⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3864,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5183,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2233,(R (R Z6537 u37 37) u101 101),Z2233,Z2233⟩,⟨Z3099,Z7535,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4349,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1582 32),Z5304,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z6834,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7745 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1039,Z4746,Z1039,Z1039⟩,⟨Z1821,Z5582,Z1821,Z1821⟩,⟨Z2647,(R (R (R Z7014 u37 37) u70 70) u101 101),Z2647,Z2647⟩,Z3493⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3758,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1335,Z5070,Z1335,Z1335⟩,⟨(R (R Z2130 u97 97) u121 121),Z6272,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2892,(R (R Z7370 u37 37) u101 101),Z2892,Z2892⟩⟩,⟨⟨Z548,Z3885,Z548,Z548⟩,⟨Z1466,Z5211,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3131 u57 57),(R (R Z7580 u37 37) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4475,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z5362,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),(R (R Z6861 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3327,Z7778,Z3327,Z3327⟩⟩,⟨⟨(R u85 Z1126 85),Z4791,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1859,Z5744,Z1859,Z1859⟩,⟨(R Z2680 u114 114),(R Z7088 u71 71),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3528⟩⟩,⟨⟨⟨Z262,Z3799,Z262,Z262⟩,⟨Z1362,Z5110,Z1362,Z1362⟩,⟨(R u74 Z2169 74),Z6362,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z7415 u37 37) u77 77) u101 101),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z606 74),Z4059,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1519,Z5250,Z1519,Z1519⟩,⟨Z2305,(R (R Z6628 u37 37) u101 101),Z2305,Z2305⟩,⟨Z3182,Z7616,Z3182,Z3182⟩⟩,⟨⟨Z990,Z4607,Z990,Z990⟩,⟨(R u96 Z1653 96),Z5404,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R Z6931 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3388,(R (R Z7808 u37 37) u101 101),Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1185 85),Z4866,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1962,(R Z5883 u71 71),Z1962,Z1962⟩,⟨(R Z2756 u50 50),(R (R (R Z7129 u37 37) u71 71) u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3575⟩⟩,⟨⟨⟨Z353,Z3832,Z353,Z353⟩,⟨Z1398,Z5145,Z1398,Z1398⟩,⟨Z2203,Z6426,Z2203,Z2203⟩,⟨(R u115 Z3034 115),(R Z7470 u77 77),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z735,Z4239,Z735,Z735⟩,⟨(R u96 Z1557 96),Z5271,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R Z6738 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,Z7712,Z3233,Z3233⟩⟩,⟨⟨Z1017,Z4701,Z1017,Z1017⟩,⟨(R (R Z1760 u66 66) u97 97),Z5486,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u49 Z2501 49),(R (R (R Z6984 u37 37) u70 70) u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3439,Z7849,Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1235 96),Z4916,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u101 101),(R (R Z6030 u70 70) u71 71),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2796,(R Z7153 u71 71),Z2796,Z2796⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6134 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2864,Z7350,Z2864,Z2864⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3873,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1431 32),Z5188,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z6566,Z2237,Z2237⟩,⟨Z3104,(R (R Z7541 u37 37) u101 101),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4363,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1602 96),Z5316,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),Z6841,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7753,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4763,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1837,Z5685,Z1837,Z1837⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7020 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3500⟩⟩,⟨⟨⟨Z185,Z3762,Z185,Z185⟩,⟨(R u74 Z1339 74),Z5077,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6290,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2962,(R (R Z7374 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨(R Z561 u73 73),Z3993,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1478,Z5220,Z1478,Z1478⟩,⟨(R u112 Z2269 112),(R (R Z6612 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7600,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z936,Z4505,Z936,Z936⟩,⟨(R u32 Z1639 32),Z5377,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2453,Z6882,Z2453,Z2453⟩,⟨Z3337,Z7796,Z3337,Z3337⟩⟩,⟨⟨Z1139,Z4818,Z1139,Z1139⟩,⟨Z1866,Z5772,Z1866,Z1866⟩,⟨(R (R Z2705 u21 21) u37 37),(R Z7093 u71 71),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,Z3539⟩⟩,⟨⟨⟨Z267,Z3806,Z267,Z267⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2176,(R (R Z6371 u37 37) u101 101),Z2176,Z2176⟩,⟨Z3005,(R Z7450 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,⟨(R u32 Z1523 32),Z5255,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2319 u37 37),Z6686,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3192,Z7698,Z3192,Z3192⟩⟩,⟨⟨Z996,Z4629,Z996,Z996⟩,⟨(R u96 Z1657 96),Z5414,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z6949 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3395,(R (R Z7812 u37 37) u101 101),Z3395,Z3395⟩⟩,⟨⟨Z1201,Z4882,Z1201,Z1201⟩,⟨(R (R Z1973 u70 70) u101 101),Z5974,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2775,(R (R (R Z7137 u37 37) u71 71) u101 101),Z2775,Z2775⟩,Z3591⟩⟩,⟨⟨⟨Z365,Z3849,Z365,Z365⟩,⟨Z1403,Z5155,Z1403,Z1403⟩,⟨Z2214,Z6438,Z2214,Z2214⟩,⟨Z3044,(R (R Z7493 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨Z739,Z4259,Z739,Z739⟩,⟨(R u96 Z1561 96),Z5280,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),(R Z6783 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,Z7718,Z3248,Z3248⟩⟩,⟨⟨Z1023,Z4715,Z1023,Z1023⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R (R Z6993 u37 37) u70 70) u101 101),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3447⟩,⟨⟨(R u96 Z1242 96),Z4929,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6050 u70 70),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2803,(R Z7301 u77 77),Z2803,Z2803⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨Z152,Z3710,Z152,Z152⟩,⟨Z1314,Z5062,Z1314,Z1314⟩,⟨(R u112 Z2076 112),(R (R (R Z6140 u37 37) u71 71) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2869,(R (R Z7354 u37 37) u101 101),Z2869,Z2869⟩⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,⟨(R u96 Z1445 96),Z5197,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,(R (R Z6572 u37 37) u101 101),Z2241,Z2241⟩,⟨Z3109,(R (R Z7545 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4401,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1606 96),Z5333,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6850,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,Z7767,Z3318,Z3318⟩⟩,⟨⟨Z1095,Z4769,Z1095,Z1095⟩,⟨Z1845,Z5693,Z1845,Z1845⟩,⟨(R u115 Z2661 115),(R (R (R Z7060 u37 37) u71 71) u101 101),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3767,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1343 74),Z5086,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2159 u10 10),(R Z6314 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7396,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4025,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1488 u21 21),Z5227,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2279 112),(R (R Z6617 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7604,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4535,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1645 96),Z5391,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),(R (R Z6892 u70 70) u71 71),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3357,(R (R Z7800 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z1165,Z4843,Z1165,Z1165⟩,⟨Z1870,Z5819,Z1870,Z1870⟩,⟨Z2738,(R Z7103 u71 71),Z2738,Z2738⟩,Z3555⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3820,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨(R u74 Z2180 74),Z6398,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7461 u37 37) u77 77) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4197,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5261,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u77 77),(R (R Z6716 u70 70) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3207,Z7703,Z3207,Z3207⟩⟩,⟨⟨Z1008,Z4645,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2479 112),(R Z6955 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3427,(R (R Z7816 u37 37) u101 101),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z1210 32),Z4893,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1984,Z5994,Z1984,Z1984⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7143 u71 71),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3616⟩⟩,⟨⟨⟨Z379,Z3855,Z379,Z379⟩,⟨Z1409,Z5168,Z1409,Z1409⟩,⟨Z2225,(R (R Z6501 u37 37) u101 101),Z2225,Z2225⟩,⟨Z3054,(R (R Z7514 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z769,Z4293,Z769,Z769⟩,⟨(R u32 Z1574 32),Z5290,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6799,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3252,Z7725,Z3252,Z3252⟩⟩,⟨⟨Z1029,Z4727,Z1029,Z1029⟩,⟨(R (R Z1789 u3 3) u51 51),Z5541,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7000 u70 70),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3455⟩,⟨⟨Z1254,Z4941,Z1254,Z1254⟩,⟨(R u48 Z2038 48),(R (R (R Z6072 u37 37) u70 70) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2813 u51 51),Z7315,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨Z158,Z3716,Z158,Z158⟩,⟨(R Z1328 u10 10),Z5066,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6239,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2887,Z7363,Z2887,Z2887⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3881,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5202,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z6594,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3120,Z7559,Z3120,Z3120⟩⟩,⟨⟨(R Z907 u50 50),Z4417,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1627 32),Z5356,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2430 112),(R (R Z6857 u37 37) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3322,(R (R Z7772 u37 37) u101 101),Z3322,Z3322⟩⟩,⟨⟨(R Z1117 u21 21),Z4778,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1854,Z5727,Z1854,Z1854⟩,⟨Z2671,(R Z7082 u71 71),Z2671,Z2671⟩,Z3512⟩⟩,⟨⟨⟨Z258,Z3774,Z258,Z258⟩,⟨(R u74 Z1352 74),Z5100,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2164,(R (R (R Z6320 u37 37) u77 77) u101 101),Z2164,Z2164⟩,⟨Z2988,(R Z7406 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z594 74),Z4039,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1505,Z5236,Z1505,Z1505⟩,⟨(R u112 Z2286 112),(R (R Z6624 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,(R (R Z7608 u37 37) u101 101),Z3176,Z3176⟩⟩,⟨⟨(R u115 Z971 115),Z4579,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1649 96),Z5397,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R Z6922 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3378,(R (R Z7804 u37 37) u101 101),Z3378,Z3378⟩⟩,⟨⟨(R Z1172 u21 21),Z4860,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1943,Z5848,Z1943,Z1943⟩,⟨Z2748,(R (R (R Z7120 u37 37) u71 71) u101 101),Z2748,Z2748⟩,Z3564⟩⟩,⟨⟨⟨Z320,Z3827,Z320,Z320⟩,⟨Z1389,Z5141,Z1389,Z1389⟩,⟨Z2189,(R (R Z6418 u37 37) u101 101),Z2189,Z2189⟩,⟨(R u115 Z3030 115),(R (R (R Z7465 u37 37) u77 77) u101 101),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z680,Z4229,Z680,Z680⟩,⟨(R u96 Z1547 96),Z5265,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6723 u37 37) u70 70) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R (R Z7708 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z1012,Z4689,Z1012,Z1012⟩,⟨(R Z1735 u50 50),Z5459,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2484 112),(R (R (R Z6963 u37 37) u70 70) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,Z7821,Z3433,Z3433⟩⟩,⟨⟨(R u32 Z1219 32),Z4905,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1998 u37 37),Z6014,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2789,(R (R (R Z7148 u37 37) u71 71) u101 101),Z2789,Z2789⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3859,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1413,Z5174,Z1413,Z1413⟩,⟨Z2229,Z6506,Z2229,Z2229⟩,⟨Z3078,Z7528,Z3078,Z3078⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4311,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1578 32),Z5294,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z6829,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3260,(R (R Z7741 u37 37) u101 101),Z3260,Z3260⟩⟩,⟨⟨Z1035,Z4735,Z1035,Z1035⟩,⟨(R u115 Z1808 115),Z5561,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 Z2626 115),(R (R (R Z7010 u37 37) u70 70) u101 101),(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3465⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z4950,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2047 48),(R Z6090 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2822,Z7319,Z2822,Z2822⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3697,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5045,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),(R Z6119 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2837 u117 117),Z7346,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3866,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5184,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,(R (R Z6538 u37 37) u101 101),Z2234,Z2234⟩,⟨Z3100,Z7538,Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4353,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1599 96),Z5305,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z6835,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7746 u37 37) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1040,Z4751,Z1040,Z1040⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨Z2648,(R (R (R Z7015 u37 37) u70 70) u101 101),Z2648,Z2648⟩,Z3495⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3759,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u74 Z1336 74),Z5071,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6274,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2946,(R (R Z7371 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,⟨Z1472,Z5213,Z1472,Z1472⟩,⟨(R u48 Z2259 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3134,(R (R Z7589 u37 37) u101 101),Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4487,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z5368,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),(R (R Z6862 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3328,Z7780,Z3328,Z3328⟩⟩,⟨⟨(R u85 Z1128 85),Z4794,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1860,Z5745,Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R Z7090 u71 71),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3533⟩⟩,⟨⟨⟨Z263,Z3800,Z263,Z263⟩,⟨Z1371,Z5113,Z1371,Z1371⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R Z7436 u37 37) u77 77) u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z616,Z4101,Z616,Z616⟩,⟨(R u32 Z1520 32),Z5252,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,Z6646,Z2308,Z2308⟩,⟨Z3184,(R (R Z7689 u37 37) u101 101),Z3184,Z3184⟩⟩,⟨⟨Z991,Z4613,Z991,Z991⟩,⟨(R u96 Z1654 96),Z5406,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R (R Z6936 u70 70) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3392,(R (R Z7809 u37 37) u101 101),Z3392,Z3392⟩⟩,⟨⟨(R u85 Z1187 85),Z4876,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1967,Z5943,Z1967,Z1967⟩,⟨(R Z2757 u50 50),(R Z7130 u71 71),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3577⟩⟩,⟨⟨⟨Z354,Z3842,Z354,Z354⟩,⟨Z1400,Z5146,Z1400,Z1400⟩,⟨Z2204,Z6430,Z2204,Z2204⟩,⟨Z3035,(R Z7473 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z736,Z4241,Z736,Z736⟩,⟨(R u96 Z1558 96),Z5272,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6740 u37 37) u71 71) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,Z7713,Z3234,Z3234⟩⟩,⟨⟨Z1018,Z4705,Z1018,Z1018⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5488,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6985 u70 70),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3443,Z7852,Z3443,Z3443⟩⟩,⟨⟨(R u96 Z1236 96),Z4921,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z6042 u70 70) u77 77),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2797,(R Z7154 u71 71),Z2797,Z2797⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,Z5059,Z1309,Z1309⟩,⟨(R u112 Z2071 112),(R (R (R Z6137 u37 37) u71 71) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,Z7351,Z2865,Z2865⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R u32 Z1432 32),Z5192,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,(R (R Z6569 u37 37) u101 101),Z2238,Z2238⟩,⟨Z3105,(R (R Z7542 u37 37) u101 101),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4375,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1603 96),Z5325,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6846,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7755,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4764,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1838,Z5687,Z1838,Z1838⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7021 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3501⟩⟩,⟨⟨⟨Z186,Z3763,Z186,Z186⟩,⟨Z1340,Z5080,Z1340,Z1340⟩,⟨Z2136,(R Z6294 u77 77),Z2136,Z2136⟩,⟨Z2965,(R (R Z7375 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4007,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1482,Z5223,Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7601,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z941,Z4507,Z941,Z941⟩,⟨(R u32 Z1642 32),Z5378,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R (R Z6887 u70 70) u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,(R (R Z7797 u37 37) u101 101),Z3339,Z3339⟩⟩,⟨⟨(R Z1147 u70 70),Z4822,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1867,Z5777,Z1867,Z1867⟩,⟨Z2734,(R Z7094 u71 71),Z2734,Z2734⟩,Z3540⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3810,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1376,Z5132,Z1376,Z1376⟩,⟨(R u74 Z2177 74),(R (R Z6372 u37 37) u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3006,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z634,Z4169,Z634,Z634⟩,⟨(R u32 Z1530 32),Z5258,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,Z6698,Z2327,Z2327⟩,⟨Z3202,Z7699,Z3202,Z3202⟩⟩,⟨⟨Z998,Z4633,Z998,Z998⟩,⟨(R u96 Z1658 96),Z5417,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z6951 u37 37) u70 70) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3397,(R (R Z7813 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1203 32),Z4885,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5978,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2776,(R Z7138 u71 71),Z2776,Z2776⟩,Z3613⟩⟩,⟨⟨⟨Z372,Z3850,Z372,Z372⟩,⟨Z1405,Z5160,Z1405,Z1405⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R u115 Z3045 115),Z7497,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z740,Z4275,Z740,Z740⟩,⟨Z1570,Z5286,Z1570,Z1570⟩,⟨(R u112 Z2375 112),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3249,Z7719,Z3249,Z3249⟩⟩,⟨⟨Z1025,Z4717,Z1025,Z1025⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z6994 u70 70),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3449⟩,⟨⟨(R u96 Z1244 96),Z4931,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z6058 u70 70),Z2030,Z2030⟩,⟨Z2807,(R Z7302 u77 77),Z2807,Z2807⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨Z154,Z3712,Z154,Z154⟩,⟨Z1316,Z5063,Z1316,Z1316⟩,⟨Z2079,(R Z6142 u71 71),Z2079,Z2079⟩,⟨Z2870,Z7357,Z2870,Z2870⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5198,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,⟨Z3113,Z7548,Z3113,Z3113⟩⟩,⟨⟨Z883,Z4405,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5338,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z6854,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3319,(R (R Z7769 u37 37) u101 101),Z3319,Z3319⟩⟩,⟨⟨Z1112,Z4773,Z1112,Z1112⟩,⟨Z1846,Z5703,Z1846,Z1846⟩,⟨(R u115 Z2662 115),(R (R Z7069 u71 71) u77 77),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3769,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1347 74),Z5087,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2160 u10 10),(R (R (R Z6317 u37 37) u77 77) u101 101),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7398 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,⟨(R u85 Z1497 85),Z5230,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2280 112),(R (R Z6618 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R Z7605 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4557,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1646 96),Z5393,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3359,(R (R Z7801 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z1167,Z4847,Z1167,Z1167⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨Z2742,(R Z7104 u71 71),Z2742,Z2742⟩,Z3559⟩⟩,⟨⟨⟨Z308,Z3821,Z308,Z308⟩,⟨Z1382,Z5138,Z1382,Z1382⟩,⟨(R u74 Z2181 74),Z6410,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7462 u37 37) u77 77) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4205,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5262,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6717 u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3208,(R (R Z7705 u37 37) u101 101),Z3208,Z3208⟩⟩,⟨⟨Z1009,Z4673,Z1009,Z1009⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R Z6957 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3428,(R (R Z7817 u37 37) u101 101),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z1215 32),Z4899,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1995,(R (R Z5998 u37 37) u101 101),Z1995,Z1995⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7145 u37 37) u71 71) u101 101),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3617⟩⟩,⟨⟨⟨Z398,Z3856,Z398,Z398⟩,⟨Z1410,Z5170,Z1410,Z1410⟩,⟨Z2226,(R (R Z6502 u37 37) u101 101),Z2226,Z2226⟩,⟨Z3067,(R (R Z7523 u37 37) u101 101),Z3067,Z3067⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4299,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1575 32),Z5291,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6804,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3253,Z7731,Z3253,Z3253⟩⟩,⟨⟨Z1030,Z4729,Z1030,Z1030⟩,⟨(R (R Z1791 u3 3) u51 51),Z5543,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R (R Z7001 u37 37) u70 70) u101 101),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3456⟩,⟨⟨Z1255,Z4946,Z1255,Z1255⟩,⟨(R u48 Z2039 48),(R Z6074 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u115 Z2818 115),Z7316,(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨(R Z1330 u10 10),Z5067,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6262 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2888,Z7367,Z2888,Z2888⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3882,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5203,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z6598,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z7562,Z3121,Z3121⟩⟩,⟨⟨(R Z908 u50 50),Z4419,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1628 32),Z5357,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R Z6858 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3323,(R (R Z7773 u37 37) u101 101),Z3323,Z3323⟩⟩,⟨⟨(R Z1119 u21 21),Z4779,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1856,Z5733,Z1856,Z1856⟩,⟨Z2672,(R Z7085 u71 71),Z2672,Z2672⟩,Z3514⟩⟩,⟨⟨⟨Z259,Z3793,Z259,Z259⟩,⟨(R u74 Z1353 74),Z5104,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2166 74),Z6349,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2991,(R Z7408 u77 77),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z595 74),Z4041,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u85 Z1507 85),Z5242,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2287 112),(R (R Z6625 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3179,(R (R Z7609 u37 37) u101 101),Z3179,Z3179⟩⟩,⟨⟨(R u115 Z980 115),Z4583,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1650 96),Z5399,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6924 u37 37) u70 70) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3384,(R (R Z7805 u37 37) u101 101),Z3384,Z3384⟩⟩,⟨⟨Z1173,Z4862,Z1173,Z1173⟩,⟨(R Z1945 u37 37),Z5862,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2749,(R Z7123 u71 71),Z2749,Z2749⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3829,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1390,Z5142,Z1390,Z1390⟩,⟨Z2191,(R (R Z6419 u37 37) u101 101),Z2191,Z2191⟩,⟨Z3031,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3031,Z3031⟩⟩,⟨⟨(R Z697 u10 10),Z4233,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),(R Z6724 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3226,(R (R Z7709 u37 37) u101 101),Z3226,Z3226⟩⟩,⟨⟨Z1014,Z4691,Z1014,Z1014⟩,⟨(R Z1736 u50 50),Z5481,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2485 112),(R Z6969 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,Z7823,Z3434,Z3434⟩⟩,⟨⟨(R u32 Z1221 32),Z4909,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1999 u37 37),Z6018,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2790,(R (R (R Z7149 u37 37) u71 71) u101 101),Z2790,Z2790⟩,Z3632⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3860,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1414 32),Z5178,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨Z3080,Z7529,Z3080,Z3080⟩⟩,⟨⟨Z777,Z4323,Z777,Z777⟩,⟨(R u32 Z1579 32),Z5298,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z6830,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3261,(R (R Z7742 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨Z1036,Z4739,Z1036,Z1036⟩,⟨(R (R Z1813 u67 67) u97 97),Z5564,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2628,(R (R (R Z7011 u37 37) u70 70) u101 101),Z2628,Z2628⟩,Z3467⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z4994,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6094 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2823,(R (R Z7324 u37 37) u101 101),Z2823,Z2823⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3699,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5052,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6126 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z7347,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3868,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5185,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R (R Z6539 u37 37) u101 101),Z2235,Z2235⟩,⟨Z3101,(R (R Z7539 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4355,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1600 96),Z5306,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z6838,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7747 u37 37) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1041,Z4752,Z1041,Z1041⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7017 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3496⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3760,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6278,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2958,(R (R Z7372 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3981,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1473,Z5214,Z1473,Z1473⟩,⟨(R u48 Z2260 48),(R (R Z6608 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R Z7597 u37 37) u101 101),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4493,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5374,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z6863,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,Z7789,Z3333,Z3333⟩⟩,⟨⟨(R u85 Z1130 85),Z4795,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1863,Z5746,Z1863,Z1863⟩,⟨(R u49 Z2686 49),(R Z7091 u71 71),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3536⟩⟩,⟨⟨⟨Z264,Z3801,Z264,Z264⟩,⟨Z1373,Z5116,Z1373,Z1373⟩,⟨(R u74 Z2171 74),(R (R Z6369 u37 37) u101 101),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2998 u114 114),(R (R (R Z7445 u37 37) u77 77) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z621,Z4113,Z621,Z621⟩,⟨(R u32 Z1521 32),Z5253,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z6650,Z2314,Z2314⟩,⟨Z3189,Z7690,Z3189,Z3189⟩⟩,⟨⟨Z992,Z4615,Z992,Z992⟩,⟨(R u96 Z1655 96),Z5407,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3393,(R (R Z7810 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨(R u85 Z1189 85),Z4879,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1971 u101 101),Z5951,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2759 u50 50),(R Z7132 u71 71),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3579⟩⟩,⟨⟨⟨Z356,Z3847,Z356,Z356⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨Z2205,Z6433,Z2205,Z2205⟩,⟨(R u115 Z3042 115),Z7491,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z737,Z4247,Z737,Z737⟩,⟨(R u96 Z1559 96),Z5273,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R Z6742 u71 71),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,Z7714,Z3235,Z3235⟩⟩,⟨⟨Z1019,Z4711,Z1019,Z1019⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5497,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6988 u70 70),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3445⟩,⟨⟨(R u96 Z1238 96),Z4926,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6046 u70 70),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2801,(R Z7157 u71 71),Z2801,Z2801⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1311,Z5060,Z1311,Z1311⟩,⟨(R u112 Z2073 112),(R (R (R Z6138 u37 37) u71 71) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,Z7352,Z2866,Z2866⟩⟩,⟨⟨Z518,Z3875,Z518,Z518⟩,⟨(R u96 Z1440 96),Z5194,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,(R (R Z6570 u37 37) u101 101),Z2239,Z2239⟩,⟨Z3107,(R (R Z7543 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4389,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1604 96),Z5328,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),Z6847,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7756,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4766,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1840,Z5689,Z1840,Z1840⟩,⟨(R u115 Z2659 115),(R Z7054 u71 71),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3503⟩⟩,⟨⟨⟨Z187,Z3764,Z187,Z187⟩,⟨(R u74 Z1341 74),Z5081,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2138,(R Z6295 u77 77),Z2138,Z2138⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7376 u37 37) u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4011,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1485,Z5224,Z1485,Z1485⟩,⟨(R u112 Z2274 112),(R (R Z6614 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),Z7602,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z958 u51 51),Z4511,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1643 96),Z5380,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R (R Z6888 u70 70) u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,(R (R Z7798 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z1148,Z4825,Z1148,Z1148⟩,⟨Z1868,Z5784,Z1868,Z1868⟩,⟨Z2736,(R (R (R Z7099 u37 37) u71 71) u101 101),Z2736,Z2736⟩,Z3542⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3811,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1378,Z5133,Z1378,Z1378⟩,⟨(R u74 Z2178 74),Z6374,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3009,(R Z7454 u77 77),Z3009,Z3009⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4171,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5259,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6710,Z2333,Z2333⟩,⟨Z3205,Z7701,Z3205,Z3205⟩⟩,⟨⟨Z999,Z4635,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5425,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2477 112),(R Z6952 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3399,(R (R Z7814 u37 37) u101 101),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1206 32),Z4887,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5986,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2780,(R Z7139 u71 71),Z2780,Z2780⟩,Z3614⟩⟩,⟨⟨⟨Z377,Z3852,Z377,Z377⟩,⟨Z1407,Z5165,Z1407,Z1407⟩,⟨Z2219,Z6446,Z2219,Z2219⟩,⟨(R Z3048 u121 121),Z7499,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z747,Z4281,Z747,Z747⟩,⟨Z1572,Z5287,Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z6796,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,Z7723,Z3250,Z3250⟩⟩,⟨⟨Z1027,Z4721,Z1027,Z1027⟩,⟨(R Z1786 u51 51),Z5537,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z6995 u70 70),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3452⟩,⟨⟨(R u96 Z1245 96),Z4932,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),(R Z6066 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2809 u51 51),Z7307,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨Z156,Z3713,Z156,Z156⟩,⟨Z1322,Z5064,Z1322,Z1322⟩,⟨Z2083,(R Z6146 u71 71),Z2083,Z2083⟩,⟨Z2878,Z7360,Z2878,Z2878⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3879,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5200,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z6578,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,Z7550,Z3115,Z3115⟩⟩,⟨⟨Z897,Z4407,Z897,Z897⟩,⟨(R u96 Z1608 96),Z5339,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),Z6855,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3320,(R (R Z7770 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z1114,Z4774,Z1114,Z1114⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨(R u115 Z2663 115),(R (R Z7072 u71 71) u77 77),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3509⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3771,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z5091,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2161 u10 10),(R (R (R Z6318 u37 37) u77 77) u101 101),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2984,(R Z7402 u77 77),Z2984,Z2984⟩⟩,⟨⟨(R Z591 u10 10),Z4031,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1501 85),Z5231,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2281 112),(R (R Z6619 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R (R Z7606 u37 37) u101 101),Z3163,Z3163⟩⟩,⟨⟨Z967,Z4569,Z967,Z967⟩,⟨(R u96 Z1647 96),Z5395,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R (R Z6917 u70 70) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3372,(R (R Z7802 u37 37) u101 101),Z3372,Z3372⟩⟩,⟨⟨(R Z1169 u21 21),Z4854,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨Z2743,(R Z7106 u71 71),Z2743,Z2743⟩,Z3560⟩⟩,⟨⟨⟨Z309,Z3823,Z309,Z309⟩,⟨Z1385,Z5139,Z1385,Z1385⟩,⟨(R u74 Z2182 74),Z6414,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7463 u37 37) u77 77) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4211,Z671,Z671⟩,⟨(R u32 Z1535 32),Z5263,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6720 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3210,(R (R Z7706 u37 37) u101 101),Z3210,Z3210⟩⟩,⟨⟨Z1010,Z4677,Z1010,Z1010⟩,⟨Z1727,Z5441,Z1727,Z1727⟩,⟨(R u112 Z2481 112),(R Z6958 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3430,Z7818,Z3430,Z3430⟩⟩,⟨⟨(R u32 Z1216 32),Z4903,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z6002,Z1996,Z1996⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z7146 u37 37) u71 71) u101 101),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3857,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1411,Z5172,Z1411,Z1411⟩,⟨Z2227,(R (R Z6503 u37 37) u101 101),Z2227,Z2227⟩,⟨Z3075,Z7525,Z3075,Z3075⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4303,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1576 32),Z5292,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6808,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3258,Z7732,Z3258,Z3258⟩⟩,⟨⟨Z1031,Z4733,Z1031,Z1031⟩,⟨Z1796,Z5547,Z1796,Z1796⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7007 u70 70),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3458⟩,⟨⟨(R Z1275 u9 9),Z4947,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2041 48),(R Z6076 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u115 Z2819 115),Z7317,(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨Z160,Z3735,Z160,Z160⟩,⟨(R Z1331 u10 10),Z5068,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6264 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2890,Z7368,Z2890,Z2890⟩⟩,⟨⟨Z544,Z3883,Z544,Z544⟩,⟨(R u96 Z1457 96),Z5204,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3125,Z7564,Z3125,Z3125⟩⟩,⟨⟨Z920,Z4423,Z920,Z920⟩,⟨(R u32 Z1629 32),Z5359,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z6859 u37 37) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3325,(R (R Z7774 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R u85 Z1122 85),Z4788,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨Z2673,(R Z7086 u71 71),Z2673,Z2673⟩,Z3515⟩⟩,⟨⟨⟨Z260,Z3794,Z260,Z260⟩,⟨Z1355,Z5107,Z1355,Z1355⟩,⟨Z2167,Z6350,Z2167,Z2167⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7409 u77 77),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z600,Z4043,Z600,Z600⟩,⟨(R u85 Z1510 85),Z5247,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2295,(R (R Z6626 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3180,(R (R Z7610 u37 37) u101 101),Z3180,Z3180⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4601,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1651 96),Z5401,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2468 48),(R Z6925 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3385,(R (R Z7806 u37 37) u101 101),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1175 85),Z4863,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1948 u37 37),Z5871,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2750,(R Z7125 u71 71),Z2750,Z2750⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3830,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨Z2200,(R (R Z6420 u37 37) u101 101),Z2200,Z2200⟩,⟨Z3032,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3032,Z3032⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4235,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1549 96),Z5267,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6729 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,(R (R Z7710 u37 37) u101 101),Z3228,Z3228⟩⟩,⟨⟨Z1015,Z4693,Z1015,Z1015⟩,⟨(R Z1737 u50 50),Z5482,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2487 112),(R Z6982 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3436,Z7828,Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1229 96),Z4910,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2001 u37 37),Z6022,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2791,(R (R (R Z7150 u37 37) u71 71) u101 101),Z2791,Z2791⟩,Z3633⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3861,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1418 32),Z5181,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,Z6526,Z2231,Z2231⟩,⟨Z3081,Z7530,Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4333,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1580 32),Z5301,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R (R Z6831 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3262,(R (R Z7743 u37 37) u101 101),Z3262,Z3262⟩⟩,⟨⟨Z1037,Z4740,Z1037,Z1037⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨Z2645,(R (R (R Z7012 u37 37) u70 70) u101 101),Z2645,Z2645⟩,Z3488⟩,⟨⟨Z1281,Z5007,Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R (R Z6110 u71 71) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z2830 115),Z7325,(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35111 ok35111)
