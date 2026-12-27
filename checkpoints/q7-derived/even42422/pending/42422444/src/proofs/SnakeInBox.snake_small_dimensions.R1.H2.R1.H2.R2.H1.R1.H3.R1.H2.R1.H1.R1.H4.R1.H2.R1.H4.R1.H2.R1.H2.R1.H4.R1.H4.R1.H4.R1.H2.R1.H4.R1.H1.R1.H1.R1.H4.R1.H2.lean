import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s24845 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043735266125826129950) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 1157522971909570598) (lf 11611185293) (lf 11611185293)) (node (lf 14027432081) (lf 134148606820372) (lf 14027432081) (lf 14027432081)) (lf 1056881)) (node (node (lf 112710479126669) (lf 8043681238323460374586) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772698647) (lf 675614715862499336) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 945853783786012698) (lf 8120901717) (lf 8120901717)) (lf 3424565)) (node (node (lf 1252047979033116695) (lf 738678858701897736) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091053) (lf 738667312084975628) (lf 16980091053) (lf 16980091053)) (node (lf 761937) (lf 1098968477220110372) (lf 761937) (lf 761937)) (lf 3309947)) (node (node (lf 999903581619609750) (lf 141298250317844) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 40136939708425) (lf 882783597256802318) (lf 40136939708425) (lf 40136939708425)) (node (lf 138555110105300) (lf 108859033731142) (lf 138555110105300) (lf 138555110105300)) (lf 6641539521041959993372))) (node (node (node (lf 11208351879) (lf 9372080988917983051816) (lf 11208351879) (lf 11208351879)) (node (lf 3288719377) (lf 141299190431794) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 738672810448420886) (lf 48933972369429) (lf 48933972369429)) (lf 3211529)) (node (node (lf 5301985295) (lf 9372081006510169096264) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 7231871349203642138632) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 1098987168514752538) (lf 52232909905995) (lf 52232909905995)) (lf 3342663)) (node (node (lf 7896026205551489900678) (lf 88520081440780) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226783) (lf 882782500026875916) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 9002902911963730853926) (lf 2105561) (lf 2105561)) (lf 8043465042451602014224)) (node (node (lf 99517145063557) (lf 141297310711830) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302231115) (lf 97859890528276) (lf 5302231115) (lf 5302231115)) (node (lf 139654621749462) (lf 115456909082706) (lf 139654621749462) (lf 139654621749462)) (lf 7379508363183486566428))) (node (node (node (lf 110510650499207) (lf 9371864819434403758126) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 141300532609094) (lf 16174686377) (lf 16174686377)) (node (lf 990910679573217476) (lf 82470754664470) (lf 990910679573217476) (lf 990910679573217476)) (lf 3473689)) (node (node (lf 1187857) (lf 9298122896727891165262) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 945830695786921992) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 135248118464538) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 6107144219) (lf 88520082178060) (lf 6107144219) (lf 6107144219)) (node (lf 1515697) (lf 78072573493262) (lf 1515697) (lf 1515697)) (node (lf 16644964520) (lf 9002893911361545863218) (lf 16644964520) (lf 16644964520)) (lf 7822320286348798918672)) (node (node (lf 100066833784966) (lf 90170758299674) (lf 100066833784966) (lf 100066833784966)) (node (lf 990906280989720716) (lf 945847186716147732) (lf 990906280989720716) (lf 990906280989720716)) (lf 9445854497302812229816) (lf 8855419025868775440412))) (node (node (node (lf 7379454317793767399556) (lf 8043618185729653817398) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 64324987412517) (lf 141301338030162) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068499) (lf 1098968476816801818) (lf 135804653068499) (lf 135804653068499)) (lf 3260711)) (node (node (lf 14161436819) (lf 9298239996915272777818) (lf 14161436819) (lf 14161436819)) (node (lf 12819325107) (lf 1107962482066096140) (lf 12819325107) (lf 12819325107)) (node (lf 8523604055) (lf 891802891139465252) (lf 8523604055) (lf 8523604055)) (lf 3539313)) (node (node (lf 990895282853224588) (lf 882794047180668942) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 116561655931012) (lf 78072707760142) (lf 116561655931012) (lf 116561655931012)) (node (lf 1974385) (lf 1098976173398802482) (lf 1974385) (lf 1974385)) (lf 8043492068447412797464)) (node (node (lf 11879653541) (lf 135250735710234) (lf 11879653541) (lf 11879653541)) (node (lf 122059751022734) (lf 1107993268392067092) (lf 122059751022734) (lf 122059751022734)) (lf 140754468700348) (lf 7379535385880762466334)))) (node (node (node (node (lf 9463472261) (lf 9298140884738121613342) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 945847192018108454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 882787994900316182) (lf 1728595) (lf 1728595)) (lf 2105585)) (node (node (lf 112711552966797) (lf 8043708259921224646714) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 74771756957704) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 1107983372787269658) (lf 8120901657) (lf 8120901657)) (lf 3375425)) (node (node (lf 118208171548823) (lf 1157532865501102088) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 7305658327697637818380) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 801731998103519270) (lf 729121) (lf 729121)) (lf 3473789)) (node (node (lf 270367) (lf 108862456250388) (lf 270367) (lf 270367)) (node (lf 114912455614661) (lf 78072708153358) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135043461982617780) (lf 108859839316038) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7526983236581629083676))) (node (node (node (lf 13356032135) (lf 8043699245025388494892) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 141299190546482) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 747680008763654166) (lf 64327135158293) (lf 64327135158293)) (lf 3440913)) (node (node (lf 113809185431687) (lf 9371900864724097204300) (lf 113809185431687) (lf 113809185431687)) (node (lf 135801968320663) (lf 801715505429102600) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694811) (lf 7248363546) (lf 67626072694811) (lf 67626072694811)) (lf 3293515)) (node (node (lf 31337759301641) (lf 88520081489932) (lf 31337759301641) (lf 31337759301641)) (node (lf 516145) (lf 891789699281633292) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 1098969576328740902) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 7379400270195359711248)) (node (node (lf 98967322140804) (lf 1157522970835828758) (lf 98967322140804) (lf 98967322140804)) (node (lf 59928551710789) (lf 7247970324) (lf 59928551710789) (lf 59928551710789)) (lf 139654554370230) (lf 9371765730346996776988))) (node (node (node (lf 92919001325701) (lf 8043744282121173909550) (lf 92919001325701) (lf 92919001325701)) (node (lf 168228903354419) (lf 141300532723782) (lf 168228903354419) (lf 168228903354419)) (node (lf 48934106587207) (lf 82470754942998) (lf 48934106587207) (lf 48934106587207)) (lf 3391773)) (node (node (lf 82208726765350394861289480) (lf 9298140911126400680014) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 6051171644292049518604) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 747687705479266340) (lf 14832853205) (lf 14832853205)) (lf 3473761)) (node (node (lf 50031738740763) (lf 88520082276364) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 6124994650483552600078) (lf 2105521) (lf 2105521)) (node (lf 8389533805) (lf 891810590002561074) (lf 8389533805) (lf 8389533805)) (lf 9371927853336512643088)) (node (node (lf 26940786663433) (lf 107762944606234) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232104534087) (lf 882803388063301652) (lf 52232104534087) (lf 52232104534087)) (lf 69827243499579) (lf 9372026939125384740892))) (node (node (node (lf 221199) (lf 8043708257722201391158) (lf 221199) (lf 221199)) (node (lf 101716973740197) (lf 10805526636) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164759) (lf 882796790993436698) (lf 135804116164759) (lf 135804116164759)) (lf 3457321)) (node (node (lf 46732801155093) (lf 9372081028500401651824) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 747674506507796492) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 90167201841188) (lf 14967070935) (lf 14967070935)) (lf 3309943)) (node (node (lf 34636696870935) (lf 88520216100878) (lf 34636696870935) (lf 34636696870935)) (node (lf 179225630408775) (lf 7231862345302922264590) (lf 179225630408775) (lf 179225630408775)) (node (lf 140753663295664) (lf 107759387885636) (lf 140753663295664) (lf 140753663295664)) (lf 7379508360984463310872)) (node (node (lf 6789194545579406164104) (lf 801730904430362660) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 108859839004692) (lf 5436465169) (lf 5436465169)) (lf 69827243663455) (lf 7896044219945569435678)))) (node (node (node (node (lf 13221601413) (lf 7379508369780556333096) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 1157559255793827878) (lf 11879702695) (lf 11879702695)) (node (lf 185823505596499) (lf 1107967979624284182) (lf 185823505596499) (lf 185823505596499)) (lf 3350935)) (node (node (lf 7527046286980976582788) (lf 8043744288718243676218) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101717107957927) (lf 1107960283042889736) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384921) (lf 945863679390810138) (lf 14564384921) (lf 14564384921)) (lf 3506497)) (node (node (lf 118208171532435) (lf 141296371859464) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 9002758782482003574796) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 7748515307749944885286) (lf 1827025) (lf 1827025)) (lf 3383707)) (node (node (lf 1319071) (lf 10805411860) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 82465117093908) (lf 14027399367) (lf 14027399367)) (node (lf 66528440148023) (lf 134148204101706) (lf 66528440148023) (lf 66528440148023)) (lf 8855148809891132719132))) (node (node (node (lf 40133852274697) (lf 8855419034664868462636) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 107762944933956) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 801723204292198422) (lf 119311307530437) (lf 119311307530437)) (lf 3178773)) (node (node (lf 113810124955783) (lf 9298239989218691383372) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076626847213796245654) (lf 882780301003620360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060556427474) (lf 1108000964973576218) (lf 122060556427474) (lf 122060556427474)) (lf 3539279)) (node (node (lf 119307280507017) (lf 747686058225090572) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564857) (lf 1098955282677579788) (lf 1564857) (lf 1564857)) (node (lf 958533) (lf 9002956955159259398182) (lf 958533) (lf 958533)) (lf 8043492064049366286352)) (node (node (lf 161631296618535) (lf 88520752971798) (lf 161631296618535) (lf 161631296618535)) (node (lf 100344237589254090412032012) (lf 8187494420) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13872528070710259286072) (lf 9371783744745506291740))) (node (node (node (lf 110511187435657) (lf 8043618184630142189620) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617462112403) (lf 17247879242) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003799) (lf 747687700647411738) (lf 65426781003799) (lf 65426781003799)) (lf 3408159)) (node (node (lf 82209907429036952849055752) (lf 9372081009808703979598) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 639588120148426764) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 9076599815166644076580) (lf 14832804045) (lf 14832804045)) (lf 3244397)) (node (node (lf 33537051025429) (lf 1157507577135939598) (lf 33537051025429) (lf 33537051025429)) (node (lf 5167980613) (lf 738668406630465550) (lf 5167980613) (lf 5167980613)) (node (lf 68726792233005) (lf 97863917453362) (lf 68726792233005) (lf 68726792233005)) (lf 6198808653873847435288)) (node (node (lf 10920724719606218129416) (lf 10805133338) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 61029271330887) (lf 97863783038996) (lf 61029271330887) (lf 61029271330887)) (lf 2072701) (lf 8043537107742221467678))) (node (node (node (lf 1155085) (lf 9371873831031705026614) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 17247977582) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 91266713174042) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3506477)) (node (node (lf 1243039680132481045) (lf 10805583994) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107757) (lf 76970780213260) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 90168141365284) (lf 17114587351) (lf 17114587351)) (lf 3424633)) (node (node (lf 52231030431771) (lf 141296774529038) (lf 52231030431771) (lf 52231030431771)) (node (lf 113812943986823) (lf 9002749776382260445198) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727597867061) (lf 945863681135755332) (lf 68727597867061) (lf 68727597867061)) (lf 8043618169236979400728)) (node (node (lf 1532079) (lf 1157533966891794468) (lf 1532079) (lf 1532079)) (node (lf 5436416017) (lf 134148203823124) (lf 5436416017) (lf 5436416017)) (lf 140204310257855) (lf 9297996769550045495326)))) (node (node (node (node (lf 10134560903) (lf 8043618178033072422952) (lf 10134560903) (lf 10134560903)) (node (lf 12819226767) (lf 882803394304573490) (lf 12819226767) (lf 12819226767)) (node (lf 117661972979858) (lf 7748371183765775745046) (lf 117661972979858) (lf 117661972979858)) (lf 3514795)) (node (node (lf 43432789811215) (lf 9371927876426256826426) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669463) (lf 738665112927502344) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885001) (lf 1107993268392067098) (lf 16711885001) (lf 16711885001)) (lf 3211591)) (node (node (lf 6715326495144419672198) (lf 1107974028146950152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325179) (lf 801717706868277260) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 9076680881059448520742) (lf 1810641) (lf 1810641)) (lf 5829855753602429288464)) (node (node (lf 1351717) (lf 141303619682324) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 82470620020756) (lf 14564270277) (lf 14564270277)) (node (lf 1684415537855774774) (lf 135248118464586) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7379454319987958022172))) (node (node (node (lf 1188989885655154697) (lf 9372080991117006307372) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686313) (lf 108862456283206) (lf 11879686313) (lf 11879686313)) (node (lf 134704470319301) (lf 9076680872263355498518) (lf 134704470319301) (lf 134704470319301)) (lf 3293463)) (node (node (lf 927828394321764486) (lf 9372081008709192351820) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825655833) (lf 74774173270024) (lf 3825655833) (lf 3825655833)) (node (lf 6241869901) (lf 8188166170) (lf 6241869901) (lf 6241869901)) (lf 3277139)) (node (node (lf 972878685320454280) (lf 891801246301208588) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 1098955282677858316) (lf 1548473) (lf 1548473)) (node (lf 16712081577) (lf 1098969576731738150) (lf 16712081577) (lf 16712081577)) (lf 7379517363785671557136)) (node (node (lf 96218610196615) (lf 141297311399958) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960239378628) (lf 1098968476816801812) (lf 120960239378628) (lf 120960239378628)) (lf 16712130777) (lf 8043699236229295472668))) (node (node (node (lf 7379382255801213173892) (lf 8043744285419708792884) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102266662445202) (lf 141301337915474) (lf 102266662445202) (lf 102266662445202)) (node (lf 119311441748119) (lf 90164919828506) (lf 119311441748119) (lf 119311441748119)) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 9372081013107238862932) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 882782497342128140) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 882795694166409252) (lf 14832738461) (lf 14832738461)) (lf 3441009)) (node (node (lf 85837127663781805736280084) (lf 1157515273717448718) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111478853765) (lf 891790796242763790) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856700463) (lf 945853785531105330) (lf 62129856700463) (lf 62129856700463)) (lf 8043483061248158040088)) (node (node (lf 11879653543) (lf 10805411866) (lf 11879653543) (lf 11879653543)) (node (lf 122609439662223) (lf 97864722563092) (lf 122609439662223) (lf 122609439662223)) (lf 114852675792889672658288700) (lf 7379508364282998194206))) (node (node (node (lf 42334217805837) (lf 9298140897932261146678) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 630578719588712456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 91267652698138) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277107)) (node (node (lf 47830836387863) (lf 1157503178686709768) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 1098955282677186572) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 90167336337444) (lf 17114587295) (lf 17114587295)) (lf 3539321)) (node (node (lf 86441664369572614550798350) (lf 141296774627342) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113263121064070) (lf 747675610717143054) (lf 113263121064070) (lf 113263121064070)) (node (lf 7852433461) (lf 1098986069003436100) (lf 7852433461) (lf 7852433461)) (lf 8043744270026546003992)) (node (node (lf 11068316686594672459788) (lf 141298250924068) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16174948559) (lf 134148204101652) (lf 16174948559) (lf 16174948559)) (lf 2105473) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 1204357) (lf 8043744273325080887326) (lf 1204357) (lf 1204357)) (node (lf 12684992653) (lf 882796797234806822) (lf 12684992653) (lf 12684992653)) (node (lf 16174948553) (lf 738672804676976662) (lf 16174948553) (lf 16174948553)) (lf 2105599)) (node (node (lf 112711552868493) (lf 8043699252721969889338) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 738665108095582216) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 97863783039002) (lf 5973385241) (lf 5973385241)) (lf 3359031)) (node (node (lf 87421443301523) (lf 747686057956655112) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341815) (lf 9076536751577721241612) (lf 4228341815) (lf 4228341815)) (node (lf 1056861) (lf 1107975676474867748) (lf 1056861) (lf 1056861)) (lf 3342715)) (node (node (lf 999903581619609742) (lf 141298384551956) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 44535120453641) (lf 882783599538503694) (lf 44535120453641) (lf 44535120453641)) (node (lf 138555110105268) (lf 1107994367903744070) (lf 138555110105268) (lf 138555110105268)) (lf 6715326497336932417564))) (node (node (node (lf 13355835527) (lf 9371765739143089799212) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 141299190448178) (lf 7583703087) (lf 7583703087)) (node (lf 51132995624981) (lf 7231871356900223533078) (lf 51132995624981) (lf 51132995624981)) (lf 3293449)) (node (node (lf 43433863667727) (lf 8043708269816829296716) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968418983) (lf 7305658325498614562824) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232909840411) (lf 1107994367903711258) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 7896026205551422750854) (lf 141296639574028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 9002893890470824935436) (lf 17114325167) (lf 17114325167)) (node (lf 1777825) (lf 945847186716442662) (lf 1777825) (lf 1777825)) (lf 9371630615761105649680)) (node (node (lf 99517413499013) (lf 738678859641421846) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486237360290627659) (lf 108856348983316) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139654621749430) (lf 8188182636) (lf 139654621749430) (lf 139654621749430)) (lf 9371756723147742019612))) (node (node (node (lf 110512261111943) (lf 7896134300734210031662) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686353) (lf 141300532625478) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 1098960780235718678) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3490073)) (node (node (lf 9346855575561) (lf 9371909873022863589454) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 1098953083654602760) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 7305658340891777351716) (lf 8389369933) (lf 8389369933)) (lf 3375457)) (node (node (lf 50031738724379) (lf 141296640311308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 78072707710990) (lf 1515681) (lf 1515681)) (node (lf 16107765928) (lf 9076680887656518287410) (lf 16107765928) (lf 16107765928)) (lf 7896107262643771342864)) (node (node (lf 100067236438150) (lf 91270269943834) (lf 100067236438150) (lf 100067236438150)) (node (lf 1695823) (lf 91266847391764) (lf 1695823) (lf 1695823)) (lf 69827377979483) (lf 9150566931048665137180))) (node (node (node (lf 122893) (lf 9297996782744185028662) (lf 122893) (lf 122893)) (node (lf 64324987412501) (lf 17247879276) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976631447) (lf 1107975676205760538) (lf 122609976631447) (lf 122609976631447)) (lf 3309863)) (node (node (lf 115460667523219) (lf 9372026973210245202010) (lf 115460667523219) (lf 115460667523219)) (node (lf 104466222637234) (lf 6124994649384040972300) (lf 104466222637234) (lf 104466222637234)) (node (lf 6376054815) (lf 891802893421166628) (lf 6376054815) (lf 6376054815)) (lf 3211639)) (node (node (lf 990895282853224588) (lf 1157532865903755278) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 116561924366468) (lf 1098956382188814350) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129856946257) (lf 1098976173801504818) (lf 62129856946257) (lf 62129856946257)) (lf 7379454317788934766616)) (node (node (lf 101716168319113) (lf 141303753916442) (lf 101716168319113) (lf 101716168319113)) (node (lf 999913480378695822) (lf 108856617779220) (lf 999913480378695822) (lf 999913480378695822)) (lf 1153060609204125884) (lf 7527109338470707314718)))) (node (node (node (node (lf 11074084997) (lf 9371927861033094037534) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1157540564095877158) (lf 1433647) (lf 1433647)) (node (lf 1522266157846528083) (lf 82468338352150) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3219847)) (node (node (lf 774704907479523460) (lf 9298086856935755857978) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424633159703) (lf 945830694041632776) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 97864722563098) (lf 14564384981) (lf 14564384981)) (lf 3408193)) (node (node (lf 118207768879239) (lf 891801246032773128) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 747674508923813900) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 801732000385220646) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506557)) (node (node (lf 270365) (lf 141300532297748) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 1098956382189207566) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 115455969345610) (lf 2023543) (lf 2023543)) (lf 7822131141761518780444))) (node (node (node (lf 7305658333200028598407) (lf 9371864818334892130348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288670225) (lf 1157533969039278148) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045589) (lf 9002758787979561713686) (lf 64327672045589) (lf 64327672045589)) (lf 3457297)) (node (node (lf 96217938927759) (lf 9298122895628379537484) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 801715507710803976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072629275) (lf 134148203823130) (lf 67626072629275) (lf 67626072629275)) (lf 3391821)) (node (node (lf 84628054252200188107210772) (lf 141296639623180) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499761) (lf 945832893065281548) (lf 499761) (lf 499761)) (node (lf 958573) (lf 1107976775717699622) (lf 958573) (lf 958573)) (lf 8043483056850111528976)) (node (node (lf 98967590576260) (lf 882794047717539862) (lf 98967590576260) (lf 98967590576260)) (node (lf 42336231399437) (lf 7382188052) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 8043618171436002656284))) (node (node (node (lf 110511187370117) (lf 9372026949020989390894) (lf 110511187370117) (lf 110511187370117)) (node (lf 168229171789875) (lf 141301337702474) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232641470535) (lf 1098960780235997206) (lf 52232641470535) (lf 52232641470535)) (lf 3440925)) (node (node (lf 82209907356971112272592904) (lf 9371927887421373104206) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 6124958620587021942796) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 7231925407792333471780) (lf 14832853197) (lf 14832853197)) (lf 3490145)) (node (node (lf 6107389979) (lf 141296640409612) (lf 6107389979) (lf 6107389979)) (node (lf 2105505) (lf 7231799294908138962958) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 9002902918560800620594) (lf 68727060930637) (lf 68727060930637)) (lf 9372026932528314974224)) (node (node (lf 31338833174537) (lf 107760797122586) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 891810587452260372) (lf 61028197556295) (lf 61028197556295)) (lf 13946306041455445753914) (lf 9372080982320913285148))) (node (node (node (lf 614415) (lf 8855364996966898057270) (lf 614415) (lf 614415)) (node (lf 134702591025331) (lf 17247977580) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653068487) (lf 891803990382395418) (lf 135804653068487) (lf 135804653068487)) (lf 3506473)) (node (node (lf 46732801187861) (lf 9372081032898448162936) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074925) (lf 801717702841548812) (lf 4094074925) (lf 4094074925)) (node (lf 14967070927) (lf 90167336058916) (lf 14967070927) (lf 14967070927)) (lf 3342711)) (node (node (lf 52228882915351) (lf 141296774234126) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167279687) (lf 738668409180684302) (lf 179226167279687) (lf 179226167279687)) (node (lf 2007157) (lf 1098986069003157572) (lf 2007157) (lf 2007157)) (lf 7379517368183718068248)) (node (node (lf 12550791341) (lf 882795697723179044) (lf 12550791341) (lf 12550791341)) (node (lf 7583965261) (lf 115454224449556) (lf 7583965261) (lf 7583965261)) (lf 69827243663423) (lf 8043618172535514284062)))) (node (node (node (node (lf 13221798021) (lf 7379517376979811090472) (lf 13221798021) (lf 13221798021)) (node (lf 11879702671) (lf 1157560355305472038) (lf 11879702671) (lf 11879702671)) (node (lf 120410953392339) (lf 6567779563046216957974) (lf 120410953392339) (lf 120410953392339)) (lf 3416479)) (node (node (lf 1171471) (lf 8855419042361449857082) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 74774978183176) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368585) (lf 107759387836442) (lf 14564368585) (lf 14564368585)) (lf 3522881)) (node (node (lf 118209782145171) (lf 88519813742600) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 7231925394598193938444) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 882796793678037030) (lf 2105567) (lf 2105567)) (lf 3506559)) (node (node (lf 1319069) (lf 17247862804) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 747680004065902612) (lf 14564270279) (lf 14564270279)) (node (lf 69826975031351) (lf 135247849947210) (lf 69826975031351) (lf 69826975031351)) (lf 9150296715071022415900))) (node (node (node (lf 40134926016521) (lf 9298140892434703007788) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 141300398391364) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771155) (lf 882787995303313430) (lf 134704738771155) (lf 134704738771155)) (lf 3293461)) (node (node (lf 113811198697607) (lf 9372026965513663807564) (lf 113811198697607) (lf 113811198697607)) (node (lf 9076653869361651826838) (lf 9002893888271801679880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14899970267) (lf 7382859802) (lf 14899970267) (lf 14899970267)) (lf 3162451)) (node (node (lf 972865490711134344) (lf 801729253753634828) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564849) (lf 1107962482066538508) (lf 1564849) (lf 1564849)) (node (lf 958501) (lf 1098969576329019430) (lf 958501) (lf 958501)) (lf 8043537100045640073232)) (node (node (lf 161631833489447) (lf 141297311105046) (lf 161631833489447) (lf 161631833489447)) (node (lf 100344827939109294114897932) (lf 882795691481792532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13872528070710125068344) (lf 7822320292945868685340))) (node (node (node (lf 110512261177481) (lf 7822320306140008218676) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816485367955) (lf 141303753916490) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426780905495) (lf 801730896981164058) (lf 65426780905495) (lf 65426780905495)) (lf 3473695)) (node (node (lf 79724190736521) (lf 8855419056655101018196) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 9002650696090946486284) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 801730901813116964) (lf 16980353237) (lf 16980353237)) (lf 3244399)) (node (node (lf 51129237069845) (lf 88520215707662) (lf 51129237069845) (lf 51129237069845)) (node (lf 5704851525) (lf 747675606019424270) (lf 5704851525) (lf 5704851525)) (node (lf 13429788193594314162220) (lf 1098976173398507570) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 6862891440528599253016)) (node (node (lf 101716168335525) (lf 17247584282) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 97863917256724) (lf 61028197523471) (lf 61028197523471)) (lf 68727732084845) (lf 6862963501421172195358))) (node (node (node (lf 1946296333) (lf 9371900852629469298742) (lf 1946296333) (lf 1946296333)) (node (lf 134702591025317) (lf 135250735743094) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 91266847391770) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162419)) (node (node (lf 1243039680132513813) (lf 725156514947497992) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107741) (lf 945832893064888332) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 945846088949710884) (lf 14967038111) (lf 14967038111)) (lf 3449251)) (node (node (lf 34636696838159) (lf 1107974028549603342) (lf 34636696838159) (lf 34636696838159)) (node (lf 118210990497927) (lf 738668412401909774) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121131093) (lf 9002956971651933814852) (lf 8121131093) (lf 8121131093)) (lf 7822320290746845429784)) (node (node (lf 12483674284) (lf 90168611127332) (lf 12483674284) (lf 12483674284)) (node (lf 7583965201) (lf 135247849668628) (lf 7583965201) (lf 7583965201)) (lf 140754603131102) (lf 9371783745845017919518)))) (node (node (node (node (lf 11208302727) (lf 7822320299542938452008) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 1157533967831318578) (lf 105015105872015) (lf 105015105872015)) (node (lf 119860996235410) (lf 738672809508896790) (lf 119860996235410) (lf 119860996235410)) (lf 3547567)) (node (node (lf 43433863553039) (lf 9372026955618059157562) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841255) (lf 9002749773083725561864) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 107760327360538) (lf 16711884953) (lf 16711884953)) (lf 3227975)) (node (node (lf 7895918115861830975622) (lf 88519813840904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 801717707673583628) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 882796794617561126) (lf 2105565) (lf 2105565)) (lf 6862873421732043227152)) (node (node (lf 3557105701) (lf 135250735710228) (lf 3557105701) (lf 3557105701)) (node (lf 13490495625) (lf 1098960780235292692) (lf 13490495625) (lf 13490495625)) (node (lf 140204444672215) (lf 115456103776338) (lf 140204444672215) (lf 140204444672215)) (lf 8043537106642709839900))) (node (node (node (lf 1188989886728896521) (lf 7379508373079091216430) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686289) (lf 141300532330566) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771141) (lf 891795196839772182) (lf 134704738771141) (lf 134704738771141)) (lf 3326231)) (node (node (lf 927837190414786694) (lf 8043744299713359953998) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8120639543) (lf 1098953083654324232) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 134148204118042) (lf 8389369947) (lf 8389369947)) (lf 3293523)) (node (node (lf 2080612379) (lf 88520081883148) (lf 2080612379) (lf 2080612379)) (node (lf 1548465) (lf 1107962482066817036) (lf 1548465) (lf 1548465)) (node (lf 16174882985) (lf 882803388466102322) (lf 16174882985) (lf 16174882985)) (lf 9371765723749927010320)) (node (node (lf 100617059360903) (lf 1157559254720086038) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362968211596) (lf 882796790993436692) (lf 114362968211596) (lf 114362968211596)) (lf 16712130745) (lf 9371864809538799108124))) (node (node (node (lf 7379454313395251101828) (lf 9298140896832749518900) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102266796662930) (lf 141301337931858) (lf 102266796662930) (lf 102266796662930)) (node (lf 135804250415303) (lf 945846087204503578) (lf 135804250415303) (lf 135804250415303)) (lf 3162407)) (node (node (lf 7674638256168252833928) (lf 9371927891819419615318) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67623924949019) (lf 76970780164108) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376087639) (lf 9002893903664964468772) (lf 6376087639) (lf 6376087639)) (lf 3457393)) (node (node (lf 85837127663781805736280076) (lf 747686058359308302) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 78070291841038) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438094895) (lf 9002956961756329164850) (lf 69826438094895) (lf 69826438094895)) (lf 6198817661073102192664)) (node (node (lf 12416524455) (lf 17247862810) (lf 12416524455) (lf 12416524455)) (node (lf 122059751022790) (lf 107757106135060) (lf 122059751022790) (lf 122059751022790)) (lf 114852675792889672121417788) (lf 8043591150937750011934))) (node (node (node (lf 86321394720901) (lf 9372026953419035902006) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098981675520925874) (lf 74768535683080) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798001593970114710) (lf 882803388063301658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309875)) (node (node (lf 47832447000599) (lf 141296371138568) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 1107962482066145292) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 1098968476817391652) (lf 778329) (lf 778329)) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 141297310679060) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661167575174) (lf 7231925395697705566222) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104933028053) (lf 1107993268392394820) (lf 139104933028053) (lf 139104933028053)) (lf 9372026936926361485336)) (node (node (lf 90673421238059478307602444) (lf 1157559255659610148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 135247849947156) (lf 14027448465) (lf 14027448465)) (lf 1056895) (lf 9298077834343338311710))))) (node (node (node (node (node (lf 1204359) (lf 8855419026968287068190) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1157533967026012198) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 747680004065935382) (lf 14027399313) (lf 14027399313)) (lf 2105597)) (node (node (lf 95118293049477) (lf 9298077849736501100602) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633258023) (lf 801715503818293256) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901705) (lf 97863917256730) (lf 8120901705) (lf 8120901705)) (lf 3359035)) (node (node (lf 100615582834835) (lf 1157516372826439688) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341807) (lf 738667312890281996) (lf 4228341807) (lf 4228341807)) (node (lf 729169) (lf 7231925408891845099558) (lf 729169) (lf 729169)) (lf 3391869)) (node (node (lf 8191210140627843072142) (lf 107762944606228) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933166964745) (lf 9002893891570336563214) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355885252788) (lf 945864780647383110) (lf 136355885252788) (lf 136355885252788)) (lf 6862900449926877265948))) (node (node (node (lf 11208417415) (lf 8043618180232095678508) (lf 11208417415) (lf 11208417415)) (node (lf 3288703017) (lf 1157559256599134258) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 7305658333195195957270) (lf 64327135158341) (lf 64327135158341)) (lf 3391755)) (node (node (lf 87420906365063) (lf 9298086866831360507980) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968418967) (lf 747672309900558344) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 108859839004698) (lf 67626072694859) (lf 67626072694859)) (lf 3539273)) (node (node (lf 1253401) (lf 725162012774154252) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 9076680866765797359628) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 91266713468966) (lf 2105553) (lf 2105553)) (lf 5829873768000938803216)) (node (node (lf 98967590600869) (lf 1157515274254319638) (lf 98967590600869) (lf 98967590600869)) (node (lf 1679437) (lf 4966268948) (lf 1679437) (lf 1679437)) (node (lf 1144050661371592886) (lf 134148606820460) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7379517370382741323804))) (node (node (node (lf 92918464454789) (lf 8043708253324154880046) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466419) (lf 1157559257941311558) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716100) (lf 1107967979624677398) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3522841)) (node (node (lf 26939175854093) (lf 8855419053356566134862) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639513) (lf 74774978854920) (lf 8120639513) (lf 8120639513)) (node (lf 6241755165) (lf 747687703063347236) (lf 6241755165) (lf 6241755165)) (lf 3408225)) (node (node (lf 3959676955) (lf 1098966829160628236) (lf 3959676955) (lf 3959676955)) (node (lf 2105529) (lf 1107963581577723918) (lf 2105529) (lf 2105529)) (node (lf 16644636840) (lf 882803391687327794) (lf 16644636840) (lf 16644636840)) (lf 8043681215233716191248)) (node (node (lf 1384489) (lf 141298384551962) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 1098969576328445972) (lf 44535523139655) (lf 44535523139655)) (lf 69827377979451) (lf 9298140883638609985564))) (node (node (node (lf 221197) (lf 9371864823832450269238) (lf 221197) (lf 221197)) (node (lf 64324987297813) (lf 141303619682412) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 90168141053978) (lf 135804116164807) (lf 135804116164807)) (lf 3326247)) (node (node (lf 29139004497941) (lf 9372081016405773746266) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 675616917167456268) (lf 4094124077) (lf 4094124077)) (node (lf 6375989279) (lf 891802894360690724) (lf 6375989279) (lf 6375989279)) (lf 3252619)) (node (node (lf 1302559) (lf 891801246435426318) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 6125057700878335901710) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323012656) (lf 891820485607211076) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8043537104443686584344)) (node (node (lf 12416524453) (lf 10805526554) (lf 12416524453) (lf 12416524453)) (node (lf 122059683840142) (lf 108858899480596) (lf 122059683840142) (lf 122059683840142)) (lf 2089087) (lf 7600896314765679738910)))) (node (node (node (node (lf 13221568645) (lf 9372026940224896368670) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 141298385125414) (lf 61026184060967) (lf 61026184060967)) (node (lf 185823237144659) (lf 82470620053526) (lf 185823237144659) (lf 185823237144659)) (lf 3252619)) (node (node (lf 918828891648401540) (lf 9371873833230728282170) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93694038668630720082395158) (lf 74774038659080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 891820483057057818) (lf 14564384969) (lf 14564384969)) (lf 3440961)) (node (node (lf 118209782161559) (lf 1157533965012746248) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 7748380185467472363532) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 7305793449980110340134) (lf 1827037) (lf 1827037)) (lf 3539325)) (node (node (lf 270361) (lf 10805133332) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 1107963581578166286) (lf 13490512069) (lf 13490512069)) (node (lf 69827109511255) (lf 1098993765584617546) (lf 69827109511255) (lf 69827109511255)) (lf 7895918118056491204636))) (node (node (node (lf 1122313) (lf 9371873825534146887724) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 141300398112836) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 7231925400095752077334) (lf 64327135043605) (lf 64327135043605)) (lf 3490065)) (node (node (lf 113811198713999) (lf 8855419052257054507084) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076653869361651925158) (lf 801715507845021704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060556427474) (lf 135247849668634) (lf 122060556427474) (lf 122060556427474)) (lf 3457357)) (node (node (lf 84628054252200188107210760) (lf 738678858970333196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 76973062307852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 892997) (lf 91267652993062) (lf 892997) (lf 892997)) (lf 6862900443329807499280)) (node (node (lf 1368103) (lf 1157532866440626198) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 134148203429908) (lf 59928551710733) (lf 59928551710733)) (lf 13872528070710259515480) (lf 9150422815860589019164))) (node (node (node (lf 110512261111941) (lf 9372080992216517935150) (lf 110512261111941) (lf 110512261111941)) (node (lf 168229171806259) (lf 10805411914) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426781003847) (lf 1107967979624955926) (lf 65426781003847) (lf 65426781003847)) (lf 3490077)) (node (node (lf 82209907429036952849072140) (lf 9372026966613175435342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 7231763265011608305676) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 801730898591891492) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 1286173) (lf 88520215658510) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 675618016679084046) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 945853783786209330) (lf 68727060930605) (lf 68727060930605)) (lf 9372080975723843518480)) (node (node (lf 26940786647049) (lf 108862456250394) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435743043599) (lf 97861501337620) (lf 43435743043599) (lf 43435743043599)) (lf 1702428837122097210) (lf 6862945487022662680606))) (node (node (node (lf 614427) (lf 9150512902146787754038) (lf 614427) (lf 614427)) (node (lf 103915996995749) (lf 141303619682414) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 91264431472666) (lf 135804653068439) (lf 135804653068439)) (lf 3522857)) (node (node (lf 1243022086335823893) (lf 141296371245064) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094074909) (lf 882782497342177292) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 1098968476817113124) (lf 17114587355) (lf 17114587355)) (lf 3375481)) (node (node (lf 34636696870927) (lf 945844441963970574) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167328839) (lf 7748371179367729233934) (lf 179226167328839) (lf 179226167328839)) (node (lf 8389599349) (lf 1107993268392116292) (lf 8389599349) (lf 8389599349)) (lf 7527091320773662916632)) (node (node (lf 1433773) (lf 1157532867380150308) (lf 1433773) (lf 1433773)) (node (lf 5436448785) (lf 7248363540) (lf 5436448785) (lf 5436448785)) (lf 69826975227999) (lf 8855274911780210950174)))) (node (node (node (node (lf 882795696314450053) (lf 9371765736944066543656) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318524477583) (lf 91270270631974) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211795902611) (lf 7231862349700968775702) (lf 118211795902611) (lf 118211795902611)) (lf 3449251)) (node (node (lf 2080514063) (lf 9150566947541339553850) (lf 2080514063) (lf 2080514063)) (node (lf 101717107859607) (lf 738665110645800968) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 107759522054170) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 118209782210711) (lf 141296371875848) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325103) (lf 801717704452358156) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 882796793812254758) (lf 1826977) (lf 1826977)) (lf 3539327)) (node (node (lf 1319065) (lf 10805428244) (lf 1319065) (lf 1319065)) (node (lf 13490512009) (lf 891795194289242132) (lf 13490512009) (lf 13490512009)) (node (lf 1684415537923154006) (lf 8188166218) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 9297870667660967264284))) (node (node (node (lf 40134926082057) (lf 9371927868729675431980) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 1157559257807093828) (lf 11879702673) (lf 11879702673)) (node (lf 121510330785989) (lf 882787997585014806) (lf 121510330785989) (lf 121510330785989)) (lf 3211543)) (node (node (lf 113811198828687) (lf 9298276018015710412876) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653868811560468630) (lf 891787500258377736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14765744338) (lf 134148204101658) (lf 14765744338) (lf 14765744338)) (lf 3195219)) (node (node (lf 972878685320454294) (lf 882794047046451212) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564833) (lf 76974001831948) (lf 1564833) (lf 1564833)) (node (lf 565285) (lf 1107976775717978150) (lf 565285) (lf 565285)) (lf 7600842263873569800208)) (node (node (lf 161631833538599) (lf 1157540563022135318) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912724033677) (lf 90164919828500) (lf 114912724033677) (lf 114912724033677)) (lf 16712130805) (lf 8043681221830785957916))) (node (node (node (lf 110512261243017) (lf 9371864822732938641460) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266796671155) (lf 17247977546) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311441748167) (lf 882795691481792538) (lf 119311441748167) (lf 119311441748167)) (lf 3490079)) (node (node (lf 97316511015053) (lf 9298140914424935563348) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 747674506507747340) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 882795691884707876) (lf 14832803997) (lf 14832803997)) (lf 3285391)) (node (node (lf 33537050976269) (lf 141296773840910) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111747322053) (lf 801718802353176590) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826572574799) (lf 1107983372787466290) (lf 69826572574799) (lf 69826572574799)) (lf 7379400274593406222360)) (node (node (lf 92919941079177) (lf 115459526115354) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 1098976173398310932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329366109) (lf 8043555122140730982430))) (node (node (node (lf 24740957921293) (lf 8043744286519220420662) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460773) (lf 141303753949302) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 1098969576328445978) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195187)) (node (node (lf 1237015) (lf 1157502079175065608) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 76973061914636) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 9076743930354720194596) (lf 17114587343) (lf 17114587343)) (lf 3473785)) (node (node (lf 52228882882575) (lf 1157560353694859278) (lf 52228882882575) (lf 52228882882575)) (node (lf 118211393151111) (lf 7231871352502177021966) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528305913909) (lf 945863682075279428) (lf 66528305913909) (lf 66528305913909)) (lf 8043681219631762702360)) (node (node (lf 1417261) (lf 90170758889508) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 8187887636) (lf 14027448525) (lf 14027448525)) (lf 1153061708849987774) (lf 8043681222930297585694)))) (node (node (node (node (lf 13355786375) (lf 9371864816135868874792) (lf 13355786375) (lf 13355786375)) (node (lf 855780697969049742) (lf 141299190153266) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119861130453138) (lf 9002749780780306956310) (lf 119861130453138) (lf 119861130453138)) (lf 3383707)) (node (node (lf 3154370575) (lf 9372080998813587701818) (lf 3154370575) (lf 3154370575)) (node (lf 105015642841239) (lf 9076536749378697986056) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 108856617779226) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 7896026205551489900690) (lf 725157614727577612) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292319) (lf 7305793435686459179020) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 891803990651093030) (lf 1810593) (lf 1810593)) (lf 7379382255796850196496)) (node (node (lf 1315079681447624741) (lf 10805526548) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027399305) (lf 1107967979624251412) (lf 14027399305) (lf 14027399305)) (node (lf 140204444672183) (lf 1098993765584830546) (lf 140204444672183) (lf 140204444672183)) (lf 8043555121041219354652))) (node (node (node (lf 1188989886728962057) (lf 8043699246124900122670) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686381) (lf 1157540566243360838) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206597) (lf 9076689879462610255894) (lf 134705007206597) (lf 134705007206597)) (lf 3408153)) (node (node (lf 927837191354318991) (lf 8855401038958056620110) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 1107960283043282952) (lf 3825639449) (lf 3825639449)) (node (lf 6241869853) (lf 1108019656671526938) (lf 6241869853) (lf 6241869853)) (lf 3342675)) (node (node (lf 32437673631771) (lf 945844441829752844) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 76974002110476) (lf 1548449) (lf 1548449)) (node (lf 16711753897) (lf 882803390747803698) (lf 16711753897) (lf 16711753897)) (lf 7379535378184181071888)) (node (node (lf 100067236446375) (lf 1157560354231730198) (lf 100067236446375) (lf 100067236446375)) (node (lf 120960239378572) (lf 891803990382395412) (lf 120960239378572) (lf 120960239378572)) (lf 16712114393) (lf 9371873816738053865500))) (node (node (node (lf 7379454317793297612932) (lf 9372026952319524274228) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 1108000967859552338) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 90167201529882) (lf 119311441649815) (lf 119311441649815)) (lf 3211559)) (node (node (lf 12013723795) (lf 9372026971011221946454) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025091634) (lf 76973061865484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087631) (lf 9076680879959936892964) (lf 6376087631) (lf 6376087631)) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 1157516373229092878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561924391109) (lf 945833992576516110) (lf 116561924391109) (lf 116561924391109)) (node (lf 1648386740367253550) (lf 1098976173398786098) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 6862900447727854010392)) (node (node (lf 11342766217) (lf 10805428250) (lf 11342766217) (lf 11342766217)) (node (lf 999913480378695822) (lf 107759387836436) (lf 999913480378695822) (lf 999913480378695822)) (lf 114852675792886373586534460) (lf 8043600158137004769310))) (node (node (node (lf 95117487743109) (lf 9372062982216054931510) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675520925860) (lf 74774038609928) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 891810587452260378) (lf 8120901719) (lf 8120901719)) (lf 3326259)) (node (node (lf 1252047977422454807) (lf 1157507576733286408) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058205) (lf 6567779557548658819084) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 1107975676206350372) (lf 778321) (lf 778321)) (lf 3219847)) (node (node (lf 105014031999119) (lf 10804740116) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661570228358) (lf 801718803963985934) (lf 117661570228358) (lf 117661570228358)) (node (lf 139104933028021) (lf 107760327688260) (lf 139104933028021) (lf 139104933028021)) (lf 9372080980121890029592)) (node (node (lf 11879686309) (lf 90170759004196) (lf 11879686309) (lf 11879686309)) (node (lf 14027432137) (lf 8188166164) (lf 14027432137) (lf 14027432137)) (lf 1056893) (lf 9371864810638310735902))))) (node (node (node (node (node (lf 9798992004) (lf 9150566932148176764958) (lf 9798992004) (lf 9798992004)) (node (lf 103915460010125) (lf 141298384846886) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 801723200399687702) (lf 16174948497) (lf 16174948497)) (lf 2105593)) (node (node (lf 112710479093893) (lf 9371864826031473524794) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258007) (lf 891787497707880456) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973286937) (lf 1098976173398310938) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 118207768879251) (lf 882794046778015752) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341791) (lf 7231871351402665394188) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 7305712385186817523750) (lf 1056857) (lf 1056857)) (lf 3416479)) (node (node (lf 1318945) (lf 141300398063636) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039078920) (lf 78072573935630) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 138554908508340) (lf 1098987168515063878) (lf 138554908508340) (lf 138554908508340)) (lf 7379409283991684235292))) (node (node (node (lf 13355901063) (lf 7600977387255553949740) (lf 13355901063) (lf 13355901063)) (node (lf 3288702993) (lf 1157560356110778418) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 747680006481952790) (lf 46734814781461) (lf 46734814781461)) (lf 3408145)) (node (node (lf 96216999387271) (lf 8043735291414593568844) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802505322663) (lf 7231925392399170682888) (lf 135802505322663) (lf 135802505322663)) (node (lf 50033349713947) (lf 115454224449562) (lf 50033349713947) (lf 50033349713947)) (lf 3244363)) (node (node (lf 13745439023113) (lf 1157507577001721868) (lf 13745439023113) (lf 13745439023113)) (node (lf 516153) (lf 891789696999931916) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 91266847686694) (lf 1712289) (lf 1712289)) (lf 6198808649475800924176)) (node (node (lf 94569275629700) (lf 1157516373765963798) (lf 94569275629700) (lf 94569275629700)) (node (lf 44535388921925) (lf 115454224056340) (lf 44535388921925) (lf 44535388921925)) (node (lf 136356019486902) (lf 135248118464620) (lf 136356019486902) (lf 136356019486902)) (lf 7896026204447548293148))) (node (node (node (lf 110510650499205) (lf 9371873826633658515502) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 1157560357452955718) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 82471559970838) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 26939175854089) (lf 9150566958536455831630) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 639588114645499916) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 747687705345048612) (lf 8389369885) (lf 8389369885)) (lf 3440993)) (node (node (lf 6107160603) (lf 1107974028415385612) (lf 6107160603) (lf 6107160603)) (node (lf 1450145) (lf 6051207674188580175886) (lf 1450145) (lf 1450145)) (node (lf 136355549610152) (lf 891810587720859698) (lf 136355549610152) (lf 136355549610152)) (lf 9371864802941729341456)) (node (node (lf 22542605918217) (lf 97867339808794) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806791) (lf 1107976775717404692) (lf 61028331806791) (lf 61028331806791)) (lf 68727731871803) (lf 9371927859933582409756))) (node (node (node (lf 614413) (lf 7896134305132256542774) (lf 614413) (lf 614413)) (node (lf 93091568025198314593222676) (lf 141303753916524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 801731996492808218) (lf 118211661586583) (lf 118211661586583)) (lf 3424553)) (node (node (lf 46731190542357) (lf 9372063014101892137072) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 738667307118837772) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 945846087204814884) (lf 8523603999) (lf 8523603999)) (lf 3277175)) (node (node (lf 17044242358287) (lf 1157533965415399438) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 6567779558648170446862) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13577380161132188794928) (lf 945863679390859332) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7600842268271616311320)) (node (node (lf 11342749833) (lf 17247977498) (lf 11342749833) (lf 11342749833)) (node (lf 7583965263) (lf 1098987168514752532) (lf 7583965263) (lf 7583965263)) (lf 69827243729007) (lf 7822257243650597011486)))) (node (node (node (node (lf 11074117765) (lf 9372080983420424912926) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 141298385141798) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 1098960780235325462) (lf 185823505580115) (lf 185823505580115)) (lf 3318163)) (node (node (lf 918828892453707908) (lf 8043735281518988918842) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407757334) (lf 1098953083653931016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 107757106135066) (lf 16711885015) (lf 16711885015)) (lf 3473729)) (node (node (lf 100615985488019) (lf 945844441561317384) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 747674511205515276) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 882796791396335654) (lf 1827033) (lf 1827033)) (lf 3359103)) (node (node (lf 270353) (lf 141301337702420) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 1098956382189486094) (lf 110514274869385) (lf 110514274869385)) (node (lf 69827109511223) (lf 7382859850) (lf 69827109511223) (lf 69827109511223)) (lf 8043492070646436053020))) (node (node (node (lf 22541666230281) (lf 8043735273822407524396) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 1157540566109143108) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400518164) (lf 801723202010497046) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522833)) (node (node (lf 96217938911367) (lf 9298140910026889052236) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 9076599799773481287688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060556427474) (lf 115455969345562) (lf 122060556427474) (lf 122060556427474)) (lf 3490125)) (node (node (lf 84628054252200188107194376) (lf 1157515273583230988) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 76973196525580) (lf 1564861) (lf 1564861)) (node (lf 892965) (lf 945847188461338662) (lf 892965) (lf 892965)) (lf 7379409277394614468624)) (node (node (lf 1324087980348211239) (lf 1157533965952270358) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551661581) (lf 135247849275412) (lf 59928551661581) (lf 59928551661581)) (lf 113643749955258445950812216) (lf 9297996768450533867548))) (node (node (node (lf 92919001391241) (lf 9371765743541136310324) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816619602099) (lf 17247862858) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 82471560249366) (lf 47834326425623) (lf 47834326425623)) (lf 3359007)) (node (node (lf 82209907429036952849072136) (lf 9372062995410194464846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 639588117866725388) (lf 12416622761) (lf 12416622761)) (node (lf 14832853149) (lf 801730900873592868) (lf 14832853149) (lf 14832853149)) (lf 3539297)) (node (node (lf 15944730714125) (lf 141296773791758) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9002686725987477143566) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 97863783235634) (lf 62129722466349) (lf 62129722466349)) (lf 5829873772398985314328)) (node (node (lf 10920724719606218145800) (lf 141300532297754) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197556239) (lf 945853783786012692) (lf 61028197556239) (lf 61028197556239)) (lf 1702429936633724986) (lf 7379454321087469649950))) (node (node (node (lf 1197998184555724812) (lf 9298086854736732602422) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 134702859460787) (lf 141303753916526) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116066455) (lf 945847186716147738) (lf 135804116066455) (lf 135804116066455)) (lf 3391789)) (node (node (lf 1243039678521868309) (lf 17247862817) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094009373) (lf 891789696731136012) (lf 4094009373) (lf 4094009373)) (node (lf 14967038159) (lf 1107975676206071844) (lf 14967038159) (lf 14967038159)) (lf 3408249)) (node (node (lf 52228882915343) (lf 141296774512654) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 738668411462385678) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727597867093) (lf 107760327409732) (lf 68727597867093) (lf 68727597867093)) (lf 9371765728147973521432)) (node (node (lf 1532077) (lf 891802896977936420) (lf 1532077) (lf 1532077)) (node (lf 7583965257) (lf 7382581268) (lf 7583965257) (lf 7583965257)) (lf 115457138711704186634616894) (lf 9150422816960100646942)))) (node (node (node (node (lf 9597689991) (lf 7379535391378320605224) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 141298385240102) (lf 11745419407) (lf 11745419407)) (node (lf 119861130461395) (lf 738672807227195414) (lf 119861130461395) (lf 119861130461395)) (lf 3482023)) (node (node (lf 25840603766799) (lf 9298140900131284402234) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 7748371176069194350600) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 1098986069003108378) (lf 14564368537) (lf 14564368537)) (lf 3162439)) (node (node (lf 118209782145159) (lf 1157559253780561928) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819325087) (lf 801717706734059532) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 9002893904764476096550) (lf 1810649) (lf 1810649)) (lf 5756068777307456864272)) (node (node (lf 1319057) (lf 17247879188) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 82468338319380) (lf 14027399365) (lf 14027399365)) (node (lf 1684412239320891446) (lf 135247849963594) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9371657643955939688476))) (node (node (node (lf 1188972293469110281) (lf 9372026947921477763116) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686383) (lf 1157560357318737988) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206611) (lf 9002893895968383074326) (lf 134705007206611) (lf 134705007206611)) (lf 3277079)) (node (node (lf 783713206245908614) (lf 9372062994310682837068) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655861) (lf 74774039052296) (lf 3825655861) (lf 3825655861)) (node (lf 14899962066) (lf 135247849947162) (lf 14899962066) (lf 14899962066)) (lf 3227987)) (node (node (lf 7969822190145161576584) (lf 1157532865769537548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 945832894810177548) (lf 2105535) (lf 2105535)) (node (lf 16712081609) (lf 1098969576329035814) (lf 16712081609) (lf 16712081609)) (lf 7379508356586416799760)) (node (node (lf 100617059377319) (lf 141297311383574) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793800333) (lf 90167201529876) (lf 121509793800333) (lf 121509793800333)) (lf 136905775554745) (lf 7600977378459460927516))) (node (node (node (lf 6198790635083801870468) (lf 9298086853637220974644) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100067639189650) (lf 115459526328402) (lf 100067639189650) (lf 100067639189650)) (node (lf 135804250415315) (lf 891802890870751258) (lf 135804250415315) (lf 135804250415315)) (lf 3522847)) (node (node (lf 7674638256168252850316) (lf 9372026969911710318676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 801717702841499660) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 7748515306650433257508) (lf 16980353229) (lf 16980353229)) (lf 3408241)) (node (node (lf 51129237020685) (lf 738678859104550926) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 882783596853805070) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826572574767) (lf 97864722759730) (lf 69826572574767) (lf 69826572574767)) (lf 7895909108658213191704)) (node (node (lf 11342766245) (lf 141301337702426) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 1107983372787269652) (lf 114912858267791) (lf 114912858267791)) (lf 68727329235005) (lf 6862999530218191224862))) (node (node (node (lf 42333143965709) (lf 9371909859828724056118) (lf 42333143965709) (lf 42333143965709)) (node (lf 846777897163571364) (lf 630578716367486984) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076770979996205891734) (lf 1107976775717404698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227955)) (node (node (lf 30238650343447) (lf 725157614459142152) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 76973196132364) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 945846089889234980) (lf 14966972575) (lf 14966972575)) (lf 3506553)) (node (node (lf 86441664234464075638292494) (lf 88520216494094) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117661570236615) (lf 747675608435441678) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727329169461) (lf 107759522381892) (lf 68727329169461) (lf 68727329169461)) (lf 9371864807339775852568)) (node (node (lf 59926403915789) (lf 141298250907684) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 7382859796) (lf 14027448521) (lf 14027448521)) (lf 140754602934462) (lf 7600977379558972555294)))) (node (node (node (node (lf 10134610055) (lf 9372026945722454507560) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 97867340283954) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 9076536757075279380502) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 5301854223) (lf 9372026963314640552008) (lf 5301854223) (lf 5301854223)) (node (lf 135802505322675) (lf 738665113867026440) (lf 135802505322675) (lf 135802505322675)) (node (lf 67626206978123) (lf 108858899480602) (lf 67626206978123) (lf 67626206978123)) (lf 3293511)) (node (node (lf 7896026202252887867526) (lf 1157503178955145228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325175) (lf 882782497745174540) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 891803992932794406) (lf 1777873) (lf 1777873)) (lf 7822104113566684741648)) (node (node (lf 99517413531813) (lf 88520752578582) (lf 99517413531813) (lf 99517413531813)) (node (lf 7969930299079227113608) (lf 90162369609748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905775308983) (lf 1108000964973789266) (lf 136905775308983) (lf 136905775308983)) (lf 7379481341585722294300))) (node (node (node (lf 92918464454791) (lf 9298077843139431333934) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653521) (lf 108862456561734) (lf 11879653521) (lf 11879653521)) (node (lf 9003002018649834406084) (lf 82470620446742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424537)) (node (node (lf 927837191354310790) (lf 9150548944137946316878) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639541) (lf 74774978576392) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 134148606820378) (lf 8389369941) (lf 8389369941)) (lf 3391829)) (node (node (lf 50029859676187) (lf 141296640294924) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 78070291791886) (lf 2105533) (lf 2105533)) (node (lf 16644964552) (lf 882803390882021426) (lf 16644964552) (lf 16644964552)) (lf 8043618164838932889616)) (node (node (lf 95668787273862) (lf 88520753365014) (lf 95668787273862) (lf 95668787273862)) (node (lf 120960037978252) (lf 91264431472660) (lf 120960037978252) (lf 120960037978252)) (lf 16712114361) (lf 8043744272225569259548))) (node (node (node (lf 7379454317793767399558) (lf 9372080995515052818484) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 29140480991253) (lf 1157560358258262098) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631495) (lf 90167335747610) (lf 122609976631495) (lf 122609976631495)) (lf 3227943)) (node (node (lf 14161207443) (lf 9372081014206750490710) (lf 14161207443) (lf 14161207443)) (node (lf 12685107379) (lf 1098955282677137420) (lf 12685107379) (lf 12685107379)) (node (lf 8523604059) (lf 882795695105933348) (lf 8523604059) (lf 8523604059)) (lf 3506545)) (node (node (lf 120958896832669) (lf 1157522970298957838) (lf 120958896832669) (lf 120958896832669)) (node (lf 112163609419908) (lf 78072573542414) (lf 112163609419908) (lf 112163609419908)) (node (lf 1648386740299874350) (lf 1107983372787744818) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7379409281792660979736)) (node (node (lf 97318121808009) (lf 17247879194) (lf 97318121808009) (lf 97318121808009)) (node (lf 114363102445710) (lf 1098986069003108372) (lf 114363102445710) (lf 114363102445710)) (lf 140754468896956) (lf 9371765731446508404766))) (node (node (node (lf 95118293082253) (lf 9372080996614564446262) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 675614712641273864) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 97861501337626) (lf 5973401625) (lf 5973401625)) (lf 3391797)) (node (node (lf 1252047979033067543) (lf 88519813054472) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091061) (lf 738667309669056524) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 90168141643812) (lf 761945) (lf 761945)) (lf 3244411)) (node (node (lf 122606218043535) (lf 90170758299668) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 801718806245687310) (lf 1646665) (lf 1646665)) (node (lf 136905641074869) (lf 108858899513414) (lf 136905641074869) (lf 136905641074869)) (lf 6346391615862070296604)) (node (node (lf 12684992677) (lf 141298251022372) (lf 12684992677) (lf 12684992677)) (node (lf 16174948557) (lf 1108019656671526932) (lf 16174948557) (lf 16174948557)) (lf 1056889) (lf 8043708244528061857822))))))
set_option maxRecDepth 524288 in
private def p24845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1409a8e430657037400340898c06181c43e860910f6181443f808910ca152c3d487df069e180c304887b011221941f5860510fe152c261860710fa17e41a2833f0e7601c41d986ab0d5a184c30b86d70e12159c1958229045a177441188150ad615c4427819f04f91cee301808910ca21c4016852506960d2406d8e550e751f7e438802d0a4214941cf87df0c06182443d860510fe0224432854b0a360d2c1a28993027211043b78127136e037c439c467023d1f7e301860910f6181443f808910ca152c438802d0a260d2c1a48345067e0cdc011802706e6061470f89b710ee1f7c07c876e8f5321cc2b78e4b14c9022604487a914ca3924725c6070c0a1602724c5250a3638861aa83b88f53180c303887d0c0a21fc290851b0ad615bc43984bf86aa1112044c871005a180c304887b0c0a21fc29285210a36153473288231c921cec25f83c100e202243d48e5910e6392c7308e209c9721c401686030c0e21f4290834b068a12247254e218c0a180c43f82f3098e182443d83f3045e063c303887d0bf20d2c7104e598c0a180c43f82f3098e182443d83f3045e063c303887d0bf20d2c2b784811c4316cc37786f10c26185432486290d8e056c066850b02de024c71c87de897f180c304887b0c0a21fc2a688231cca21c4016860710fa17e4290851b06960d1419f834f06aa21cc2b78481097e16cc37786130d7e10bc09c876f01ce388272ac6030c1221ec302887f0a9624fc03b8e410f5121c6301860710fa182443d860510fe1494290851b06960d14438854d0a96208c4328e651cbe396c1e080710106022439d87a9031e08bc26382f31caa189c309864902b6057472c844108fa122443b876f082a397470381349ccb180c303887d0a420d2c1a282c51cce392a72fc6030c0e21f4439860510fe15bc72f8581122d391672282089cbf180c303887d10e61204302887f0ade17e42d986f10c2a18a4304887b10e2152c432854d1046149428d8e5f1caa0e6c1e04e5580e2020c39d818f1ca921c6301860710fa182443d860510fe17e448883950736397c43886d90c2a1bc47338e6510e615bc24085b29ccb180c303887d1222399c1ca839b0c1221ec72f88710db218543338a331cca12243b78055102a14d40e84e6785860b1440a80550edd399648883950736180c304887b1cbe21c436c86150de2181c43e85f90a42146c731c5b31cc315ac22248718c06182443d85f90a4a146c289856707d60f9c1f9886510e21cec1e080d307c5397e116822f102a014c39d4e5d8a420d2c1a281389cb7180c304887b0c0a21fc1aa88650a960e6c4884e598c06181c43e860910f6181443f85f90a4a148428d834b067e11140af856b0f5216cc727814f0de215342a586151046219431483c101061cec72bc22f1cab0fcc0684e538956292a728c22f07e6159a710ce210f51393e17984c70b6617743778e4d8e0e1c12725c1390edd3926292834b0692020c06d4e478c361912026c04d000d39160cf85409c8714841a58345026a006409c4e418a360d2c19f81629bf70cfc19b82e28df729241e58a708cb700ec30fc65b0df6187a332c6651bf60daa71fc46706f938f6252840e9c7708e40cf81e89c5f0ff47174e39866e144c0c14e378a1617bc38786c29c6b0bf4719c19302bd38c637885b09c5f0d541cf49818d320daa1c5c4eb13020e2a49bc935126e0d324c0c4c909960d8a4bfc98112fe0d32716c68b065938ae0eb8ae887170fdc294838b07b938a61b880069c4f07641594bc785062f1a712c61b0d9d388e30a86f09c4302240b046cb8e0e1afa357c6190d96142a338c4c30aa207ec1d986710d9a1aba387c7110e1d18d637e863493ff33dc2538cf0925f08e417d819f125b24bc496834c93fb27f44ff834c9c3f065470b852106991a0629e85808c970574133864b0de61a0270ec19f05f609e2680c2fb04720d3267fcd010a5633fa70dc4111bd737ac31a4e198a5633a270bc195026d00ae01580068cbb37ac32e4e158d4e1ada6f7c44f1bde0daa342c7110d09384e38386489c231c1c36b4e0f8d6e1bfe37286fe9c1b0e341bb4e0b8402022a704c6610c6f1b5431b4e078a4a146c00c8007001a381600483c09c0712a46f94e0186920cfc0098011041137fe360869e8c2318443324dfd8cca0db46fdc6110d41182e30581b49bf31824303853f0a820dfc0e28369036237de34f86c10cc537d66f6836c9be711346f8c36d1bdf10446f6c6991bd71bf435a46a78dca1a9a6f4c285049918c637d863090d7156c2ab886a9bcf0a142268dde9bcb092c6ee840e8d771b0435d46b98daa1ae26f1c38d0a7d37860e281b29bbf10441268ddd8d761b0433d4ddb841e06d26ecc2851b95375e00880069bab181c3018345066e16842d184690555374e0d9860b8cba182c33a824c9ba303a44cc4dcf8a42146c00984449b9b092433a860b0cba06ca6e5c2831379196637d86589b93181c3028345067e09dc2c14dc784ba092a33cc6d50cf1371602080d8919f16444674dc38c0e181413885829b83008c0034dbf8c0e180c23285a0945b14b45164dbd81ba36ee00f80069b73005c0034db78c12181c1a483450a5a14bc4f68db58a7e15041cd81e89b671bf434c4db18b420a942394daf8a9e15444704dad86d60dfc29f4dab8dfa19726d4c3cb06d9) (q (ReplayFast.packedGroup 6 0x38a47374267845600bc30186070c12239c1628489031a17e431f86670de204b407a8267039e16c40d6858b1ce1099e00280010c12180c289834b066e38a401188cd11f2061404c880c83f3180c304874b103e08ac72f877b005e181c47382c50912063403885f9002e006400e801b03f2034431486150c7e1bc4133812c83f3180c30485251cd9053630186090e9605340fc83e907e2233444f8001000a38a4292851307b5053630186070c12239c72f877b058a12240c685f9044208ac113884b103e20dc0dc814d025e23ec3218019003a18644bd86f704cf39c42c585b083f3180c304874b0002181c4738e5f0ef60b1424480710c0a23a4290851b06920d14739802d006200bc44f881f1cf207a40a68837011a07e42b5856f097e235a0fcc6050c06182447482f10332181c4738e5f0ef60b1424480710bf216cc37786130cde07e20a6c02d068a0d243018609005e207c73c81e90332181c47382c50912181447485f91cee38ec42e8571029a099a73cc6090c06144c1a58337004200940dc894f030a212c04b880c9cef1814301860911d2146c1a5833f05e639d60af87c89ce7063409780d10c7e1bcc3144e718c12180c2908513068a0cdc23c82b311ba03ec04443758956238a1b9c6090c0614941a5834906ea00741b988cd01b2227c3a58031013223e2737c6030c1214941a4834b01b21d2c736c51307d20f744664e5f9c86395472f8e698c12180c30388e7020639ac083810501ba20343e488dd011216942c889e3027a37ec44d4e5f800e14841a58345001204e272ac34b068a148409a4e4f8dee38463668642946b245c1c08a3482bb0bcc0ae4dd18c7e1bcc3634dcb8c2e18aa388c7110c9d15ce302860314ca181c475857311b127de097887702b9264e2cc89118cea1b8e37e86e291df181c30286030b42168c2c1844704fe0974476c40d1bba092245bc6070c06168a43dc6070c060d1419b82ab055a11bc2d045518c121814301855110f623a2459c53513ed22a651b83a914a5221e2c888dc90fb181c302860311d6164446f487b8a9e20e242ac84d0ab223422a8c6090c061542415c349068a0cfc19b801b004a387a40eca271b96284a3fec6090c0e151a2a8c54b0aa220da3bbc6090c0e1494290839f0a7d19fe128827682e715c46e8414d8b6619fc38386ee80f7182430188b30c0a22e42a4807b144205344fb860302e6215412f899282e70d1419f827680f705344fb807b02e614d4519874787360d7a2ebc6090c0e07742a0417382e601ec19589110c060d241a2833f066e26dc70f8777024e264a0b9c82b0bae009401081728baf24440a689f70c060d241a2881c82e7182430188b30a4a0d241a580d90e8e08bc2fc83f30ace1b6c30b86c90d1e1b6430a86f112de23bc30388b70c0a22e42898345067e0cdc4db8e1f030a1ddc3fe8489058a05d40b985b30a16175c196482b8c06144c1a583370032005c4db896f030a1ff40b389da903b07a450681c710391eee3018e410f761824459860511720cfc1a4814d041220ac2a68841927e264c0a789da80f7053430186051172182445986070a360d2c1a4833f00f62104104882b0a9a24fc48881630f7601d43a38045008e151a420c07b029a181c30188b70c0a22e430488b30bf214841a5834500e2002443e891111da04e42a6877710561224162807d0b661d1c37c822f07e60344325c61b0c5d01ee0a686070c0622dc30288b90c1222cc2fc852106960d1419f802d0c9604e43bb8489058a21043a3807d00f620ac3dd854d1326393c072856b10f521063038603116e0d2c1a2802d0a42192c09c8777058a12240c6801100e2181445c8609116608bc1f988a9105602143dd82f310822154114857101ca2662420c33f029a180c30388b70bf20d1413e856b0b661bc40f681ef0c2a2104443868d060a0cb2454c5f90a9a07ec29a8a328c9700b41a4814d0c06181445c86091166149428d834b067e082406d882b0e8e153449f80751cbd05360a6800f0c96069c100814c8c97181c304864b0a7d08a630386050b0507ee114854d05e207ec2b38e110cdd192e301864b00a639a43a3464b829a003c3018607116e181445c860911661494290851b06960d241a2833f0c9615ac2b8856f10aa22a40cf882b0a9a244409c844304f6264c3bb80e1024e023400389b7003e0362325c14d001e01c40cc86070c0622dc30288b90a420d2c1a28e6b0f76023c26382f3033e215415f864b01ca3952325c18b0c9539ae1a5851b067e057a734c0c1029a003c100808c9ccf17e4732c6ef0b653986292834b0692014c06d414d8c06146c1a5833f1cb6053472fc1630f75396e30486070a81395609c8776829b180c72a88550c0a22e430488b30a4a0d2c1a4819f0342079c41580db029a1d1a72cc6090c0e075c2a04e558c0e180c45b8605117209742b88e550b06299272ac6030c0a22e4304854911653926142808890fb181c30188b70c0a22e41a2833f0ad615c443dc27d10a921de32487070c7921c630b86da909f0d2419f80070346208e0048208829b05340fa854d00ea024449f48158c12181c2a080550a7d1f7e304860713f6079c2a347a98b660e1c37a86dd0d451e8e07480e70f451cee00780068daf066413e46ad81be001a261c1e7034d02263048607011214fa1d9c5210696) (ReplayFast.packedGroup 6 0x10c290851b0c1b11042aec0e1000d13f636e866887bb06344fb430f814a0d1419f8e5904ed0a3630186070c12239c2908513137a11d4443421f8c0e181421c858082231bcc31f40c98c06182472f877b068a0cfc0078011019208a413b86030c0e18244738e5f0ef6003c00880c90ad60b1424485f91cb616cc37886150d1a1bb430e86830452032c40680a5035a0914088808901ee0c3414640c98c0a180c30488e90c0e239c290851b068a0cfc06440cb8086180c30480cb05e2001c008800f1cbe1dec30288e90c0e239c290851b068a0cfc10f80c885e3144c1a5833701ba060210fc229019615ac02186030c0e18244738e5f0ef60b1424486050bf2148428d851306960cdc00180090022396c2d985810eee1bc422086150d1a044443981808223029430186070c12239c72f877b058a063430288e90bf2093c0db889b10960ba4182832d0442087c3a5807d106d032e02186090c061814474860711ce0d1419f833701960444157810f000e003c13b885d0ae208a44fd899904be2892147ca351489044619b85130696032c05282a90301032e04480430c06181c30488e71cbe1dec1628489031a01c430288e90a360d2c1a2833f0196001c007800904ee21742b8811101ea057c133c7c9098e03940ae8877025505ce346832c822308a44dd8917024e2662065c6030c0e1824473851306960cdc065859111ba04440c040cb8a260d2c19b818101ea02940d686030c0e18244738e5f0ef60b1424485f9067e0cdc0b9856b0b5e1bb430e8683051e0c0c171889a814b010c30486030c0e239c06580a5000e0374133880d021e044404488dd0b4a16444f18a271bf629d416d889a84cf180c30480a50196010c0038e5f0ef605cc2b5860711ce0b1424485f904ce184c73242678c0a180c30488e9067e02940658043000e146c1a5815f0f920bcc2638e5f0ef6037c0c680710a2619240ad813f0962238a0b9c6050c061824474860711ce148428d834b068a0cfc06e80df04f6110c0af885d11ae1e8c2b88998814b032c02186030c12397c3bd851306960d1419f8337014a001c13382f1061605cc13d430b8c12181c30286030a42144c1a283371b860aac2c0808901f6237420a88b708e90bc630486070c0a180c42e85830c0a180c30488e90c0e239c2b8851b06960cfc17842678c06182472f877b014a010c06580070c0a23a430388e70a360d2c19f81f910ba15c413382f185e22662133ce5f014a180c304877b0086032c003822903f31824301851306960d1419f833704ee05ce1288089030203dc406414d868a0cfc13e40cb8c12181c1a48345001e00240f485408193111413e88d702e62172052c0a50c12181c6f189b3136e149428d89ad07720ea403d40a58086180c303860911ce397c3bd82c50912063430288e90bf2148428d8345067e02940168009025a001c32186190dee16cc2b5856f0ae2235c42e84430167038413d40a5866e02941a4821d016502964d389af0192082c06580a5001e08040d389b9038a06c432f860d0da61572065c0930086180c303860911ce397c3bd82c509120634038802d0012034c096874b00ae016431f81c506fe18540d886290cc6032c30783e90d3e0da2064c6030c12212c05980930c06181c30488e71cbe1dec1628489031a01c401680d3025a1d2c31f82210c2a18a406440b3934e010c3018607068a0cdc052800f0402001c0d581f304a60aac4d480890b463762052c8fd134e18243018349068a07a44d281c7103d010e3018609008602bc011801f0152233405289af13720f2c4d940a58c0618240218e5f0ef602bc052880d0152233427280a710960c3c0118021003e024c30388e7058a12240c680710c0a23a42fc851b06960d1419f83371ce203dc2c580890b620aac37686ef0c3a184c327864902f2057c3e484c7027a057444d80e5049e2172057c6070c1214941a5834901b2010401f85468087180c3048349066e1d2c0fc80af005a005c00c801d0036010c44f83f10166087442540b38c061824289833706960614406860711ce397c3bd82c50912063403885f90442025c06889510c5239c430a858b1c6102be05780b18c12181c29f40af83f2053430186090e96397c3bd851b06960d1419f83dd0126007c01080b1119a0fa4133884b015e20340598227106e38ec42e82f181ca39d2059c6030c0e18244738e5f0ef60b14244818d00e217e41a28337019a18a41788615061a02ca133c6030c0e18244738e5f0ef60b14244818d00e217e41a283370442033431482f10c2a0c2c059c6f1011216c42c582b281630f74010809303f2180c3048e5f0ef61d2c133814d0c0e239c1628489031a01c430288e90bf2148405880b3101a212c187822105e2033406484fd07da049c03d817b1c5e193c46b861d0ade1bb42d942f18c06181c30488e7058a12240c6860511d217e41a286290c56185430b86f10d1e16cc196857105e2217471d883687bb180c3048e5f0ef61d2c13385250a260f740fc86030c121d2c46683731096026c4b88967097f0f2c4b5437386920cdc0dcc1b90439099e00280010c12180c303851306960cdc0138023030a20341b9853f11ba38a407c88cd013225420fcc6030c121d2c00280011cbe1dec0c68071103e00bc11581f90ffa099c30a862901a203241f48093119a))) (q (ReplayFast.packedGroup 6 0x146c28984b2857f14d449642bb86aa0f020fcc61b0cad03160a1813d1015010e1c6836080831824301851b06960cfc021804102c61f22020c0430c061824292834b06920d1419f8337018a03d402080db1c3e1d2c3bd830f00f601dc47a8127124505662a8893e82070d2419f819f0411010602185250a360afc020818b0c0a180c30488e9098e0bcc01682bb03f2056c081877b0c0e239c24482c502b2039442e80c501ea010c292834b06920cfc03b80790e9620dc06b80170412002c0cf80070616032e10b81be8083062c30286030c1223a426382f3005a032c46b82bb03f2056c081877b0c0e239c24482c502b2039442e85210a360d1419f8443088a09ec00680e1061e01ec020835e861f146c0218525077907e602185250a3607e415fc3bd0f7507e630286030c1223a426382f3005a032c46b82bb02061dec30388e709120b140ac85210a3607e42b5844301ca21741a2833f04f60384222800d00860e941af82bf008224fa15fc2bb00860afa0fcc6490c261bbc301860902061dec30388e709120b140fc42bf93a60eb449541598316056215dc0c501ea1824301851b0a260d2c19b82ba8197031407a86030c12146c289834b066e032c15dc181101a04fc25988e28197180c303860911ce181447480c501ea0bcc263852106960d14065848103160b140738159825e21dc0ac410d8a42146c1ac84408217093c1714103818a03d472a40cb826a1dea063c41308810316021851b0a4a0ef406280430c12180c1a4833f00f6082441b855100f224fa062c0cb018e031430986bf0c0a180c30488e9098e010c30388e70a4a148428d834b068a042c1e0834f06aa235c2b78481085e039c3bd81350206381a085c0cb018e002c06286130a42146c03d810b021a0aec020844101be25ec0a789a0857704340628613018e042c00580430a42146c493801904cf1ab422040418c12180c03b8040821b031c1cd80ca80831d2c0208006821701ec00587050c0a180c30488e905e6131c30388e70bf2235c2b784810bba042c35f8649098e062c0ae83af085d042e304860301ce1dec7218103000d04262a8807a82070d2c1a285211cd204d2065c0c703ce1ff2063c6090c06031430980cb11ae192408180c70c0618241a583450a4204e43bd80e510ba14941a4804301b61d2c44f87fd0212067c03a88368207180c304852506920d2c02180db0e96181447484c70316146c0ae80770f760f041aa889f0c06182429283490696010c06d874b0a420d1409c88fb00621dea065c6030c1214941a4834b0086036c3a586bf0c92181447484c70316181c473851b0ade1204081815d085e01dc1a780ca82071824301852106960d1407381028213180c304852506920d2c02180db0e9614841a288f50062040e09c877a818f180c304852506920d2c02180db0e96031430986ab0c92181447482f3098e062c28d8513018e0d3c1aa807b00ee0fb40ad83b1129612cc1ba40c79cb2180c304852506920d2c02180db0e96148428d839f018e01dc065c3c10f75031e290851b06960d1449380270272110422280df08ce370c43d811e818b1814301860911d20bcc0c580430c0e239c2fc85250a42146c1a583490c7a1bbc062885d018e1dec24482c5025a04ac01680e701b6235c3a5802f0062207c44f80cb0332067c41b80751cc6089c1a7835500f60fb433840cb8bf20d1419f8108818f14841a58345026a010c30186070c1214941a58349018e1d2c06d804f00a2151a063c6030c0e182447380c711ba032c1618103103d032e3018609018a217406388dd0c0618242fc86ef0c0e239c23e852106960d1419f81390196002c084c27d0ad616ca065ce43068a180c303860911ce11f42fc833f000e0ecc065827b0ad616ba081c34b068a148409c8e430c06181c30488e708fa1b1430288e9098e062c2fc80550092227c1f8850b09c620340818006818f180c304868b0c0a23a4179818b0c0e239c2fc8109020e0434085880d01120aec186832d0c061824303852106960d1409c80c704ce1d2c027854684cf1824301822b103e012400340c78c12180c02880550e9608ac40f40c58d16194431e86050c06182447482f30316010c30388e70bf214941a58349057e03243bd826709f611f424288dd113e3954084810d101a0224186832d02f6024c06b874b018e18243018521068a0ca411580c5103e05ec02a880d0212385a063c6030c12181c4738267090a227c23e88dd09f618f4064877b057e1a2c328860511d20bcc0c580430bf2249c084810d101a0224186832d02f608ac063881f00aa23d2133c6030c12181c47382bf0c0a23a42b88e6683f317e42d940cb8c06181c30488e7020e041446e85910111032615f818b0912039409540438c0a180c30488e90c0e239c0388e5f0ef6063424482c503f221740218e6b04cd010e30286030c1223a430388e703f221742b880cb101a397c3bd82c5091201c42fc8345066e03d407b808900860abc2c585af0dde184c32480a51cd61f22052c18d098e03940ae40438c12180c72f877b0196203407c88dd01ea032405280430a42144c146855d08e90a3630386030546168a0fcc0a5068a0cfc72c827d014a396418786030c0e182472f877b0c0a1604307821f0c2a037412881f9011222dc14646158192010c003460f8192) (q (ReplayFast.packedGroup 6 0x2362051c6030c0a39543be88a1005a1824303854703ce028c30286030c0e23ac1628045008217e4290851b068a0cfc13e885f015216444cc834f01d2026a051c6030c0a39543be8513066e0d2c0c2880f114200b402287df134a028c4ac40a98c0a180c289833706960614407826512f6253c051c17503121814301860711d6121402083ef008a17e4290851b0a260b1407c88df08f2162c2d886f10dea1bdc37986dd0d9a1b1c35186430a160e1c097842b069e026e22288d8809718143018513066e012c00d801d0a4a0d24057874d01330f8c10e809880971814301804b11420d2c29285210a260d241a2833701b21d3404d8029004e04dc0c2877d101e00c447c8097043a213204dc6030c0a14941a4834b01b21d3402586090c0e144c19b854707c606e404cc6050c062344020884d0ab2026a025c5250a2602a4301860501461d341a4833711a2012c04c8025043a026e302860311a2213404d89708133181430188d10096028c3a6834b0a260cdc0c2880f013225c2064c6cd0c59028e1a5852506923712025c6050c06010430385210a260d2419b8559109a087441581bb004a00a43be887f0b46183a022c6050c06181c47580410bf215ac0228e430efa063416284890b661bc437986290db2012c03880a3015e1d3411783f30aca0344018802f1142208406488d106e603ea064c5250a2602a61b883e28147012c03886050c06181c475856b008a390c3be82c50bf212242d986f10de61b64314818d0082024c042874d014e02a442688d104460f9c2ac8564810b08bc1f980cc80971814301860711d615ac0228e430efa0b142fc84890b661bc43798629031a01041a585210a360d1419f81630f96012c3a6822f07e6021405180930046008406680cf00ea01dc018802f107222e445088211c7638bc2c440a38082180c302804500961d3411785f90c0e23ac2b58e430efa0b1424485b30de21bcc36c83f30aca14942898349066e028c0648027004a0f8c10e885481f7156442640c98192030c4a7812712a103264918127124d028e3018605008a012c3a6808500820fcc19f851b0696058c3e5860711d615ac721877d058a17e424485b30dee1b3432186f10de61b1c0c68513066e23e447a88fb025a055c07a850b030a05d44074085808208bc2fc86050c06181c475856b008a390c3be82c5091216cc37886f307e618a40c6834b0a4a144c1a48337005a007400d8019002e033c0c283e3043a203c46880a31099012e1a585250692036c00b80d6808b15ac30286030c0e23ac30485f90696146c19f8085008a02c402581630f9603ec3be82c5091216cc37886f30c52032473085408193062c01680410c0a180c1a4833f0e9a015c11783f303ce032207dc8150109012e04286050c06012c40a877c809701c4042802d0ad61814301860711d601042fc818d058a12242d986f10de618a40258e570e99012e3038085016218240298540808b0214016856b0c0a180c30388eb008218242fc834b0a360cfc00180090452058c3e5818b009622842a383ef090a0124022877d0e9a0b1411785b30de21bcc31480d100ea213c41c404b8c0a180c19f851b069600240b187cb0316002c016856b0c0e23ac02085f90692012c023877d0e9a0b14244822f07e616cc37886f30c5203260688075041220e2042c56b0c0a180c30388eb0bf20d2c29285210a360d241a2833f02721df4058808501ea0dd40648229073e0c3c72d80fb0006003c13b81e90542160408f8467088103ee30186050efa0d2c290851b067e057c3e580e704ce2362064c6050c06181c475834b068a148409c877d09120b142b585f90b661bdc3668643031a021407a812d01621bc437986c70dde1c1c35585250a360d2419f834f043e03ec1aa88b9021a058c06d87cb0e9a0324017807710be20840818158821b01041f586050c0617e41a5851b0a260cfc038815f0f96131428583b1095e239425084a313ad03ee30286030bf215ac1a583450a4204e43be860711d6021407a83750a360cfc46c80e7010f057c3e54085816214942908551010a0e7c1ac8e4a810b154405886050c06181c475856b06960d1429081390efa0b142fc84890b661bc4379868d0d8e06340208349067e0c3c72d800f045209dc0f4828d0b02043404380fb10fe093c0db889d109a088c182832d05ce0b943e580851071021e02086050c0617e41b7841311a223941f384dd0a1612f425c87cb010e22e22a8c0b10c0a181c290851b0c2a0e342a885810882105400345518c2a02c41c686030c0a0d2c1a2852102721df4303851b0aa218342c0461581621814301860706960d1429081390efa1494289839f043e11cc30a85830c2e03ec43f8251000d185e30386030b411856290851308e6184e30386030aa316843028603068a0cdc2a8460f88f203ea2d7c3af078222e22d2c2c3058a208402a877c8b230fbc24287a88aa30abc2a8456f8b4a03ea2a8c0fb10fd138e233811a82b3056403d4481801a0e3c1af40fb8c0a180c43e80fb11bd0fb6477841f0b010dd60c682c5091204ac72785b286531c2c366864c81f703ec4de40c5818a1f1c3d881490f2d031606287f3027e2262187c30b0a360cfc1a581610c0614941de807b061e15444ed884114d6293c25587c6861f181c3028583067e18241a48e448617) (ReplayFast.packedGroup 6 0xd1428d85210696180c302804501020154027877d088a01fc02588d902c61f2c075885f04fa09ec00583b2809f013c025c04b00aa005c040804501222664003800b015d013e04080450c0a180c1a585210a360cfc222807f009d015604080450c0a180c30388eb06961494290851b06920cfc03f80db0e9a063c04380f51cba1df4162848900aa1bcc31f812b088a013e0b1804e810f180c302852506920d2c03f80db0e9a063c040860711d617e42908345026e1df4162848900aa1bcc378863f0b66021c45080311212028c09740878c0e18242a086030c0a14941a5807f01020d1429081370efa0e7c02580230c0e23ac2fc8489058a015437986f10b6602a404380b08153008c29283490696036c2898345066e07a410b8181016d026e10481f2810f011430286030c0e23ac0d08dcf0151015630186050a4a0d241a5807f01b61d340408041031e012c049862900aa021203fc07f00961814301834b0a360cfc0598017000e026c04340b38c0a180c02285210102146c22288d900fe012c1a58525068a04e43be8e6b0f96026c0738007130e23ec011839f13160e04450407f81020024007807e8163001c72087cb0137020402286050c06148428d8345067e111446c809101d6039c42f877d076609ea048c6050c06011429080810a36111446c860711d60d1419f8999130e15d4212885f0166263a040c081008a1814301860711d60d2c29285210a360d241a2833f001a0044009816301b609f409c87cb0e9a217c3be80e5133223ec2ba803111b20d6445040818102001c301860506960d14025801f0a42005c09b877d0042016c3048607066e024413f82b30a8214fc30b81c506fe111c04d80b10132269c0938904816326bc093890c8137260c4c580998cca06ca048c6030c0a0d2c1a2804b003e148400b81370efa016c303887f0ade181c30185210a26168c23c40818122011430286030c0e23ac1a58521068a0cfc0588999073604e43be808111b215d442f827b04a20374178887f12f603dc40740918c0a180c1a58521068a02c41cd81390efa020446c80e71cd61f2a040c0450a42146c22180e1082a037c309404f91b2039c3e5404b8096013c0588395071a01fe02286050c060d2c290851b068a0cfc13e8139015e111442f877d133203a446c405b871a02c202ac0710c0a180c292851b1c820f043e580771171014616181d08097013c30286030c0e18241a585250692012c3a680d9072a14fa025c04f00a20e54028800b0182012c0f3805a80a3013c02580450c0a180c30388eb0a42146c1a2833f00a201c40078055114201fc4cc838d088a261c46c84250aea263c040885e80ff1814301807100aa22841a583450a4204e43be804f008a146c73587cb01ce23641c6844480ab180c302834b068a148409c877d008a181c47580410062024448b80a311f50146301860506960d1429081390efa0664022851b067e058c03f87cb01ce039446c885f088a014403a8839033e396a028c34f0c0a180c30388eb00820d1419b88f5012200bc450882106aa24bc0ac404f80960114302860306961494290851b06920d1419f804f01b21d3402a80510272058c3be87cb00fe039c07288d910be110c040c55d04f5014602a86030c0a14941a4834b009e03643a685210a360d1419f813902c61df43e580810026014403fc92311f6030c4a740558c0a180c73587cb00e214941a4834b009e03643a6860711d60104290834502721df403f8081069e02444508099005e208402a894f131603ec4cb4099809e23e448680fb1229024624483f3045e063c01880d1070e18bc34a86a48103180c302834b068a148409c877d008a149428d839f088a228446c803101ce23ea03fc0450c0a180c29285210022003c1cf80af051e228202ac0450c0a180c1a2833f0f96039c07288d910be0d5413e819f0121014602286050c060d2c28d8345067e058c13e87cb01ca217a027c6050c06181c475804f0b4a013c081839b021a180c30280510e9a063c016807f0d9a18b406780d101321b8434a866d0db61b7437a860711d617e4040882100aa079c3be8489015e16ca04cc0710082181430185f90a4a146c2b2856701f616bc5154081839e06b404c407f8c061814028874d009e040c016860711d619ac04c81ad03ba208416181ce80a3013c1cd8103005a011430286030c0e23ac1a585250692035c029805100e220843be82c3031a1224040809b11b205d441c807f0f96039c096812f05da190c42f86cd029a19ac0cc81d082eb180c30288b9008a01042a7857281370114290851b0889020630286030c0e23ac2448071008a148428d8083010220e43e582ef013604b607384c107b9043601680450c0a180c30388eb00820d2c29285210a360d24282850107e60fac3a688b901ae014c0288083010201c4410877d10721f2c16182ef07ba039c04d410380821814301822d045e2084029874c81f7181430185250a260f4c1f188d08147011430286030a42146c1a7842d0135013e301860501461df430386090a8e0774027874d013314942898349066e0262051c0a301ea1814301860711d62284242804107de00b430485f9031a0b1409686430c8a1b3434a86f70d4a16cc1c3834f0a8e079c057c0450c0a180c30388eb0a42146c1a2833f04fa1114054c85f0aea)))) (q (q (ReplayFast.packedGroup 6 0x37c114404d8c0614942898349066e01345218a49148e281416185e705e20f6c4b3821d079e083c423404d8a36144c2598079039e0cdc1a282ad0c0e18242a0853f0a4a144c1ed810f0a420d2419f80fb05ca0f3c04481b904ce07bc06f804d03d20e7c10f801304f606aa07dc337068a01e415685250a260f6c0878521067e07dc08b80df02b211e41b982e3037501e628d851309660bc408780e10c0e18242a081c50a7e0dfc292851307b6180c20e844700f209fc04c8a13142e283c50389c512ba105407d407985e2144c19b834b021e060c29080e1083a11e420d8349043a181c30485410a7e14941ed851b068a0cfc12d825703de01340f48e2f0342057c0478103026e04b403c8551142504b652a89e7025a252a178c10f01c2146c2898229896607de30386090a8214fc08785250a42144c20e841b08f2007c026800706b20e7a044c605011221bc2e18868839f0cdc1a282ad039d06ee1b883cb14aa281c14281f682b30cdc19f8a29143a0f2c1ee4117866e0d1415683e682270dfc1b5410f822612140878a49147a28ec2528a491436181c30185a10b46111c13f8ddf05b6273a089c375021f182430386030a42144c29f854106fe071408784850b42168c223847304fe0aa46fd81130132285a089c4850376159a087c10f02b20c141d8410f8a4a144c1ed86070c12150429f86030a42043c2d085a308e604540898117009a02e4003839f00223982087c5250a260f6c30386090a8214fc1a2833702b2175c10b802107d612e43bb80bb1cc2375c178810e82b3148428984710a4a0f6c1d9822902b1159e304860714b629442528617088e104435a86fd0d3236b21d8c3b108572954035897887630ec4251851b0a2612b429283e3067e0cdc1eec2e303710c161d8830502b10ec628d8513095a14842388a6f085625c21abc5250a4201341ab41cf942e28a453a8285039d08a61d883dd0ace0f2c114456794a6113452542298a4a144c1ed82291bf113764af806b143912e610b8021017d121630386030a42144c26e41598a4a144c1ed8a550df6144c28d84af0a4211c452a8a61090a05644f343718972181c3018370821f043c157456594a612fe035897489470f3c25f404981c20d2c290851b0a260d1419b84b3083a11e401282a107d607040c181190092001a248c3d31be10ec628d8513095a14842388491140e0f2c1d843eb842e00840e143058a42144c238834b0a4a0f6c1ee8305004a0a8406e81c30246085c71c43dd8a36144c256860307620f2c52983eb0bce236a0e7c08914e2182430385250a260f6c52a886b0df6128a0ddc51b0a2612b429283db03720f2c50e851b0a2612b430183eb13a60f7416d8555113106e60dc81cf0c0a180c0dd45598d821aa41d145518a36144c259852507b6278c4ba8a53079e083c2558844809b0064026435786ae0e7a2a7cdb30ce91526254840e8a0b09fc22382228a03114c1b644dd9b62168a262c4a9082112e630386030972233c04444b98b1a164c43644a38446163443644a18daa1b9a1b8c371118508a6289851b0962148423886090c0e180c1058229090a0fac46388c5119616342ab8a6e845308a42508a70890b29242428a74892312445094415940a0f4c50743cf879e105452144a18a36144c25883b0892328142268a0a879f0f3c1e98a3a890b1134530442b8a26149404983e314e2290c528842b079a0ec2215ca43089a296a20ac3cd14a10fbe03e820887d70fac72989d687d712a425289d285cb0b944bc41f783ee073c302808903ee171443c43e7867e29c45078a6f14460a1417189df05b607da1eec6090c0a010447085c511250ece4ef806d14a10ec630286031182230c2e188ba86570cac1b641618dca1b4a0acc4a7117501e6301834b0a4a146c19f8161077a04dc08485e7079620b43de815900f201ea1c3c4a71be50dd65218a49148e29042f380450a9201020b1c5e70b9d04265298a4f0bce042209bc51b0a2612cc304860514c6294409b816300c10dce19b8345055a099c044860514ea29bc5098a2714a60f2c1b985c510dd0126024813885870cdc1a282ad148629245238a050586286a195c69b0bce0c3e37286d30abd0c16182832b148d0c16187830486e718241b942298c12180c114884286e7182c435808886e3219c2c788be865728f422889ae861f113422989b484cf099c4d3881d050e2802182ca5f089e26f2177c5cf1c1e1042172c337068a0ab44b8895d12ea257c161c5e71c910a3e37e898084cf2074142828b135109962f3855e8453230c2ab88bc844737f40da41f78c0a022443085c310c5073e2e485c7008906ee0dc88cb0b8a23220dcc6050c06222444685c3111505d6302807b110a170c441416392860eb4531414d904a1714419413793be12ac538412d949229ac1e683ad11461edc09f87f6821b0d241a2833f066e292453589fd079a0eb40fb88268207149428d83bd0a2612cc3048605123e25ac4aa897912de12ac1d6806081f712ac2f388ca80c322bc456854d1051017e030800100bd035e0c580e7058204ba059c23b01ad02c61fe84cb0a5102be300856481531814169857d0b81028e17985da812300343a340878a1a14441de4081891a13bc1fb852880ff007c05b4055858a12242858dd10255013e2488134809700641954045867e) (q (ReplayFast.packedGroup 6 0x106361804900b60cfc0308a33074e0eac1d986090c0e14fc1ca85410c060d241a281e9033202d453385e7008201140fd8201106902d603080491b7e29642128dc307da2882030c3b30a4a146c024805b07721824303853f072a0d241a285410d86144c21f85e70a4207a403088a9067e36fc25686c7094a08040ba40618766149428d804900b60ee421f85e70a2602d403084ad1b7e14b451b40b58a420ecc292851b0092016c1dc843f0bd617a430486070a7e1b0c30285f906920cdc24f84ab0b8622c445a85570ac6155441f88a5043a02d41b780930ff622ac0c4817908fa1a52290c04900b63964297852d13d910fe354807a82eb1824302843f105220cc2a5883080c3182403d806102ea22b40f58557107910fe0fa86090c0a36bc030442583321b0c52c84a50a36144c256804900b628cc29283b90c1218142908a65087e109445388d511a60eac1d3833f03f6080441746c98026069a1f6c6070c0a0fb2363ca59075228ba362c45305160262361c049149e016c51646c1912e04f43e241758c0a01ec45785c502e90186304860500c10cfe1a48345067e0cdc36083ad126e0ea4360ca33075624fa35fc2a102311ab601481c08d57059410580be8d5301042a5804485df179c17746a58036001a351c44706d51a7e014837a8d33080400781a68d27002c349469583f20c122cac5e70b291a4e0ea81a684470f0c111463b838a18ea348c0e108391a3e72682e48d1b02dc1f0468b803606fa344c4c909651a1e009835e8d070e4c1bd848f0a7d19f611b81ba8ce300a40e1415f8642057a337c49309160dda336c96112c614a211ac23501b519a60eb8623038206a4163831b055d199e1e78e4d1c591996143824c8caf060405f465585f608c41a6464f93ae27541a6464d850a0922324c52b164519162128bc48c870b4431fc497026918f611e81ba8c7709740d4463984e206a2319c45105160402317c44d06d518b626883bc8c5714ac6b9462587f20de2311c1d7037d188613882568c3b079413981a881671004059461b86fe111c1bd46198872178a30bc0e104b516be1cd85ae8c2b0b340c1461381c20962307c41b082e000c22382b582260d82158c2b506620ac2306c52b1839182e1c6835e8bef10e41b145f585aa060a2f1c5e3083517ce21c85ef8832178e00183628bc3076c0df429583b60a540e045df84ba09222eec3f90375176e28f84748bb314ac5b845d783b206fa2e9c4290819171e014858e8b830e6c1b045b387120de22d8c38d06f116be00683608b5b0fd41af45a5851606d22c9c635020116462968b688b1f0e341bd458d8a8614fc16a8589891e060a2bac52f198515ce206856f86fe15a620f83608acf0d7c1b1837f083e15961b585519bda10322a7c2c9055d142e20080d889bb0edc1b144bf8852098c47644a380260d8a242c013035510ae2a7836a871f0e3c00e8058882b0f341b64055831a01520fdc5fd03f5035e24180d6814717f4051415d831605721f3c2cf1a010f962ff85b287bf17fc2d843dd8bfe16b20adc18b02b5063e2fd85ee81a3063c06840cd831e0332097c18d025d04ae0c6812a879f17f42ec43b18bfa17721bac6cd0ca90dce343867c86e31a1c31d43678d8218e21abc6c10c650d2e360862280df1c1c037432d8dca1b42185c6fd0c410c16367850a85e31b2428542e58d8a142a161c6c30a150a36348832c80df18940374177831205da0bcc18902f1033e0c780ce82f706240bd40b3832e02ca027c195009d09e60098360810b063c04242678c023942130c0271c7d08a62498e2e843f0b3c71d41f7801e382a0e7c2cf1c39036e0cb80da81b3065c06c4185832206120c0c191030106ee30485688273065409c4133832a04ca09ac195026906e630285e28307181c2e0415f8322060a0acc6030bed04de30185f4825b180c2f941178c0a1782087c6050bbd0436379866682130cb42858e250d25040e2978d8a81f71a241964089865a1a543494079889a12946f8404d87ca14441ef404980f2292408780490c2e11a430285250a260d1419f83db009a396414689f1143637245208a4504f2022413085d312ce0f3c42b404d80f201240878dd5148214ac0268a4480f30124087861708d2149428983db00f239641468dc9011203ec251833f066e0c2c17181b9085503ee19f834504f2149428983db0c0a29c4511897113f2298c5368261079e174c42b40898696144c19b8181097101e630380490c06043c2d1827f0c2e111c3048dd50a7e15041bf81c5013228342958a11009b370c6db4049821e01340248a431492291c2f38045022e087c52285d31481012608786070c1214fc02681170112037c0128109088e150407d81b704fe0dfc0248079000e380408181f309460b641b386990dfa19d412684dc821310641ac800681f701340448025021e037c30386090a7e0dfc08b85d70a82144c292807907c639640e1820b03da001c1ab801101f604342238103094604241b3869b0dca1b4c13284be811301241a28337055e022208bc5d70eed04361a4833f041229544bc810d1295040e03c8a5100d625c207dc34b0a420d1409c811e8113144c292807907c6148423c808909460dc42b240898a2614941f18a6f12e20f3c1b84049809a01240874079809a043c28d8513068a0cdc1f582f1055e) (ReplayFast.packedGroup 6 0x1d5400a813b001e03ae29a89c081d314d429689f4807b00040018195032203a436e80150012241c09389ab023200bc007803d0a4614541a18197067a149c28e86db0a12286413b825f0fb2204404a81b7016e19b2074c0010006005400780090a6a00f204bc0b711ed00f61a181970322064c1a381951202049c01789a3023200f43c3879903d206dc05b80970f3d00f60ca81911202049c4d18119005e0d0c0cb834701ca00f440887d903d206dc05b883b012f025c4ab403d832a064408c8343067a0d1c13b8509049e07a440b87cf027a270200ac6dd0686065c0c88193067a0d1c19a89350dca005439787870dce1f3c49080e50a6a1f640d0892c802b1b7449a8343067a0d1c19a8015057e03a200ac9210dca1b742918343032e064c19e851d01d61ca439e8015007a039c07287390e821cdc222857f049e146c13b40eb8dba24d41a1833d068e0cd4075801501d303a40d746e7832e06540e2802f00be23ca372c1970322064c0ca871d0eaa1d7c0758014857f04f4494403d802a000413f803d055b07140e0403d8002000c0ca819104fe0464492803d002a075c36e893506860cf41a38335057d03ae04a891d0002127a01ec191032a1f3c07b8762802b24840cb8195007a017c47989310dba24d429183430a3a0cd400a86e70dda1bbc07582b30a8a16d437240eb8dde1bc401e8197032a017c47989310dba005437386ed126a000c000834303220cd408d80c70ee610b421380eb128a24f43b483b30559031e291851d018d1bc60ca81910ebe1dd409f89288ddf00f40cb819500be23cc49886dd002a1b9c37680030002148c0c8851d01ce039409389250236111c377802f10360264220846712711bbe2918343032e147419a87410e6e11042228469055b09c415646ed832e0654409876b005e1ce2373c6dd126a000c0008523032214740ca827f0232249414181271266095c13886e5888a25142168772807b24c400180010a2a0d0c0c8833d066a0654490803d04fe04644928283051624cc4a38257034209f42da861f82b2168a01ec1c50002065c0c881950dca1c743af803d0416025c05b891c807b1b7449a8343067a0d1c19a803d035f23cc00582be807b00f430f81ae8dcb071436e893500060004291834303220cf428e8347066a065407380e50a6a24b400581a111e6214c0938441124a046c2238467013224e2074c02d0dba000c00085230686065c0c881930a3a0d1c0ca87290eaa00bc3cc86e504161b9c13f81b703d224c40d081af12421e84331812701d237fc49287b302361104223846706d624e2373c19503261d540c887870006000408c87a501ee2492372c19303221e1c0cb8729000202dc37246dd800600041a181970322064c1a3819500260034008892111e61b7439487870eaa049c01789250f3204640f481b700fe1b96376879e8dbb1b940e286dc8dcb003400888f31242004c00180010686065c0c8833d068e0654372812701ca249408c86e704ee1cdc3ec881103d206dc03f883b0ddb025c48e46e78002000c0088925001a0d3c28486da8dcb0034008801300020d0c0cb8191068e065438e87630ebe07a404a849b12391b761a385270376150a36dc3430322064c19e8347066a1b6c0098011125a07a44798931038e1e643e7813b12511b6e1a1819103260cf41a38335126e280c483800f13d607a40e387990f9e04ec4e446d9859e0b1c0e046d5872a00741bc447b845e0fcc057447788f6143c23b46d38032048a137c1c30382095c12d831504660b3c13781fa8927124c245837a8da300a4367c4b5096613ac22f837c840f143428c83e0840b081410381fa8d9b00a410d80b7063a19c2349c44f081907560ea800b0036188c0d486930d8f070418d82c700811b0e26681168d7f075c16982cd0bd317a40d446a98932125413c469589d20cdc246848b04f11a3e04084ef04f2122c19b42f789d20bda345c4f302bd199e34783ce8cab06ac16781a683c7002c0f181a88c1308040078699059e06aa303c48b08f1181626883368c07069c17d81a88bf311bc08f45eb83ae069c2f4c00103810efe252841087770efc28c83ba8ac707fc0fb800f05fa06aa2abc4f502b114a6093803c8a4b1064344841c8a43077434542f7891a02c211cc2c9047106160268029063a13dc02683e1030a0fdc08a837a847308e417b81fa8a37075c2a245138042126a256c197032a006c00584ac8a1306440ca86be895b075402b449f832e064424dc217016d10fe0cb8193087e07dc4998065138d11f62278df0887f27a42978a1e86e304041b683710d410fbe11d83ee884b09c412a44138b3e18521f6c48b082611d21f3c4ff0a0e14242e283090ccd0ece06f846908310e9e18081168717126c16b81388487090c06d4135893604d2090c02708de0df208ec11d000a04821a6c4cb09a2106a1a4c1db052e0702020c0410ca902c602080b081030104040434580820e2a19fc04107cd0cde020852883f701041a641758d82202205ac13f0f5d01ee1ea817903f21ac2030c4e7062238da02dc78d01ee1d5a020c0410d8601b44f340498f721fe409e8882808b1dfc3ea81430fa5010602485250a36016c1dc83b300c228cc020807b0bce299c05a88b28083146c28984b30d86018402084ab13b50106024805b00c228cc0208e591165))) (q (q (ReplayFast.packedGroup 6 0x1474088805105820ae415e881910c2214429c859d112603141f984e7011206e40c1853d0d82162c44084c7090e0182044c1950ee2064c3d581910fd6061c2b5857f0afa223c36084c10906199a03ac09311e101460248129022201440ca877103261eac0cb873f03221fac0498187067a14741a3828d1c5a05cc0648e11011239340868881019e206401780d7111e01d40dc86c10a6e131c05181d1112606641f9854d01a220940388208819f0124094811100a2033a094c1910fd6064c188830d018a16744304111832601243d581910fd60cf428e82ed05e6214423d86c0819f06543b881930f56065c39f8187051a022429e88808113384406484870ad901d62b5857b0d82131c1e74051832e1cfc115822f103214e444940498126065c0c881870326033c024813d05ce1cc402884fb0a0e13fc241847f090e122440088030fea201c03a80a9018a04440948089045608bc3e8853b100904a60c882c10a7a1f42088c5230686064438a870d031e162c0c1856b0af60b72054c515066a166c09b40758322064c18183090fba167406240518322012409e81970e620b9c0678343030e064c19e80a90fa200bc11582c10222031417888050c020fcc09483030fba167440380751ce6034407286290fb6388c08683e500a215ac36b4075858208ac017819103260cf41a3807100ea053c022812f041219040cc84fd00a104a6160822b005e0a3415f80c907bd044606782c1032e064409e8731045600bc17381870a4e0d1c2fd8309057e0a340a780c901a20fcc0e740a98322012409e81970e62033c049818703260cf428e830702220c9c15c82c5057a1f7440387db0a7220141f9859d018a02a42c5859f100613840c787130d5e04a423dc57d037102a60c88193027a167406281970e620fcc1738523030e02a430a8129101215ac53983cf0e121c2c43886af0bda11ea2cec515066a167409b41118322064c0888309018a15c628a833502b10446024813d032e06443988527068e044411781cf83762012088c049027a0c1c0cb81910e620b9c067818702e60a3408880c90ada1fd40e7853d100d0b761e78808839f012409e8191019e065c3988187060e0b9c0b98111051a03242b687f50a76201407d868501121c3437c833d0a3a073c0dc856b07c9073e02482e7027a024c0c881930252202405183cf0ae215342b587db008a073c12282dc8adb00c41f8812f07bf053c0684307832218042ff88050a72201a15fc02f04560afc0974049832601243e281678a3a0cf408b40498322064c3c78307019e0ba402487c3058a12240c981910126145419a8a6902ce04dc062819103261e3c27385fd032e1cac0c382f10f8208bc1f9808902121be42ea83e485e3149c1a381ba82cf17f40c981970e56061c293858b07be1be40448227045e1e7431e87c08093033c0498a690326065c39581910f1e0bc43e0854b0a9a01243ce8167123600c401787b50a7a1e6a0b3c1970a4e14740ca81670ada14f41cd8e0500ad15b60cb833d068e065402f805903ce208a0b3c017003225dc0b389be85e3064c0cb872b032a14e429b879b00be00bc48d40938a2a0cd40ac809282f7065c0c8872d045e1fb20bac19103261fbc09f87ac816b06440c980b4829b06440c981950ea604fc3ae412b810a053c0954129827a131c40440cf8322064c0ca8761027a1d62049c51d067a045c0cb81910326149c06281750b861cfc04980cf044e08bc0a6863d1125033e0c987ab0a3a0cf408b8897098e0bcc0c887eb09ce0c440ca8771032e1cfc2fd8187019e022437c8129112605ec44a853711020fc4243810882f7147419e8117112e06543b884890ada0f92094c18701121b840cb847b0e7d033e0c887eb09ce06543b881970e7e17ec0c382c1058a206444a853911260fcc29e80af11021b7c24386ae8127147419e81170322064c06281750b861eac44b84c705e61fac2738311032a1dc40cb873f0bf614540c38527068e06ec449822f07e6155444483db07c2024c2e282f1058604246e58711019e04a40bd45c588fe121c448836f110105d60c881930b9217140ba45c38322064c2e180b5816a1fc239cc44d0ba5133e2678e3285a30b4424b81388e6f04542798180847708ec06d443d887610f419b472f86f60fdc1be472985f609da38ec4cb07791a56265827907fa1a52383c00b1b71084e10c821303f5137600884dc8e0b1604169858684730c4c0d5823903511bf621883608df7109c20746f5801236e2379c40f1c1e1732378c38d0a851bbe0eb81c08ddb24e403289cc8dcf111c08d46e58232047401384708db7007c05c466d8db619b225fc44f050612fa36ec37f038a151236dc06500c6254a336c91d00d224a2323c9eb0a5e28c2271c0671251126e03289d0836f06440ca80df09c503e628a851d0965031e2da8582807b1c443234015832e06440c981950002000c36e8015001e00f4394871d0e5e06dc073874101f2031c3a2813f01d703ac4e440f9832e064439781950e3a046c3a180f9134614d44d542bf822205ca0dbc015001e1b744c2833d06860d1c19a81b6807b005400786dd06860cf41a38335007a26140dbc53512fd06be17983ce807b005400486dd0002148c28a81970322149c28e8195007a1d7c04a81af0db6126c33641af832a064401e875f0326) (ReplayFast.packedGroup 6 0x188c0eb851d0a2a069c257859a8cd3001400186688dc3075c0d345fd8a5a33a2209c6fb038a17f2078c1270492104c078466781ea199a36fccab00d62d8a342c52d0d091b5e0e286988d9714b45d446c78a623672360c06d1b151abe2988b8e8cd714b433546738cce0484339852d00da16842988d908d0b14c45fc46738a5a1684335c5311969199e12280e28c9714b42988c4a8c8314b4638463b8a5a30a2314c26302dd17fe1d58ae48bfb19740d945ed89e20562285c2870a15134e2da85770b06134c22045d5872616f429f45a18baa16d41b784bb897616822eac5b500a2151412085dc8b93309c06e8d088b8b128403045c384fe08222cec1ab04ba05ba2cdc1eb005d164e0338ae88afb0b8c01745778b6a16122b8cc7f01ba302a2b6c1b30c7609222b0c37f0a51157e10081aa8aaf16d42d0412b83ce0e5409583028aab001400181d7038209440d445518b6a06ac086c585021a160a2a7c391037504ae09585448a9b180c13d454b8c46075c0d486c7034d14e614581b28a6f1b6402044b78b4e168425b837c84a7000c10086090356094c136821303e5142e608828318ed142662980dd1805141e1008b3889ff0bd413d44fd84c6092227dcb5d01c22d52271c12701e11386232837c87b30f641eb833689bf11ac1ec837c89b7019459644d980ca2b3a260c6bb0dd112f61418dda8977169c25bc31f0aad12d61438060895b0e4c22d837a891310a42074487994e038463f448398b6037c601447f87e6093223dccaf01be303222ecba701be2e42222c4f7030110be1848ded0d25104e3188672880f10a434943f38b2619d21f8c29703850fb613f810087cf049407843e5842e02921efc38106d10f3e35a8ddf0c6a0f060a2810087730a1c4c943b186e61c0a1d3c50d0a320f6a1aac2a307d50c9e227836c8647113c6fa869286430c840c04309889e0daa046c08b011a1364719430789d61a22182c08b0a16023a181c00500060e5402e43018326065c04542f185ea185a174c63101e10b9e0ec81fa85cb0a8c0de42dd88020ee216bcddd08190b1619185a285830c4c0fd42bf87020daa15ec1c30a9e06fa15dc313062a19c215cc50d0a1e111214ac01b0381099e20c841d09921112121c45507261a7a118c32302b108be0fc86f8841317942d141d581c20a8c12b41d183ba01720e7c0e104ad06e6013839308ba0dea0dbc01d072a0dea0d7c46f031f009c1bd417b80da2d520bac44f02e70b6c2548dde82e312c4017416f85b612a46f240d187ea0342065c021019505b61cc86fc82d713a41f64169846206ea0b3c0dd0a11029601280a481470374051415d863a1cda0a6c027036d052625681d48287123c2094135880e090a097c0e1083104ae16b81348253135c1d34111804a0a52086c30101cf134c08b40d784b60bd413e40d187ee0d7a067c4390832000c1b040c985be084a062c4b70a1a12d205ac45306d502be1078ddb0abe02a60b0865e814b0aa40e140a3854a095a049c4ed02b1022626383b080ef06440ca80010006046a03ac465083901862f3859880ab09c4221402f832600bc4ec819713a214bc4e081f709c501462da853e809316d42a040458aa20db2017c045032601240178149032e06440a1872505e21e441f9822f0c0206543a78093067a149c28e805103721e5425d82e90ae203141848a690a961e2402a8483090e1e2c710878680ab06440ca81930e9e148c0c382c302121c3c15c82c5031e1e0c3c9858b0c2901460228193009200bc0a481970322050c39282f10f220fcc1178601032a1d3c04981870ad6059c3ca84bb05d20f3c38586af090611fc244878b0f1a1e4c2bf80a90f02031415e83e6808b01240c981910a2a0cd426f8159018900be0cb81910a4e0d1c028872d005e0fcc0dd87ec805f149c1a381bb0092053401781750912061c0c8819300a21e1425e80750ae2031426f86af0dbe1bdc16281970e5a1fb41f2852b04cd00be03a819100a201240c98055005e011426d84df0fd202a4062402f832201440c98049029a120c23f84870fce1fa43f080a9018a018429b817b03221fb402a81970e5a1454293853d0f9a00bc06880c90dbe02bc2aa87e506de0f6a030c191032e1cb40c987850a4e1474038807705761f8a02ac191032e1cb41f983f10fda14dc3f04045809206440c980510f0a12f40cb872d029a061c35782e5060a1c2c3358e130d96192c72380450fda14e429b87cd0fc208ac160856c808b01240c8819300a21e1425e81970e5a0534049833d0a4e14742b0822f00aa15ac0dc80b50146152c2a687e3008a01843f380890fae0af4052856d00e20aec3f040898322065c3968343067a022403880d1005e09f40cf87cc81130cf4293851d068e08241e0819f06aa150a030c191032e1cb40c98785067a0d1c073857702ba1f5c03882090332067c3e6802f0582074202ac19103261e1419e851d035e1fc40dc857b0fce039c217852d132101460a380498092149c1a380510376224a028c19500921dc4028889500ea064c3d581970e7e06443f58187067a147402a81170d8101561178489058a0bcc02a817102de05ac14680c91c2204aa02ac2f3098e0fcc1178489058a0424182816d02d2192c042814f00a9014603a8049032a1dc40c987ab032e1cfc0c887eb0126148c1a18187067a)) (q (ReplayFast.packedGroup 6 0x23dc1e9891280b30e3413c4057832e065402b8059038a0dfc04c4791923211a448741718a2a14740b84789832206543c4478f889e114c52e478d80521bba3c5c1d703791e2615281188447082c11147878032016236dc19703221b6a3c2c0b7017a008c1ed45f9804e17e23c1c4d1088517a60e982690bd11e0627784748eff09c42c242f185460bc40ea4761838208cc0e1410f821e1b0c3b081168efb08fc06d477b803204623bbc31305651dd60df82aa8ee708040f941df83fa077c0d3462584e218923b8c451081915a62b486928ed70bf426a4761886e106a160c2c7058118a621486288ebf0aa401281c0894f1d7c3b084a7095235ba3b0cd750956359a3afcc9b19221294647475d89ee319462d84a518b113de4ff84ab0952339a026c04d030a13dc0af86708e8f0a6c15081808e570fe406581d903751c4e01281188e1b004c0d446d381c2106a33ec3f90cf9191626584b2834b09c40d242d181c20ecc23482a501461b4c168811c885b10b46888d1708522eea216c42d0c8a2f02216c42d084e34c237dc31d04b51a560ff826d0356000c12c4445816e111405d44d589aa38ca09bc2e1026d19a6002800104e2095c312c23904b1181600284190002160a05ac2490cea36cc05a45d1863608dc0fd416983ae06a40d2800102d2188a2e5c4390831160e2e58360859b0b1c16685828b9b15fc2a245cb86c60bdc20d455589de0f8226fc36106be122c302447f8722189429f442f8a5a2ca21f9c40504750fbe2aa866883a3100c33e401b803607421c7c69509450d4e01184de841300341c74167804a059a0a5c021000d051e0d5872b034d051629a852d0a6205140a3835300da19ec1f98d251b2601b410485b519d2146c1bf842f1bde107c0a5847e841317346764145828a08243a3806d0a6a0b5c01480f5048a0fbc35f83b180d22daa0a2c209076201b40a28d2b0e1a34b20a2c53505ae05142e543b1841214b41d881451a3d08262e882090a5a1bca37cc06d19c11afe0eb862303820c6c15786d90d7e069428d8541072218f2365c06d19d91746298852d00da3642104c4a90411127e201863c85cf032c010849f0436076c17345cd83ae032c0348b8a88ff371c2bb43cf880612341cf4147889e0a0c1e7814b028e11fa1f7c0290196085c1f581d703b6001c157832f05760c740f983ef016d0a560ee8294828b1144389867b0cca05140a58e1a8b9701940368069166633bc5c6800f1b810ec60368d82828b051431942098412107c16d83b08a93079c00581a8841316d416d84a90a9205bc35b86bd04ba1bfc1b980c7049a174413f82090b950ec62bb875504ba174412583b10b991a9e63380dd1809141e0368c1689b701b466242478d3a1a8433c86110c9a091c6f443f3889e0a1c1e7814b028e0fcc33243cf889e0f3c20843518b0e160412e85ab049224442cb42d78a0e0d442968cb8831b113416b840d0d6a1af46d58373048e19320c5c18b03190d4626d86cb0a0e14b465484a50df61ad435b8db30d4e32cc1e5836906a20e8a123c25d048e1be20c6c18d01dd0b5e22682d71bd1136e28384db0a5a327a10dc2a70436070a3a7c3ff0e851b2e28386ca8e9712941e5847c8adb0a0c2b643539bfe1aec18483530d251d162a28743848206ea283c52d0a0e1bce0368d948a0f14b4283874b0e89141e283875d0a5a0b6c25486fb0d6e1bfc2e7874f00d21ad46d987610de611342f382bf00da1d0a379c2db0952109c37985d102de09743af4769889a0bba3b1c6ff0b9a17443aa47618a5a1d840368d248ebf01b43af47618e9e12a416d8de70a0e1d74213816f0de601b412e85d10a5a1d7e2c185b51b251d76296806d17d9141e29a85310a0d1d662968d328a0f000c3ac842702de0974296806519f6141c0d547598a5a2fe23aac5b50b011d3e26d87550e96109c26d80030a6a14b46718d4902de019412e855f16511d2e3a7852d0e96109c5d4474b8a5a1d3c3ab84db193e14c4001842f07021c0c546874b19691c0e29a87028eaf037460647558a5a2f923a9c98d04a62ed23a7c52d0a6a01b4034806519d229345c3825316591d3606e806d187d1d2e0f386388e8f14b40368d7e8e872ae45c4874183ba032a26dc40909b604ac29685350e2a1d0226dc12b0a5a1d0426d806d00d22e1a26dc52d00da293412984da825704ac29687450e851cfe296873e8e8b01b46a747438a5a320a3a0c52d13b232a4035806716be2bd4129853518b91cfe2988d5c8e7b14d46674737847e0362398c4f102591cb62da84b68daf37ac206467380da320a095c6670a6a1cb429686730256367c142847b19e6368416d8de90cea36ac03281b30dae2cda396c5350a5a04ac679852d025634bc296812b0006001452b854a8e5709740e28dcc825714d409587258a5a1c0c38ac06d19d11c4e22883670d7618cc0a384108e1f03d4071470d850e11440b9470b850e114447647098a5a33f2381c52d18b91bf61428dda8b3b0b6c2ce46f99bc206a22cec4a905dd166e252806109821042209c12701fd04ae0958413084e14b40018ca900ca2cb4100859d1b29104e036812b0b361be42968673196e0a140338cb915ea129420986988df301b432046f78a5a30fa181c52d1a4904ae2968bed0a5a01b45d44107825606dc0f381070605166e00280030a96) (ReplayFast.packedGroup 6 0x3e602a80770056148c1a18527068e07bc242827103060e340dd853e812f145428e802f0c2e12ba03bc02b012e03e428a80090a4611d40ca8055032e08241a18347066a0acc0f4838d0b1e01dc2a28001000a010c2bf825681f3145400485230056025c23a85c700a9025e02a802b0a4614541a185270a3a0d1c0dd84b30da610e40c18de2805700ac0b881f1012e1e62015c0f9087e00bc02a86d3087204dc348846501c2149c1a381ef03e2025c0dd802b049e167c242805506860d1c6da402b80aa00241a1833d04ae09f402b8013005504de1a1833d0546075413e81f10f1503a6001835a812f14540cb81910a4e1e1203bc0090a4614541a18347030611d42a281b70d3e07a202bc00b098501560cb819300aa015c04b807701d103ae4b484ab12ed03a6036893a812f015c02a8197032624a403bc1f701d1015e033849a80ab015449a8065139101560cb819303ee191a019c5730c5d00c600489b1001201b44cf401586fe09e2004c031087e03740c8819500120a9416887890bf204743bd890f003e242c22388ff123612a43c98df0801300c400a837f087e03740c88195001201dc08d8787003e23dc018801506fe1e1c03488fe801300c4004801f003223fc03488f68013111c018801506fe00cc4f089190f0e00240328946806701540c88195087e037408c827f006200541bf80330cc21284030891b0f0e002402b8948806706440ca843f01ba046413f8033006200541bf81970366376c0da81c50416017c04b40578cc21284030806513c90156018801506fe27744898787001201944a04033887e059c0188903002a0dfc3cf87868063005421f81670a2a065c0c881930a3a065402a89c3006200cc01a87170e3204fc2598720806300541a3843f02ce0d0c016805703d201544e18137006203aa09bc015029e10fc0b389c30a2a064428e81950eb604fc259876480af10fc0b380551386065c0c981f700ca24c202ac0150a46065c28e8195026e015c4ea813d038a00cc01a81c7138225f402a89c90882109c38f4055887e00541bf85230a3a1c3402a827880af005421f81670a2a065c2938347066a06540a689cd00ae254c4ee83e3043a0f4c107876700621cd209ec137027a273402b86a312a504f621f801506fe03740c88195004e06bc08d811913c2111c13f81b30cc212842cc89e50bce277209bc13d026d053e0cb8193032a1c9c0188750827b0644013814d002a0dfc28a81970a4e14741bc84b1005e07c43464137802a10fc28a81970322064c28e8195033a07d401981cb006a072438b8719027e04f4390871b09620b4409b872309ce0c440a889ef03ee053a0a8c5fb002a061c1c2838302a2064421f82d1133a26542f3899a82a3054c0a881088447107c13c41f5887e0d1c0b38343005a07d40f48197032607dc11180651271088e0fa843f032e064c1a38167068600b40f481f700ae19b20fac0eb002a06440c9819500621d4409d875a833b00b400a843f02ce0d0c0c98347032a06640e381e901f203ac018875102821d92075c0f9032e064c39381410e65015e21f80dd032206543734015802a19b40ce81f5002b015c00a8197032607dc4f7852f147d005621f80dd004e001c0088197032607dc0758195032210fc06e8027023601c4003801506de1b6c0088197032607dc111806912c1088e29a806912ad07d602b86ec833b06440a6819700fe07c40b840578d7201a40c88195087e037402b827f0232007c0fa85230a2a1b94000877b11ee059c4ad811d088e0dac34b8659039e09740cb81930f2e07dc180819d12ad015e21f816700ae1ae4111806912b5088e1b287a080af15f421f80dd0322065402b84470236007c3c8896d01f21a4202bc0570132071c111819703261e44327895680af1e4421f80dd02ce06440ca805711ee240c373c01f0dce088a02bc43f01ba059c0c881950032046c22380570016002400687950f2f088c3364057832a064421f80dd0032046c22381671b72015c4ad479180d21ae621f80dd0322065435c8447023a046c13f801f12a61e443318dff06d20f344e84791887e059c4e18ddb13b9088e21f80dd0322065411146b9887e059c4e180dd0322065435189530447007c111827f02311a8e03589d08afb07d41b2843f01ba059c2918515032e06440c98195081211c4372811b04fe007c00c857d138623fc4f0844d0132071c4e0864f83ee19b22bec195032210fc06e852306ca14540fa840908e2046c00f857d00d21e722bec195032210fc06e852306ca14540fa840908e2046c00f836b0d3a1ae43d141f5887e03740c881950b160a9408e877b088e15f434e86b903ea23fc3c884c5123507d60c8843f05a203743c4801f06860cf41a3833503ea1e5c32741f5832210fc1688195054a047422380dd0afa1a7435c86a30d2e19643c4801f0002028c12e87a30cda065c0c981f7060227040cec1f503391e8e262806912ed1a8e21f8167138628242628a148afb10fc0c882a5032a1a8c08e443f8afa10fa3d0c5150a4e0f6c36d414f9312053c49c479f801600343ca479d92e611344b2419d838e0672111c01f032e064403f822301711e6e0368a388f0f065c0ca87868afb03e4122833d066a15f23ccc79900d601a44e8479992a601b44b4435b86b6106a3cbc06912d91e560748a028f27))))) (q (q (q (ReplayFast.packedGroup 6 0x19443888e1302b6140c07d81c90362088401b407b80de0f0c22786b30c621ad431a8db3000604241b5837f07060d8420f81f905120ad40aa812701de03f4272813b00f50ad66d58635013e028407e80350361055635a8dab000a05540e381b1041602fc59f41f99b5618d407f8035036504262278bbf0d6a18d4185812701fe03f4272809f02120f541c183e90071042618686b30c621ad46d980030d6207e40bc813b01de107c15a406f87861ad46d9844f0d6618c431a80031b520f4c1e883c706120dfc1b0841f021201bc5df812701de03f409d820d8a5e31c2037c6b51b5600140e381b10416083405f8b3f0d6618c435a86350616049c07780fd006e04ec03980cd00de189a084c0030d6a36cc184837f06c2107c2278da90d6618c431a86590212055409380ef01fe03f4144813b02f201bc3284155976a03d42048ba501c6109c0b58b3e8213000c35a8db306120dfc1b0841f070a113c0328ba50d6a1acc31886350616049c07784e3031603fc039815502ae097415b8289006e07140e4870d13e6042232cc65900060d7c35986310d6a0c2c01680050172016c5df84b1198919762958cec8cb300145b5854f16ed193e002800302e1191e002800302e22eca275c4eb0c8915ee2d7839b0af61512321ccf919d20f2c671463f87f20f8222dc45b01ed0e761ce80f68c6730141428c10893330b42968c30862b14bc6c94041862a01021a8c28706a1093e17a8313049e064c24c87748c4b13a423c851709651816013872e854f0a9c14b80ea89c3008c270405f8c86017a24ac63b18450f8e24a83e28c0300a40df45d5850a06ca16ac38d0a7e17542dc849505a9094e1c68252864302e419080ba8bff135c08b45fb891a0ff4230875509ae03da2e8c0df004a0a842e882568bf3144428f84728bdb16d4028854503d309040f445e987a60c8a2e8c5ad0c2d106e21c841a8633169c2d183190bd916b63b081c30db20d6a2d2c45f086a03da16ec3fd0779022e001808b05ba023a072c45101c916661b0805107fe054a129c37b04a60de22c1c37b0f020de22bec3ff032903a621c835d01d20d822b4c30906fe15a22b9c0130ac300940b8434781ba0d1a2a7c01302e1152e00f8dd68a6f114436b86328a4f134407b4523889a103228ec447036d0076005801d000d145629685311585086e54c852b1535074e010821a837b074c14b81bc89f3158c04644e781c2002226fc2910bd1124e001800105d7119420e841906fa1cbc27584c9092603da133c46504cd0a3611282eb0519061e17a8186898713ac1fa80f6891715142a78540890300340db85af09021b5424584d109de034407b4105871a11941bd8377000200140218105083912d6001824901e219d420f830b0ac20d8200dc39b001a16bc00d86a48963004c24281a704ba07142718529002b107c00a44af80ba18fc13c407f80fe0cfc05f43a9875217fa1a6c34d05b9126e28084530d3a128425a43b9854219c2192c3250771126612082c901d5042e17a831302150bce26382f302b5125e000808e862313ac1f04307860e0c445c9449198ae11062978c9e887f14bc654443d8a5e32d2213c06d00ca2b6a205c1c708030a1418042d58086378c378800105aa16242c743f78d76102a004c0090c410226179808887c70e641b043d980060d7a1dcc4f903010e3e1fe80f680b7100402d435b85ea0c540754347804a0a8409e43458522070a0cbc013005206fc356870d034e0c6c0cb43438516114c07f41918872064219fc3fb0ef90cf62268490843b0cec197821d03e50cde1dc8664866b12641fb80f686230a1c5e3430785060a145ce422d8c0208b407d430184be373217bc52d179106be1ca81ae85c714b457a411b8a6a35a2082c4eb099210c40b380f7020a16b2018c11b0246125c01842d184c2119c10942cb836a382408042c189f20c940ac4033889a000c33a867b1b661aec019426f872e0d7a129c4ef06be0fd40ca42398a6a14bc649421388320c1c20e420988720672102cca90a5e31620fdc52f18a906760ce841883eb001405d41d59bfa06c2004c0090c49072e0048668833b00242c14197801214da0cac00909bd064e00485d083230024302418780120b020b8c0090a9505ae004825282cf00241ec4153801210f2064c009019105460048204829f0024109414d80120bda0a0c009071d04fe0048238827b0024137413780121a3a020c009008102c600480b081030024040410580120d1207cc009067d03de004833681d700240fd40e58b4a197420640978c661aac2d2401b852a006c08282cb0c7d01de152825a80b7020c11d4055823600c61658138805f0f0c193402b8046163a004c05500121e6c4e640098062145428e84b30056148c004805508f20cd419e802f05c61a4416c878f00b627944f089d113aa129417789dc80b7145428e84b30056148c004805508f20cd419e802f05c61a44018878f00d201dc02a85150a3a12cc0158523001211e419a833d005e0b8c348806900621e3c1a181970322064c0ca80eb0a260acc0a0805b0f4d01de19a833d0a2a1474259802f05c600ac291800900aa11e40188343032e06440c981950ef2200c3df80f710ea0acc127851310b203944a64055887e00ac02a8077002603e40178343066a002404b82b300aa00242e3816b0085) (q (ReplayFast.packedGroup 6 0xfd462c83f3191e016400981050902107c21c825315122e946558029004e098c07f80f118150fd665383f508aa0322201c4131749032629985351956323c03984390322106c1c685b101920d721fac533194e32ac29a8c8f00e6172a1f9c52d19510fa626684b2827f073c09f8612869706cc331834b06ce14a430d841286530fd429342f39c4e03aa044c2f3065202221f1c285050631121eac45502cd04b627a812c87a314bc55a436d894a12ac640409788a200146d986351b560db41e1809680ab119c06f802700a9039e17c80e6810310e42f9808106b90f36008808e85ff0b6c125403181be118c00f817f0061084e286850f0885048e2d2821306ed015602a8122825304a408b82ff09090f265f48ba305b62f2a1e3c439082d0f1614180f08743163c192800107c50e7e242865509fd0e4e00c805c832b00040ca4241848214ec2ee8378871f004421c85f707060e3c1b04385876a1a1a1c1c43509b90dd6374836708250dc628c851f08860d6e1c4836106ba00041ad435f85a616221adc3f50b650cb6235845a864b0e340bc432186c605341b0431f871a03a216ec61905ba03a211ac32101b608d41998656861b35142f38d3e8613104c6f585d2855b1cbc156837a85db0bb461a41fb83f6324a176c52f18290b3e2968cb68597325c2958c92858f096c17a8256858714b436342b78a5a357215ac52d0a5614bc66d42ad872603da04dc31b06260ccc197809a852309d4075428f84e21dfc31082590aee16fc3bb428d86c21e0c1af41f181c219c40f8825a8513113420a4145999a31646738145182d0a06036806b158d084610882df01d50956049841c849f0f3403c415b82b6095a116c01f017d014e02983f284570b3c1ad40b384060872041c0830165011e023840501b5089e08881db0b76169c04a854503bf123423941bd83b616ec2a081bd03a2146a0dac33303bd027e04f82cb01420dc204fc1b50d42027c1b641b58c2202740da4225852203aa110c43308ae105a0fcc70919b9077e11f8444839b2d4c0368b76839319d4124418b8a8a1d3c29f418985ae11ea0bcc7450a7d024e2da85570b4e0c7c049415b8b5a096a0aac4cb010e12ca09dc3bb077a13442e041138b6a01242a28403073d040600684ae80ff007c03f40ff8c6603d428540fd858e093a07dc0df05a103be163867e81db002c0ef40cd85be1a52064c4cb098501de06e8076817316d42c082ff0aed02562d384f10b450216075815103c21b2203dc65b036101ce002800304a500f61af859900a216d42888744807334f42978cca806f36cc0fc836a805f1ad46d9844f0c6a0b5c204802f02ca040407e8127007a00dc01c807300ca019c5d2407384fe03d41b2800315aa0dac145837f15c20c942d485f909e6065201ec6b50c6a113c017816501fa049c0808db3006e00f46d4836d177e2fb41e98283167e2f34297875280e314bc5f6403d97de01b45d54039824e36cc03d8bda806f1ad431a844f005e059407e812705ae032435a8635089e00bc0b280fd024e040413f8db3006e1ad46d98005007236a45f6854f0a5e2ed201cc3eb168500de227806b06da0f4c5f7402f889e1ad46d98113000603341b0841f007200bc01b86b51b66113c01e807100d617a45f74071968636a459f403d807200bc25c40378d6a113c35986310c6a0c2c0028003024e03fc07e827f051e0dfc1b0803d083e03bc09d81c1038a00dc060809500e602e4563403d80e2000c1b0835f083e0e9409386b30c6203bc27182ed0d6a18d422780ff056e03f409d830d031209fc35b832d061636cc1b2800501da36a41b6809f07a205e401e86530e220dd428184c71b9603ec0aa80370182021411380b90aa62e1a0aac0fb04ba0714116828d039a1c342a9864281db0c2c00280ed000a030404a80b916c100be35a8db3005d033635a8db3005e00e435a8db3089e18d418580cd024e03fc07e815502b6027c193415b85ae0014001817116d2055e2978b8282ab09fc00280b9018203b61568036819b0b5c064c6470a5e2f72037c2d71a1e0b5c0368c68807300e422786b51b660b5c037807b80da36a464a406f80720b5c5ed80390d6a36cc22780f50c6a0b5c2048005024e03fc07e827f00f6107c2118429084201bc21680cd04ba31a403480e316ea0db42c283c304aa16fc06480be819b1acc31882d701da04ec634406f8d6a18d4227812701fe03f418681891b661acc31882d706d60d0c1b68383056a1394066825d01da04ec0bc871100dd033616b80cd1ad904262df80ea819b15dc6b5407b8d6a18d409380ff01fa0c340c48db30d6618c407784e302760adc634836b06da0e141c182b509ca05e4084871102ae01be4e582c280731ad46d98039064d00f635986310d6a18d409380ef09c603fc07e82ed061a05e401e815a8073113c35a863506160f0c037807b00ce01b41d0806b078a0f240aa8bc3024e03fc07e830d02f2194432987111c26372c0c5837f0a5200e411580cc8317049c3598631000a000c1b0835f083e03bc271818b056e0bb4179815b0a0603ec0e480b916a5072609386b30c621adc19686b5061600b4060805b006e12c411281cd045a154c66341558d6a36cc001836b06fe07e41b082810512107c5d581098d6618c435a8dab0c6a0c2c09380ef09c6062c07e82ed02f2) (ReplayFast.packedGroup 6 0x1e462f41eb80e601ac0338b5115ce008c6eb41d18de2378c16a85f480f30f2c03c419d8e96315a0cbcc5b002a319402081d118a631740cb852b18c1065e1428c5b032210e462f81970b5e2a0c62d8b9f033a094c2418c5708a607520e8c1d103bf31842958c5c83a300541398197802206360338ae6828314bc65b41238a6610f208cc52f195d044e3698625025d03c62f38864814b008c078837a80831c0c0fd403582321a2c08f4015828200d410281d7031a050465680a5193a08140918013006a01040eb85610e1a18e4605825d18fe044c00a870a814b048c102803503ae065a051c75f014a028c03b81d9045506562d185a7012a08c405281c30bf2077c0ca41bd8b6a00a42e381d108fe0d2423581d9037a054c05c41e98b8a1a720eac37500c1074601485b10c0219f437841bd854e03ac162867082b701242da823709150396151815a806b050401a820503ce06f201acca903a203946368041006a048c10280130b6a154401e821f04e20e641c6839718fe32740a3827f0b4e0254223815301ee159c26b875483a332a407281bd806a063609182050d9204c602485b5093e1512072c52b19550286006839302620a3204fc5b50bda151419882c9012a187a025c0dd00ee028c15282c7063216d404f4035806a048c050804118da32b40258c7f008a120464e40a1995a31b40258c7f050a010462c8035024616bc240841f193a11345d2809d84be23b2025c035008232b46368123073616bc240841f193a113429186b51b561b8c0258c0b051614e42cb81c50b561512025c123001a012a01ac041195a31b40918205006a31fc022809d193901160098247031900d654481bd195631b40208123013a32742268035008a302c14580370d8a1ad41bf82230819011601a809d193a048c0098ba50082113463684290e72011435a8dab1b7a02840d84035813a3274020844d024607143868ba504ba10a439c85650d6600d4174409d8246004c636804100b2094c0e7841f0046302c0728537013a2d6a0dec1bd18fe048c0098c6d008207440e285d50cc637fc35d818d193a01640e7841f0ee2302a0e8c12318da0104386825d0c9a19d46d9818d193a0e342e68058831b004c0c680150c5d073e0138252837b048c0098a8918da010412280090c722e942b881c5027b114414584131c1214e2092c3d3041e0752064c54503d214fa04fc5bb04f9013e25684d28083048c04f804f194e004c020816d0162050204fc1bd009e027c0a48c6c813f32b40648c9d039e302c229813d050e013c0de809f16b6005c143800b0a92079c12e811304920dfc33a805d0c6a04941a141cf994e013c0de800b01be006600c8006837b04f4656804f019232745448123037a31b40e78c0b050e114c5d284130c6a075c33a85df0e19073e2b9804e837b013c0918013151204f465680c9193a0a140de8c0b08a600dc33a856d0cc60d9c20141bd827a32b4142804f0246004c1228041194e037c2e58cab174a13f433a8dab000e175400f81c516b61c34301806304f61824578414383ae09c40e581a50c2607ac311413d828231fc168804f98b2329c0278041027a000c13c8c8f02da1014058c3c7019e17cc2ab84ed016104f66538c59008214d464785cb0809013e62c804f195a09e464784050082032464e8ca70b96033c5d280df06fe097c6058113850e02d2027cc5918fe0104653812f0a6a323c21c840480830104089813d009e081406481d7029206f40e88143039e004c2a6870c83a31e2c0f685ea8227329c09e80c908ae013c0898204808304f402782a30081044e0a481d706f2044a09ec20503a2323c0098381195a04f402780c9193a075c37085610e1a180c605825d06be150428d823d06fe089405a8c7e844b013c020829b04490e06102804f194e074464783798322153a0e8c205009e05241a7820501923274656813d009e111c54482bf0d3a12842cb85ab039f075c2a083cf0a3504f609e827f0082013c0e78c7f04fe075c3778001004a06a43018c0b050e32b40de827a839f04f413f804f039e075c3c585b50a8a074402441cf827a09fc0208c7f009e32b41438c0b004a1bba09ecc59080a09fc0208c7f04f2323c65384390322013c00d81c30382076c09e8c0b050e32b40afc0b904ee15da09ec19101be118c22c813902320fac0af4041809e329c0e78617027a137c3c580410bd504f6653804f18b209e4647840501c2064409e42798a6a3162139c1910ab902860508b5a809f31b40278141995614ac65440998dba06ca027cca7087e31640a08cad009e323c21c84a30bf609e2027c447087e31641688c7f194e0504656846918160a0c2da846108ae032404c81e7009e151421b839c809f0504656843f18b203242238ca708ae0b4463f846918160a0c04c81e70092015c0058c9d0aee09cc027809f16b6005c24f805c81330d3c64e8a8902260e040e28098828310fc62c8ca7019232741f98c8f0872064400985af0282001c5d28a890c1e037c34e8c0b0c6e049c1a142d1994e139c009812387e6323a078c3d506f1034607082d08193329c078848707e6323c082838d019201640098687087210c409183ff01a216341bb40c981f6302c5d28481151204146568c59082a31b412180c8882b0a2c0e3834b032210162998caa87eb0ae434440f1994e))) (q (ReplayFast.packedGroup 6 0x5fe036806909b105de2978c3a824317645b74019801a006207cc5350a5e35c2072c5350a5e34f206bc5350a5e35ea064c5230ade18ba061c41f0b5d0276299852f1b0d020629a8080811314bc6a440818a5e3592029c52f1ab1013610782648083019c576403580f231e2016c081013a00b40208035015e013400a80c301120484029408998ca316c0448c02818709140618123042e00840e9844505ce006c05c80e30296375c1ac813500a1030e6328c5b0192315a057c01b005206f42e382530b620dc4008832d016a081a04ec041006a047c0cd4081809a01040168035002a020404e80af0546089c0ca81eb0b72030c00280d704ad030e15180e50382000c29e828c815f322c6038c8118fa1d2c642409d8052094c0ef801100ce2baa044c19d18bd0206020802d006a047c0578c870a66314a026c02d006a0aa41f5804d005a00d415483eb0185016e006800680a701ac5ac404d80a6005201ac035002a0134029c52f00d62d7a026c0c3006b013400a80350112014c2978cb9196632bc03c8c9e806b00b401a824507d609fc06581db038a085c010804d0082006c00a80f9055e0c4c18e809b03e602fc05b8dd70706016c040809d175e318c6088a9104be12d204ec123013903e606f854b00fe05740bf8524813b10246328c5718be0f2c24d8c030906152c0c6404d808200b400d8035002a00a42e3838d00e6094c2d88447002213bc05a83e1009a081428f835b08fe07ec2c1841f07161c4c13f80c301f232c404e8bae81f314bc65c8cb30b3632ba061c01500d62d42029cc6518ae07b462d4035805a010401a801500a6030c0358b54818700b400a80c301f205dc29986de82ef0d1c22081218a5e048465740f998ca318c62b8b51049e316a061c041005a07240cd40a583061854169825680a700b402080350036005406583eb042e076c0ec80c3014a014c6458c8918fa321403c8c8080a7085c010829b054203ac22282df03e6080c17d805300b60f6412c40a587d6085c01a81770042006c14d82a1014a07242ae844506b210c430a8011026a14fa061cc6518c6314c62f8c57053601e40758c5b05be184c07c81f2806b006c00a80290b8e094c2d884ef00221cc401a8c8b19122a145758c850bce02d4102820707c22d540fd86d107f6030c1b68748816b032c1f583d70efa05742894035805216c42e384ef016a08141f0803503f6176a05ac0290b6201cc39580b503f60742102c02903a2171c2d883f90aa907ae2da819483bf00a403980e483bb00846eb41c9887202920dcc53318c503261f582a90192317a08cc021042a175a01ac0dd0069044e2968b5e8223077429083950daa19f42a140b58052085c06583eb068a0ee400381d904820a6c1798683088a0b7c2c181f300fa011a01ac029022206e415083b9052a04e401a40af81c20a8c178861702820b842dd80eb0422076417240a58ba2044a04cc0f707220292049c46501260014396402d805a02d203bc5170a1e12cc110402d82320104016801500ee02bc09185b5032e11040f584a502ee14bc6598099175105de2978c8281330f2c12f8df1088e169c13f8099039102be08c8015005a010420480c50eba077c632858b0ad616d40cb8c5718be1d2c1e58df1088e112422585570b4e12ec2f282c104fe231c05787ff07ba08bc0bb407780ee066e09181de831f008c1294077802a00b402081190b6a065c0258077088214bc090ccb919661d2c6064077802a01dc62b4119808200b4090818f023102861cd80a0832f12041c6809e831f048408f8122813336cc6d5809906d1050618c825a8243316c0ef811f887202e43aa85ff0d86178a079c5b5024211bc25d407798ca317c03b80c98e96300a03bc077054a0c62049c465012601d2016c02d016b0834628402d805a02260a08c62805b01040cb80b5005a005406480f3046e02242268440811308f4252852f033602242d7841f07ee19ec3268c8281132a140448ddd0c9903ce6458ca5050a11341128a930b5e107c04e8bb0819312041c680c9047a2a1453d825f0c9a19ec35d83bf088e11440c78a7e819308945494089950e11341df402d832e048c0208015032e02d4102856b081203142978ba9005a032465c84a5151a0e6c2d7841f1c7a1ad43598dab0c62019c0d981c5033615142bd80f30afe022442d40c9851632e4546800d0b5e107c71e86b51b66327c60682891b7a2d7a016c0b5002a01040cb8205038e00b40d986630d7632e41df844d193d00b605a8197038e00540208205175204f4016840904fe32e43ab80c906fe327c226862f1bda0efa064c04104ae09ac06485bd0afe0e2c1b0835d00020044606808708e2047a102c52f0902081413f8a8d071a071c0d986630d7632e45d4813d077e111c0c78c0c840b1204039838d04ae09ac064857f0086004410240b5832e010410f82230246046400a8191087216bc115837f047a2a145438a7b050a097c05a8a7f00ce037c6eb8a76847b071c11bc52f17521004641422b887203a4067835d09d21912112c1c7191610045d84223890208941118533038e2eb42008c86844b12040fd8c811516102c5d3421f843e048a111c533151d087e08c827300220054297820580ce2bd20fdc38d032210e418f85b109d60d720f5c52f1971065e020819718ca00540f58c5703db) (q (ReplayFast.packedGroup 6 0xa2c0ea40398052008c03e803901e2041c1ad8d4281e300e4014802306b600a401c81490562008c03e80f1065a00740b48133025a049c6a88c2f15522f346ab828b0565049e00e8029004605a40998499051606541dd81ed03f20eac3b68865024e2f4c2f38bd883f32c6458d82b315ad06565e48aa7061a0812078c0290046003c10082950016069c0e2832d01e20416296867281e330b45e48aa705160d2a01cc1fb00fa00e4296873c80fb01f408281ad056203c40ca8c4d0052008c296835b1871002e005820101a613e20cac029004605a400e813300520074011835b05060d7c1dd81951b262fcc5998d6d157a049c1d7876c832b00a4011835b05060d7c0338b3b0a5a2c92082c07d005203c40a48029004634d41ad826081e307ec0fc807d8052008c0fd807d032a06b41588105025a0a141af83bb06720a14078806d181103c629683a9189203c4627419580fa00a40fd810502921252082c07d03f600b403681048137085c1f585e101360aba03ec1fb00fa059c0fd828706be0654153c2a7059f019400a42bb8c922c820cac28706be01b403382e315d9059e016806d02360d3a03ec287005207ec011816900fa00740a48133056204b40b3852d060601b46384167832a2eec1028aa081df003c2af407d83f6050c03e824f0236331203ec02d050e00a40118169042e032c1f585e1055e0cbc15d809b063a07cc366807d017e001c0b380ef086e16142d5853d0d3e111c2cb86e90dd60d9c1b983c10cc90b262978ac48293008c10b80cb07d605242f082af05760c743b980b7817e0cfc05b42b38bce0816093876e83f707ec10242618a5a3462102c029004605a40ab83430b61065668a85e71a3504b6398812d06f9055e01182c882270b3c64c410586da305a068c06d19dd01d60898b5680ab179c19b402980ea01541a2802900eb04140ca40638352180c2dd827a8053055c014805500c60814068807518660acc325420580c601541b2820505aa018c130838101260b921c0c05501f63112130c385041e0e4c16a806300aa14b41c086fd0cbe058413283c304c230fa1c9c06300aa03ec62342d580c6015416a8c3280c7055c014805501ea018c03a82b307230e2c110c5310a5a3642031c38502ae0154110838100aa055c1c2822105060d7c29680631659088669d828306be08821c5cd690a5635aa1c4cd6d0a5a364a1c2c157005201541c1c3031a1d0e062968d4e86f3002c27341578466055a1bbc06315fd0dd62958d4e863f14d418f436d8a6a03ec619435d999a331425e8cea869f17f466a4345970214b45c343398dee30ca189c38907090b462958d12842b1a441fa812e83271454558852b156505b65dc852b176d0296142814680ab01ac02a80fb169a01ac02a852b169e0b442968b4a80ab064c10a816d00aa01ac0d68193042a03d415980a506b90ace070862104e2184c18982b2842b0ce410a810506890ce602a819300d60d3c1688338842b08540cac2d103290ce60098283028e019c1008338842b01ac10a834f80aa01ac0c9806705060d3c1afc00f0402051a1aec35d170614ac5c2435d8a5a1aba1a7cacd0a5a2b421a2c06b04290ce6568852b15a50ab632582ac85670acc19c810f821e0b32178cbfb0a562ffa172c0fb0c95090e39f8242856b2f742958bde855b30dc2958c34848735042958d3c820f0d3c08341f981ae07e20edc0671591064e035815783260b4417282d102ad06561a281d1044e065470641938326075e0828142832b0fe41a141938326050c1a2858e832700040a1838d068a089c0e8860b06ee0ffc1a141698a2e143c22a82ac82870ad40a1819519b1050e298853519f5041e6af852d1a8501561278107005300740eb824300521e340df817109260154178814309be076c23f854102d209b40c9405584860152052c0e1014905b60828074814b0e34009868706b606440b680a5031501d624980e1001201d20c2c00f00110156130818500a90bc601486be820f041c1ae810505e10d76083824f00ce01ac5658b75002218241c6868706b606440b6818303150d6e0098252852f01ac0e641078a5a0a5a00ec10700390a5e0358b78846701a4016413b87fe04ea113c51f074106f614b8226836b08cc0da4197837a065a094c4d7025106260c48c928503019c140435981c22e8204cc45501310d1608282d103a2117c1a242d183220b421a2c345000218fc2d84345871a15f4305434383a20c942ee834103050cc63ac8d16865b34142968d0a863f14bc6be431180d62d92179c1911bad0bc60358b7485d314d42978d1285cb16445b742d588ce181413080df062210720edc1830c2a076c35642d18b1e16c421c845f06b60f82164c3d70b650aa620f83e6854f2cb42968b1e854b0f2c6f942959a9e0a262968d3a84f3019459342678a5e14d45ee409988be0262127c06d0059091e2978d7e848302940bc405b802e016a11ec52f0a6a35da11bc065163d046e297811a845f008c112c01104a5088e1cd800d007908860318b1e843f14bc2998d5c842b2dec108c52d16fd00ce019864c840f0dfc04f42059b0203ec62041ed8a5a2aaa03ac46500ea099c20c851f062219ba0ecc5b50aae14142d141c98a5e353a0abc53502ad070629785331b2106762978b86833714bc55b41958a6635e20c6c5331ad5) (ReplayFast.packedGroup 6 0x1846778ce90a5601da030c28b08a2018426240c581ba152c143402b805a02bc025809f005a136c01181df042e055c1dc802b064a16c4247878080c3130403040c38a220602025c04b0153001c014809880970134054804a816301b466640a9805a014405480af80da0d3a054c09f005a1d7405182db00da02a43148bb48127008c2e380af012502a6015806d088e33b4177819719dd028e0908c64813f001c04cc6f918ad01fe26e87550172045a03bc19719d9001e1278007069d0136026806b00da2d42003c24f000e0094143801104e605ca012c09900ee0094296806d18b901de2fe80248063085c0c880df0032152c01885cb02ba070a012c24f004901561da826e8063007c10b807f037d00960128cd5006201361198b6a8063001c6748031182e33c4666802d05b614ac6768439032201dc0268cc505060934032867515fe36cc00880b10642183a026c21707e2057a018c0df076606bc00c80310d110096003805519aa33346788cef04822dac24d804d182e331406f80251bae02a202acccd000e33546788cef005a0b6c02a850701be152c0f84007849e17f40038099836e33aa04bc021042e12e40e1816507d900de0338b00800f00dc0038207005a025c03683b0812f00b4102804b005a0264227806d012e33c407884c5005e2a5204bc02d01ba027c22784f7046a37cc20883cb0d6a025c662409f889e00b41b2821706aa08d423b84f7018a21246f9855b0786236c16084b88133012c06e85070a11001e1038037000d012e1278ccc800f001c028404788a60a2c0f48500800f001c023804b0132093c5b580d1018617a204cc24f00b6001c025804719d21d746f7837f013e1972025c047000e08d404c805b02d2012c1e583870059012e6788cc500fa2ed2023c0070146012c1aa8241008d028e669874b1999012e003804b013308d43ae820e8097077405140078556001c025809881a30454662409998263334068854b00ce2bf2003c00703b209842268111032a01ac04c41118a96028e05181fb02b1028e09a8cf0800f0d94003818b01460a8c0f581108317304c66683e501a301ac5b3400783b203440128007002202a40a5c2a107d503466698cd100f2333201bc207006e199c068413580ce2c12068c0d1040a120a068c0d10e2a3172068c02d01a214ac36540d189ee034400182450b6a00f4071837f02420b6c09a8dff0d760dac2078447083e169c14c815e826b19ec380824d0b86173a090c06d19e10346016875d02420b6c3b480d08243340c1528cf0806f00dc0c5803703b607541228241064e1a84308813516d604841ae41358e960aba090c2410646107c1b281bd02be04840358172806f076c0ea8207006e01461278ce6806f00dc023c75d08f900de1e183cb00b62a542278037198a085c0ee802102960b9c1f580bb067609fc5da8135008e0c240288cec806f113c14180370cea1ad4124869304ba15e420f857719d9076e0ed8207849e33520edc1d5051e076c00c80a90022001c012802d056201b408acb6b19d214ac676820702290ac61888cc4855f01ac5b9428f851e0aae1278c16851f152c0fcc1f900590a1e57f81fb80ca00b20eac1fb03a909861278cee84830f2c1e98b6a83f70904227823503f60a1c66f859b19a9090667b8cf519ce0f2c24d41fb86ca03d423b8245089e08d414381fb05621d740628874846b340c3a58cee83f703d4122823503f6065211ac3d3093601ac67841fb83ba008404d418b8316339a0edcc1700d62d1a054c0a903b62daa0eac1fb19ae075466e8cdf0b3a31520fdc02d09ee076410281fb003e0344107c33d032908160368ce683f7001c00881f980da07c60328afe83db12a416d8768813333c404c8cc483b3306460f8c2100f2305a0cac19516d502a6035837680ab114c02a404d8dfa02a402641d78da6181c3484169952e05a454f41d599ae113466e41b780da317a03ec45300f906be234841c832b01e45b9418b80d62db20b9ce1919d905a654a80791539056657f80791605051628f83990b7a05e208ac3d3041e0da40ec869b0bca0c3a088c60d183503c6006839b0122088c0c585b9051902d62da831881330f4c107832a809b0f4c0264093842e0fac04d811500fe1802031c52f1a5d0076031801d0059018e240806d00c634ec29a801d1999018e04c80630a6a03c2031c099012601b40318535036e007405a844719e20a140b940998126018c03681111ade02640d78c3281330a0c04c411180da018c0498d6d050a35bc04cc51d02e5024e049809881f714bc69240f1803a01b401481af028902d600e8cee813301b4088801d1989024e29a806d0222343a031c48100da00a46b3806d005214d400e8ce6805303ec01440398a5e3312014c029004600e417580e108ca0dec24984e109760264049853d00c5024e0498038813300a4011803908ca0dec1a984e109760cd417580e103ae16dc21b8417099a161c13b8729065e0bd40ac81f30b52085c155403983f600a4011803901c2059c39d870701e2115422f80b5013214640ca8168816b117c014803901c21c1c011873b042e07c405a8747017d06560708437051d05a6120836f04690106036804082932c1c0338d0e8267046c66a412f805a04b6083812780da3352083c06d023503c601480230d2204bc26486ce80fb)))) (q (q (ReplayFast.packedGroup 6 0x6d40e5800f04020e440778609031609ec0a380b30506039c0ce41cb836a072c0eac2cf1661072e29581b503870b3c59641b784c60f120dac109009606b40d781b501de182413d82f50166039c1af828300da303a0dac1af0212012c0d6852b01de182413d82f50166039c1af828300da30320d7c1af00ce01b457c41af8a5605ee033806d15e9043e035817a8213012c0db810900da321a086c06d18f9042603681b481ef004c076c0a9071a0a32073c0df01b3007c39d40cd831e06ba05bcbd10a562f52050c2c303a9021600781d8802f028400b4077846a03dc35480768097012c1388549021203bc0e580850006033431c81e501d60b84212831d063602dc0bf4085821209c4310825905c20b7c07582cd0b7e039c3bf405f80ce08ca00bc01700bd012e0ee808500960e2c03682148097012c08781e30096070a042c085017b0334100800f01de182434c808d047e03ac170877304320c1406c85191c690216042838b00ce03b2042c04b002602f410086990c12033411a8084817b004c05e86c9090a195413681e101d607d417081f2817b012c009810d03fe07f40f28235032a03ac11d83db03ea0b8405e817e83eb08640bf40bd83ea1bec05e4085810a0b84046877304321cda11ac51f072e0a32119c06d15e5085633582ca82331a1415a40ed857603b408c4213895200520f1c26903c5079613481e5035107de2528e3d1c2a0e8a0cac01300b2182c0ca862c833b067461f41db980214ac5fe41a5973214ac5cd418186fe0a32087c0a100bd0436109808706c503b62b585310575012e08680ed00260054273804b03b6043c0338014821f14ac57a410d81da004c273804b021e01b4086410f80960194036852b165904360328b3081db03b4014810d191a03842988ca10c4209c430980cd05c2042408780ea821307f40f081a481db03b408441638a562a32084c10d002a06040b1804b021a076c08486631bfe07dc1ef83cb00ce2bda0fbc06714ed076e0338af8830314c40b1c10d0096010400a410d821a058c032804b005210ba0b1c04b0052019458e410d821a03b61bc80ec823314b459c410d83b604640368065009603845988b3514f22cbc13881090c26198c32f82d91bfe1bfc15f84470d22095424e816316650426070862104e209fc30980cd03660b840e281a503fa0424086411980960462076c0290a9203b4136826901d60b8430b829d053e0854312818083b714c4025806503b5012e00780e1046604fc13682690096080434c8dd703ee00fc11f80eb060a0b8410c87728467003c07080ef040209b42ae808d00960d3424b404b899e012a0c0c6d305720602041c00f02a20354075405f83ce015c2a4839b012216bc041805e84532f9c2958be484431294244421b8026083e1c6803c840b10e42fb820382521d520f8c129045216020f5c013041104ae0958dc083d30a0c6e9417f82fe0a0400a41df83fa03aa0eec22100da19aa0edc52b164107660a881a683af14b46ce41d58c5635c20e9c5310a5635920e4c52b1b09070e0508016837f36342958d8a835f06bc6a441bd8a56327a0dbc3751aa506d62958c828203095c3bb8258802f079c1cd8017020102860f380a0835f14ac6a5419d8a56310a0cac02906e1062e009839e8197032c10d4031806233fa0c0c02903ad05e60cc824e825700a4095417586b22e9a00dc01b018d009601280c68127024c0634165887201fa063c0c70099045e014811682bb14bc2998bf88223114c2158664820f113c26240c98d421af406440cb8a66032a07ac06d1551032e2978ac2818f08cc127819c8037093c00d40c38a5a2c4a00dc01b1a9e14bc003401b800e041c04980f5005a037c003802503a6085c1f580cb00360b9c061820303e60be408580c700da02bc03880cb038a0fac13f825f096a066a07ac741049e001c012811101ea046c0e981dd0186032a088c007004a0f940884025849e009204dc3cb04c900c6299852f1b49009601285331c3100960128ced0a5e3642012c0250236032c10b8093004210e4018822b01360af429e8011065e16042ff85f6804b024c01480250131035606a808c825f00ac675409780da091c6704093812605940284093812e024c16b812e812f025c0398092812f027c04b8159805a01b412340978126056404f835501ba00b40ae806d02220c5422784c50d6a18d470183c3012d05a61e18e0282b3093c04f8247013e00b40ac816780da07220acc02d00da00b40ae809f012605640498bef03da2fcc1f280e282b312a406280e30cf60f9435d8411089a05646cb415d805a027c03681348187085c0108445067e1df406184b8823301b411b40b983a6008408c8349017203aa049c09302cd041e083802c8127052c0ae801d03ba024a0a5c14b042e00841f580cb0bc20a6c0da80eb05be096417d81f282cb057c016415d813e00b40ae815f8a5e1b020aec02d013e0574297806d1b1d0576016802b00da00b409a815d07d609fc2978d4f1afe05d461f415d826a0f9401681598a5e364c6a781ed1afd04d62978d94824314bc5fe41178a5e362208ac52f165904462978c3e81a3107c0b740c584be0bfa057c5330a5e312a054c51f0b7201de1cc817880971354369402b81520144016806d005a0ec401680af0056012c04f802d00da00b467880c5182e) (q (ReplayFast.packedGroup 6 0x7e000800b17da033402f800100162f8c0258bcd003a020c0538beb008a2fca005c00100960104024800f0016007c5ee8057025601ac5a0405797ba00745f282010d32015c5fb81c5010629f41e58bfb07be37dc2ea401f8016012402080010a5a00740078201010602945f0400b803a002c024800f0082007402a80750c3a080402b8083028a04e40008201001e06b4052835f04fe0c1c035801f1689012600080a1009201f404a40498002019c05640418002012c5e882f7003a002c020804b00022f2c0248bcf17a601e45ec404980260074104806d06b10106025800117ae0214000804b00ce2b5a000c001009601040438295050a0d7c0208087054d002e045803a8003021c020800b005200741c48077000203cc02781a10346056c02481f301fa02d203bc041010e01dc1c4800b00820074079855100f6067c0a382830671021e005801d010e022e02c80ee810f002c03ec03b003901de020804b1a9e3554144801d0436002a020c00b003a01dc020800f040203bc02c806d014a020c089404180da019c171800b003a00ec02040778096002c00e8077001e03bc02c806b00da31ec095821080b30c4c02c857f064901de005804b003a00ec0338076807700a40098059071a073c305843b010e166423a83291c19002e005805f0096022c01d8d471b060a141af403b803a017c03a832f001e1874005808b04021a6402b807d06be029413f83e3071201540a281390076007e197817d029e007c05f811d074e04da03ec05f003a1a640e2820100ae012c045800b00ea0cbc007861d1a9e35546ab8d51155201f461780a91a9a11340928b7d052a05f42a5814f003e02fc0b485708153029c144408b80be021600e808380ea16d4199808501de020c3b9408586360b12041c187016901ee09881a680eb003c30e8151010a06ac0f08290808f015c0f385490b5e0e6c31e807a8017017c005806b008e01b403a4047803a1a6407782750402003c02b805500771cdc046400b80be00740778275008e003c1008609035a053c3b9800b007603ac0c38317016a0d7c0418dbb045a0e9c719808a810701b407f403b8666020a005c05f003a18240778275029e1dcc16c800b0d32071412e8047001e080405280a70216023406080b5049619d418580a9007601b41bf8cb106c2107c0d78cc0815301b454840a78d32003c2fb843902521a041b040478096043400e805f008e012c08780ef04ea18240a78773021601b46408c85191601e405a8c88808f017c023804b0209011e00e800f0096011c204806b00da2dec27d8208808f007402580e700da31ec6428c07191605941e580471911017e04a805f054d02560bd852d00be010203bc0c3162d017e03b805f059e2c9a03bc05f00ce01da047c013011d01ee2bf854680ef01b4577405f80f601dc02f82cf1656011404a8b3280bf019c02f4095803a088c04a405f80ee01ec00e805f008a02a411180a68153011405380958026007430e803d0b6a0e5c2a881f104ea0d8c2b38153088e02542ab827f0be2077c0a340a780da2bea03dc07b0123019c167408f83ce152404885af073615fc09d854680f7012c58a806d15d501de009801d041217dc21c80df010e0d841fe871d077a0f1c28b84d70eaa11e200ec0a9003a01dc08c869906261d0c03d4077803a02a411480a708120804007801d009606b407786090d3209ec0e2856305fa0bd404787730166082c05580d3036204643318611076e03246ff86bb00ee0bc42b4850f034a04e4236811d04fe0d7c05b40a7803a012c0d680ef0c121a6412e827b038a158c17a87730166082c05381b10e76198433c80f706be092c14181db05b6117207bcbcd00da05d200bc1e70a920e6c00b82d30a8902a6054801d15be019c5f840d9814a2fca066c52d17b502b62968ad8815300742958bed0143019c56e407b805203dc0e8401d803a0e44050801d033a08040078109009606b434c8485031618240e2877304f6082c2b182fd01660304069808f15760edc03b850f030201ea050c109003a06fc02583750a5636543148ca8803b0674007804b003a0284054852d1b0e04ac0358b8e81530674050801d015201b464b40a98402012c0d68485031618243b9827b0ac602cc05680a70b6201b465040a1803a0674084804b035a028415b835f0506075c16b852d189603bc304827b01b20bd405940a18402003c02580a106be09fc14280ef0c121a6413d82fd011e01b464b8cbd076e02a403b828d0a7a0252050c201001e012c6ad8d410d3212140c58609038a1dcc6b1827b1ac2082c25282fd079606c40478663074a156200ec531009604240ce81b5001e06b406680a10852063c29581d301de182400e8d7d04f6064c31482f5016606dc0c48dc0831f06740da804b0402003c0d684850316182413d80b300da063c0de40a181420804007804b035a12140c5860904f602cc0c781c8819b012c0da824300960674100800f035a12140c5860904f6033405941b58a6206d40ce8109001e012c0d6852b048602840778609097e35f413d82ad0c520bd405981891b7506d60ce8201001e04240258699090a062c30481c50ee609ec10582fd0362023c331852b076e37fc35d80770a1e0a341bf83690796366c1108da2835f12946f2419d835e07540d7852b0385042602581ad0212) (ReplayFast.packedGroup 6 0x19dc6b6841f0ec500ce033807104be00cc29781c11b2a364c068807e80cf109c12f8033026a12a416d80c50c52019433d867716622ccc35d86ff0822173c22385e50aad0186030852f002a353a030c06d006b007402782d70096000c634806118a231c4006803518ee019c1d283ad06c62ba410080ef0ed60f32033c04b18e2020c025800d00060b5c634806118a231cc1e58c7903ee107c1018362806b013c025800d006a31ca030c04b0419013e025804f18d60004248404f812e012c000803e809700f406f808e807b0014001803d0096000402781711845013e0258005000605c402580010c75012e01e82ed0a5a14d460d403d809600f400a8041000e00140018171001a01b4602404b807a005400080e3003202bc003403d800a000c02580010079012e15580050006094c0bb403d82e2012a00fc1710035005600f852f007a00543a6403d803e0664016401f803e0004050800d003e000400a80a1048a01b4353401f802a03741554015803e005405080e1007a0004027816b0115013e050803d0002016201ec01501c20144081806d003f038400a8caf014231bc000852f18b5005600f80a1002a00e6127800c802b007c00a80a104e203bc03d800c803f00e400f852f00721bcc00e4039803a000401c806d025d00e600e84a900720054027806d000a000c129803d06fe37bc123404f803a01b42978d8f00c2364a01cc001005a013c16b80390002081c06b80610479013e00082d7063e081a01cc00105ae081c18f80150b6a000401682d701c2001401c84b7009e168423582510b4601b403482c1046202fc5c040398002081c08d823d0e96020200ac039000200540a14039802a02840424015802a00e4050803e807300540368001005f0704097401782ba05b200ac06700720384002800304a600545d78ca3080e00bc54880170371005600280e1002a00b40788001013602f403d4067800a000c1298cbb194200543a58cbe8073162c03380390246318201cc0dd00020fbc01c406780ce038400b802c80cf028c0338162814714ac5d4406788a2000c21483090ba60a2c359863109c6097400a802d00ce02f471581a881430384047409b85461bba047c64f0125011e023852b1a3d023600786e08113000413e40258106006605084390052006401280cf078e17bc020809f0252023c0aa4025804a0064050843900520234044850d0a2213a40748041013e04a41de808f8d021a62046c48d0455022608f8025005211e41c780df02aa106a024c0671611009600c811f014210e401484a3004a012200cc001035a047c050808d08720644014809f0112037c00c841b08320bcc2238463045600b425980a3011e0dfc1cb83a70e0a161c1b5825d04ee1a6c34e86a1067602940b086790c22036c05d82ff041606c40e38aaf155a026c554408f8112037c00082f30052023c0164089823e028421c80290b5e022401484390b5e0284000809f023e0234115802d06fe029c05480ab00da3552055c6c5038e03d2054c06d185d029e16d80a7038e07a4054840b00da2e5a054c06d1889029e16d80a700da2af2053c11100da2a02044c001013e022405381c707a1029e000809f014e2e542008c3c814f0a0c0f483010791029617d82f50439028e11580a307d21862051c14d09ae0b72050c0e103d60bcc014802d013e07ec04ac06d0229023e0368278811b10e4014808d011e025420d841903d6189405c80c6812b02340c8802901c2153c00d811719c9023e046843901be0ecc0f5834700490236046800d011a01b463c408d8872023403a85af157d023600f8001023e0234016806d17ea36642058d56811b03841798001005a01940368b34811701945864087807e31ba042c0470a620b42041c52b008d01ee036859280e7019c006404798ea00fe036800c80730cc401c8d21007e120405e403f807206546904039808e00e4009813f04da03841008699017a375c01f808c808f011c02cc1cd00d60032023cd31002600346de8c2b1a721d2c69b40399622019463a400d801a0b3c585400d870602146928047001a061401c4047808233140778059008d003600680731a39003600682450b9231b40438d23154a113c01784c51a59011e6848d1d198a021c6918c6d1a5a349c04181ed1a550036006804701f63312023c08f1a4a01ec00b400d801a0154692852b0a5e34a40238cc4810f01ec69240859a5214ac692407b810a038401c8013001201ea042c03900f60214695801304090216684852f198a00a468e80130a5634a421c82090bee037c0948c2708a60d4203ec20f01d901ee2958d2880f314b468f40498092001c66140778056332203ac001049d00c600f852f003e01e40e38077006201d40148da1027a313c013822500ce2cf203cc4810592007a03bc135003d00c600f80010062065c2978da680eb048400f405f83a20c940dd8341030616241134031800200c202bcc750a5631c2025cc25092a01cc02580231bae309c0338ae280972d240358c26808301040248199012600a400d804b013a047c049404b8332024c014801b010101260bc80fa808b14cc2978d32808314bc0cc802502f2349201dc067161d007e00080a2803b0004016400b894a084a000c001003a012c0058bcd003e003c100808301b1007e000800b003e00745f6803b0199))) (q (q (ReplayFast.packedGroup 5 0x5fc02a8011004e004c192807d0086017c2bf85bf000500560028001002a00b2012c59f0076022401a401580260014000815f00a1001e00380050002031a003c015001e001c0028001001200ba003c017000a00040038091005a00a401d8035004a09ac17081ef01d6025400880d4805300140008007038e00b4048827f0366198c03686bb0a5e00860098d8b1b2a2cb4083803f187d003e00280190002003c030401d803a001200cc535000a00043924017800a000404c80050002056200ac0050002005403a8133009600040cd8a94802b00540198075000214d454a40158002093c000853515fe019400e40138012004c29a8013002a35a400c81c0802b14bc009c0050002004c00c817280270014000834e801f05e408d400d852616ec022400980ea001600280090126031c01480530082027a004c005001208040464009800a05fc01082170c45001600b8009000a003403581cd00da01ec016800f00ae31cc3a58c04801300f40434005807200140cc800d002a004c00d8296800b347c2ba800d000a0804024400580f20014009800d177a002433a867b06160d5c03581cd0096015c55184b1184900260238079000a121413a825d002619540048d07001a01cc1258b0905b21dcc0a782968007000c0804057800636ea02ac0031bad014e001814a8097000c02d40458006050201fc0030a9500ee00182c6806b000c12b400980060022019c0030de90096001825a800b0014686401f8022015200dc0031b81005e01f8c78802b001402c8077001a000c011873b0a5a00ea002c003001a052403581cd1b82003c17482068007000c20480328007000c00080330052027c29a801b0006000401982670032005a001c045000a000c00a8033006a007c0124045806600f601f803d0c8231a201ec01900ad00960148045007a347c0128d0c808b00a403c803d805200140018171013d00d600a8040806700543878032803700f402580530036006401982830602071c0e2825f0332092433d8357006a032a00dc0190052027400c80150332006c02240538a5e08e4027c06d1ad1012e01e801501ca006400a821e807b00f400a8052807b00f40cc809300c500f607c803305060c040e381c504be092433d852f06ae2b0401ac00500060e6c2d782a900b900ce019803d01be00d4025800100a1012e019804b007a037c0434035833200b40368033007a037c0814033807a000c01981cf006a000401682d7000204b201ac04b00dd00ce0198035009600fa019c04f000200cc003406180ea3352019c03500da0184027803505ae00f406f803317b635bc253818d04be0b6c0628de702de) (ReplayFast.packedGroup 2 0x19ec5c386bb0041000e00e8003000a0004058801d0006059a003c01b025e004401b4003801e001c001801f02ae05fa001c007002a001400080030036008c00880310b1e111c00983250b56002c00681970049002e0028001001600b4208806d0d6a1b8c2978d8f0b2a364a009c005000207e2001c005035a)) (q (ReplayFast.packedGroup 1 0x1c0264003803a0064001852f009d000e00e806d0a5e000c00b801d00d201945c3822f1659000e00e806d026a002400e80030a5e2fb403280c500d2) (ReplayFast.packedGroup 0 0x50002006400e8003024e00140008003013e001400080030056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24845 : (runProg 6 (evenMask 217) (s24845,get4 s24845 0) p24845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s24845 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5293,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1127 85),Z6408,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2071 112),(R (R Z7291 u74 74) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z288,Z5712,Z288,Z288⟩,⟨Z1368,(R Z6771 u101 101),Z1368,Z1368⟩,⟨(R u48 Z2254 48),(R Z7437 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3566⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5974,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6955 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2462 48),(R Z7565 u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3871⟩,⟨⟨(R Z773 u77 77),(R Z6180 u74 74),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1822,(R Z7129 u101 101),Z1822,Z1822⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7772 u101 101) u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5060⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5417,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1209 32),(R Z6516 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2140,(R Z7319 u125 125),Z2140,Z2140⟩,Z3352⟩,⟨⟨(R u5 Z316 5),Z5788,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1400,Z6808,Z1400,Z1400⟩,⟨Z2306,(R Z7458 u77 77),Z2306,Z2306⟩,Z3651⟩,⟨⟨Z563,(R Z6034 u74 74),Z563,Z563⟩,⟨(R u96 Z1606 96),(R Z6996 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),Z7602,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4746⟩,⟨⟨Z923,(R Z6236 u77 77),Z923,Z923⟩,⟨(R u5 Z1875 5),(R (R Z7191 u74 74) u77 77),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7826 u118 118) u125 125),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5117⟩⟩,⟨⟨⟨Z174,Z5558,Z174,Z174⟩,⟨(R u96 Z1245 96),(R Z6584 u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2184 u74 74),(R (R Z7373 u101 101) u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3436⟩,⟨⟨Z353,Z5826,Z353,Z353⟩,⟨(R u32 Z1430 32),(R Z6864 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2361 48),(R (R Z7488 u77 77) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3756⟩,⟨⟨(R u5 Z627 5),(R Z6086 u119 119),(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1652 96),(R (R Z7048 u74 74) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7694,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4861⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z6294 u77 77),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R Z1976 u118 118),(R Z7220 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3101,Z5183⟩⟩,⟨⟨⟨Z193,Z5658,Z193,Z193⟩,⟨Z1316,(R Z6652 u125 125),Z1316,Z1316⟩,⟨Z2227,(R Z7408 u77 77),Z2227,Z2227⟩,Z3503⟩,⟨⟨(R u65 Z452 65),Z5864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u85 Z1503 85),(R Z6915 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2407 48),(R Z7531 u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3832⟩,⟨⟨(R Z721 u77 77),Z6130,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z7078 u77 77) u119 119),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2840,(R Z7727 u119 119),Z2840,Z2840⟩,Z4932⟩,⟨⟨(R u116 Z1028 116),(R Z6342 u77 77),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7255 u74 74),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,(R (R Z3208 u118 118) u125 125),Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5305,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u118 118),Z6422,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2083,(R Z7297 u77 77),Z2083,Z2083⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z293,Z5727,Z293,Z293⟩,⟨Z1377,(R (R Z6785 u77 77) u101 101),Z1377,Z1377⟩,⟨(R u48 Z2261 48),(R Z7442 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3614⟩,⟨⟨Z545,Z5992,Z545,Z545⟩,⟨(R u32 Z1576 32),Z6962,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),(R Z7580 u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6198 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1845,(R (R Z7148 u101 101) u119 119),Z1845,Z1845⟩,⟨(R Z2998 u114 114),(R (R Z7790 u118 118) u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5064⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5476,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),(R Z6532 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,(R Z7327 u118 118),Z2146,Z2146⟩,Z3394⟩,⟨⟨Z333,Z5801,Z333,Z333⟩,⟨Z1406,(R Z6831 u101 101),Z1406,Z1406⟩,⟨Z2314,(R (R (R Z7463 u77 77) u101 101) u118 118),Z2314,Z2314⟩,Z3668⟩,⟨⟨Z573,(R Z6042 u77 77),Z573,Z573⟩,⟨(R u32 Z1629 32),(R Z7004 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R Z7609 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4758⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6252,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1930,(R (R (R Z7197 u74 74) u77 77) u118 118),Z1930,Z1930⟩,(R (R Z3051 u115 115) u121 121),Z5137⟩⟩,⟨⟨⟨Z181,Z5572,Z181,Z181⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6600 u125 125),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2191,(R (R Z7388 u118 118) u119 119),Z2191,Z2191⟩,Z3452⟩,⟨⟨Z374,Z5830,Z374,Z374⟩,⟨(R u96 Z1444 96),Z6887,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2375 112),(R Z7497 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3761⟩,⟨⟨Z634,(R Z6098 u125 125),Z634,Z634⟩,⟨(R u96 Z1656 96),Z7055,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 Z2745 50),(R Z7700 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4897⟩,⟨⟨Z995,(R Z6310 u77 77),Z995,Z995⟩,⟨Z1988,(R Z7238 u74 74),Z1988,Z1988⟩,Z3121,Z5189⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5682,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1335,(R (R Z6686 u118 118) u125 125),Z1335,Z1335⟩,⟨Z2231,(R Z7413 u77 77),Z2231,Z2231⟩,Z3512⟩,⟨⟨Z475,Z5871,Z475,Z475⟩,⟨(R u32 Z1523 32),(R Z6933 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),(R (R Z7541 u101 101) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3856⟩,⟨⟨Z736,(R Z6138 u101 101),Z736,Z736⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7085,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7743 u101 101) u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z4981⟩,⟨⟨Z1036,Z6358,Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R (R Z7264 u74 74) u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3225,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5342,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1175 85),Z6440,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7305 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3328⟩,⟨⟨Z299,Z5738,Z299,Z299⟩,⟨Z1388,(R Z6791 u77 77),Z1388,Z1388⟩,⟨(R u112 Z2275 112),(R Z7446 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3618⟩,⟨⟨Z551,(R Z6012 u118 118),Z551,Z551⟩,⟨(R u32 Z1582 32),Z6968,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),Z7590,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6214 u74 74) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1850 116),(R (R Z7173 u74 74) u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3009,(R (R Z7809 u101 101) u118 118),Z3009,Z3009⟩,Z5069⟩⟩,⟨⟨⟨Z159,Z5499,Z159,Z159⟩,⟨(R u96 Z1229 96),(R Z6550 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2164,(R Z7348 u118 118),Z2164,Z2164⟩,Z3412⟩,⟨⟨Z344,Z5812,Z344,Z344⟩,⟨Z1410,(R Z6843 u118 118),Z1410,Z1410⟩,⟨(R (R Z2344 u77 77) u125 125),(R Z7472 u77 77),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,Z3688⟩,⟨⟨Z600,Z6050,Z600,Z600⟩,⟨(R u96 Z1644 96),(R Z7013 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7615,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z4779⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6262 u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1946,(R (R (R Z7201 u74 74) u77 77) u125 125),Z1946,Z1946⟩,(R Z3077 u52 52),Z5147⟩⟩,⟨⟨⟨Z185,Z5603,Z185,Z185⟩,⟨Z1283,(R (R Z6616 u101 101) u119 119),Z1283,Z1283⟩,⟨Z2205,(R Z7398 u77 77),Z2205,Z2205⟩,Z3462⟩,⟨⟨Z379,Z5837,Z379,Z379⟩,⟨(R u96 Z1451 96),(R Z6896 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2385 112),Z7520,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3813⟩,⟨⟨Z677,Z6108,Z677,Z677⟩,⟨(R u50 Z1724 50),(R Z7068 u77 77),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2754,(R (R Z7708 u101 101) u119 119),Z2754,Z2754⟩,Z4905⟩,⟨⟨(R Z1015 u52 52),(R (R Z6318 u77 77) u101 101),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1994,(R (R Z7243 u74 74) u118 118),Z1994,Z1994⟩,Z3158,Z5203⟩⟩,⟨⟨⟨Z247,Z5686,Z247,Z247⟩,⟨Z1342,(R (R Z6700 u119 119) u125 125),Z1342,Z1342⟩,⟨Z2236,(R (R Z7418 u77 77) u118 118),Z2236,Z2236⟩,Z3533⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z5951 u125 125),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z6938 u77 77) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2433 112),(R (R Z7545 u101 101) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3860⟩,⟨⟨Z740,(R Z6156 u119 119),Z740,Z740⟩,⟨Z1798,Z7092,Z1798,Z1798⟩,⟨Z2959,(R Z7749 u118 118),Z2959,Z2959⟩,Z5007⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z6368,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u48 Z2048 48),(R (R Z7269 u74 74) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3256,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1188 85),Z6494,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7313,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3337⟩,⟨⟨Z309,Z5746,Z309,Z309⟩,⟨Z1396,(R Z6801 u118 118),Z1396,Z1396⟩,⟨(R u112 Z2285 112),(R Z7451 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3644⟩,⟨⟨Z559,Z6022,Z559,Z559⟩,⟨(R u96 Z1602 96),(R Z6988 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),Z7595,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4734⟩,⟨⟨Z883,(R Z6224 u74 74),Z883,Z883⟩,⟨(R u116 Z1858 116),(R (R Z7183 u74 74) u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7817 u101 101) u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5078⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5508,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R Z6570 u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2170,Z7360,Z2170,Z2170⟩,Z3428⟩,⟨⟨(R Z348 u69 69),Z5816,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1419 32),(R (R Z6859 u101 101) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7482 u77 77) u118 118) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3703⟩,⟨⟨(R Z617 u74 74),Z6066,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1648 96),(R Z7028 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2672 116),(R Z7631 u125 125),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4839⟩,⟨⟨Z968,(R Z6280 u119 119),Z968,Z968⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z7212 u74 74),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,(R u116 Z3086 116),Z5160⟩⟩,⟨⟨⟨Z189,Z5638,Z189,Z189⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6636 u118 118),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2219,(R (R Z7403 u77 77) u101 101),Z2219,Z2219⟩,Z3488⟩,⟨⟨Z404,Z5852,Z404,Z404⟩,⟨Z1466,(R Z6907 u74 74),Z1466,Z1466⟩,⟨(R u112 Z2389 112),(R Z7526 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3828⟩,⟨⟨Z694,Z6116,Z694,Z694⟩,⟨Z1753,(R Z7073 u77 77),Z1753,Z1753⟩,⟨Z2797,(R Z7713 u118 118),Z2797,Z2797⟩,Z4916⟩,⟨⟨(R u116 Z1022 116),(R (R Z6330 u77 77) u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2021,(R (R Z7247 u74 74) u125 125),Z2021,Z2021⟩,Z3181,Z5237⟩⟩,⟨⟨⟨Z267,Z5700,Z267,Z267⟩,⟨Z1355,(R Z6723 u101 101),Z1355,Z1355⟩,⟨Z2240,(R (R Z7422 u77 77) u125 125),Z2240,Z2240⟩,Z3559⟩,⟨⟨Z519,Z5960,Z519,Z519⟩,⟨(R u96 Z1549 96),(R Z6943 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),(R (R Z7557 u118 118) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3864⟩,⟨⟨Z748,(R Z6168 u125 125),Z748,Z748⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7102 u118 118),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u50 Z2966 50),(R Z7760 u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z5042⟩,⟨⟨(R Z1116 u21 21),(R Z6388 u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2064 112),(R (R Z7284 u74 74) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3264,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1129 85),Z6410,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2073 112),(R Z7293 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z289,Z5720,Z289,Z289⟩,⟨Z1374,(R Z6779 u77 77),Z1374,Z1374⟩,⟨(R u48 Z2255 48),(R (R Z7439 u77 77) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3572⟩,⟨⟨Z539,Z5978,Z539,Z539⟩,⟨(R u32 Z1573 32),Z6957,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2463 48),(R Z7566 u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3872⟩,⟨⟨(R Z774 u77 77),(R Z6184 u74 74),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1825,(R Z7132 u118 118),Z1825,Z1825⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7774 u101 101),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5061⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5453,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1210 32),(R Z6520 u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2143,Z7322,Z2143,Z2143⟩,Z3357⟩,⟨⟨Z320,Z5791,Z320,Z320⟩,⟨Z1401,Z6809,Z1401,Z1401⟩,⟨Z2310,(R Z7459 u77 77),Z2310,Z2310⟩,Z3656⟩,⟨⟨Z564,(R Z6036 u74 74),Z564,Z564⟩,⟨(R u96 Z1607 96),Z6998,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2483 112),(R Z7605 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4750⟩,⟨⟨Z926,Z6238,Z926,Z926⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7193 u74 74) u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7845 u118 118) u119 119) u125 125),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5126⟩⟩,⟨⟨⟨Z177,Z5560,Z177,Z177⟩,⟨(R u96 Z1247 96),(R Z6588 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2185 u74 74),(R Z7374 u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3437⟩,⟨⟨Z354,Z5827,Z354,Z354⟩,⟨(R u32 Z1431 32),(R Z6875 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2362 48),Z7492,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3758⟩,⟨⟨Z628,(R Z6088 u119 119),Z628,Z628⟩,⟨(R u96 Z1653 96),(R (R Z7049 u74 74) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7695,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4862⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6298 u77 77),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1977,(R (R Z7223 u74 74) u119 119),Z1977,Z1977⟩,Z3108,Z5184⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5661,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1317,(R (R Z6676 u118 118) u119 119),Z1317,Z1317⟩,⟨Z2228,(R Z7409 u77 77),Z2228,Z2228⟩,Z3505⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5865,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1515 u77 77) u125 125),Z6919,(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨(R u48 Z2408 48),(R Z7534 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3852⟩,⟨⟨(R Z723 u74 74),Z6132,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7079 u77 77),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2843,(R Z7731 u125 125),Z2843,Z2843⟩,Z4942⟩,⟨⟨Z1029,(R Z6344 u77 77),Z1029,Z1029⟩,⟨(R Z2028 u119 119),(R (R Z7257 u74 74) u101 101),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3210 u118 118),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5306,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z6424,Z1148,Z1148⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7299 u77 77) u101 101),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3320⟩,⟨⟨(R Z294 u69 69),Z5730,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1380,(R Z6786 u77 77),Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R (R Z7443 u77 77) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3615⟩,⟨⟨Z547,Z5994,Z547,Z547⟩,⟨(R u32 Z1577 32),(R Z6963 u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7583 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6200 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1846,(R Z7149 u101 101),Z1846,Z1846⟩,⟨Z2999,(R (R Z7798 u101 101) u118 118),Z2999,Z2999⟩,Z5066⟩⟩,⟨⟨⟨Z139,Z5480,Z139,Z139⟩,⟨(R u32 Z1218 32),Z6536,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2155,Z7329,Z2155,Z2155⟩,Z3395⟩,⟨⟨Z334,Z5805,Z334,Z334⟩,⟨Z1407,(R Z6834 u118 118),Z1407,Z1407⟩,⟨Z2315,(R (R Z7465 u77 77) u101 101),Z2315,Z2315⟩,Z3672⟩,⟨⟨Z588,(R Z6044 u77 77),Z588,Z588⟩,⟨(R u32 Z1633 32),(R Z7009 u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7610 u101 101),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z4763⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6254,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1931,(R (R (R Z7198 u74 74) u77 77) u119 119),Z1931,Z1931⟩,Z3052,Z5143⟩⟩,⟨⟨⟨Z182,Z5583,Z182,Z182⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6604 u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2200,(R Z7389 u118 118),Z2200,Z2200⟩,Z3454⟩,⟨⟨Z375,Z5831,Z375,Z375⟩,⟨(R u96 Z1445 96),Z6888,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2376 112),Z7512,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3762⟩,⟨⟨(R u5 Z638 5),(R Z6100 u125 125),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1657 96),Z7058,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,Z7702,Z2748,Z2748⟩,Z4900⟩,⟨⟨Z997,(R Z6311 u77 77),Z997,Z997⟩,⟨Z1989,(R Z7239 u74 74),Z1989,Z1989⟩,(R Z3128 u57 57),Z5192⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5683,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1337,(R (R Z6688 u118 118) u125 125),Z1337,Z1337⟩,⟨Z2232,(R Z7414 u77 77),Z2232,Z2232⟩,Z3514⟩,⟨⟨Z478,Z5872,Z478,Z478⟩,⟨(R u32 Z1530 32),(R Z6935 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2429 112),(R (R Z7542 u101 101) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3857⟩,⟨⟨Z737,(R Z6140 u101 101),Z737,Z737⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7087 u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2946,(R Z7745 u101 101),Z2946,Z2946⟩,Z4992⟩,⟨⟨(R u85 Z1070 85),Z6362,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2044 48),(R (R Z7265 u74 74) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3226,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5353,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1177 85),Z6444,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2110,Z7309,Z2110,Z2110⟩,Z3331⟩,⟨⟨Z300,Z5743,Z300,Z300⟩,⟨Z1390,(R (R Z6792 u77 77) u125 125),Z1390,Z1390⟩,⟨(R u112 Z2279 112),(R (R Z7448 u77 77) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3619⟩,⟨⟨Z554,(R Z6014 u119 119),Z554,Z554⟩,⟨(R u96 Z1599 96),Z6982,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R Z7592 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3885⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6216 u74 74) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1852 116),(R Z7175 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3018,(R (R Z7810 u101 101) u118 118),Z3018,Z3018⟩,Z5070⟩⟩,⟨⟨⟨Z160,Z5501,Z160,Z160⟩,⟨(R u96 Z1232 96),(R Z6552 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2165,(R Z7354 u101 101),Z2165,Z2165⟩,Z3418⟩,⟨⟨Z345,Z5813,Z345,Z345⟩,⟨Z1411,Z6845,Z1411,Z1411⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z7479 u77 77) u118 118) u119 119),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,Z3697⟩,⟨⟨(R Z613 u74 74),Z6058,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1645 96),(R Z7014 u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7624 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4794⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6264 u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1950,(R Z7205 u74 74),Z1950,Z1950⟩,(R Z3078 u52 52),Z5150⟩⟩,⟨⟨⟨Z186,Z5610,Z186,Z186⟩,⟨Z1286,(R Z6624 u101 101),Z1286,Z1286⟩,⟨Z2209,(R Z7400 u77 77),Z2209,Z2209⟩,Z3464⟩,⟨⟨Z380,Z5843,Z380,Z380⟩,⟨(R u96 Z1452 96),Z6898,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2386 112),(R Z7521 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3821⟩,⟨⟨Z678,(R Z6110 u77 77),Z678,Z678⟩,⟨(R u50 Z1726 50),(R Z7069 u77 77),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2758 u53 53),(R Z7709 u101 101),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z4910⟩,⟨⟨Z1017,(R (R Z6320 u77 77) u101 101),Z1017,Z1017⟩,⟨Z1996,(R (R Z7244 u74 74) u119 119),Z1996,Z1996⟩,Z3163,Z5211⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5692,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1348,(R Z6710 u125 125),Z1348,Z1348⟩,⟨Z2237,(R (R Z7419 u77 77) u119 119),Z2237,Z2237⟩,Z3553⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5954,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1535 32),(R Z6939 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2434 112),(R Z7547 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3861⟩,⟨⟨Z741,Z6162,Z741,Z741⟩,⟨Z1800,(R Z7094 u125 125),Z1800,Z1800⟩,⟨(R u50 Z2960 50),Z7751,(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z5014⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6371 u101 101),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2050 48),(R (R Z7270 u74 74) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3258 u119 119) u125 125),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,Z6500,Z1191,Z1191⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7315 u118 118),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3339⟩,⟨⟨Z310,Z5749,Z310,Z310⟩,⟨Z1397,Z6803,Z1397,Z1397⟩,⟨(R u112 Z2287 112),(R (R Z7452 u77 77) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3645⟩,⟨⟨Z560,(R Z6026 u125 125),Z560,Z560⟩,⟨(R u96 Z1603 96),(R Z6991 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),(R Z7596 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4740⟩,⟨⟨(R u50 Z898 50),(R Z6226 u74 74),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1860 116),(R Z7185 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3031,(R (R Z7823 u118 118) u119 119),Z3031,Z3031⟩,Z5083⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5511,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R Z6572 u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2176,(R Z7365 u118 118),Z2176,Z2176⟩,Z3430⟩,⟨⟨(R Z349 u69 69),Z5823,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1420 32),(R Z6860 u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),(R (R Z7483 u77 77) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3704⟩,⟨⟨(R u5 Z620 5),(R Z6070 u101 101),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1649 96),(R Z7029 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2673 116),(R Z7689 u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4848⟩,⟨⟨Z979,Z6284,Z979,Z979⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7217 u74 74),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,(R u116 Z3087 116),Z5164⟩⟩,⟨⟨⟨Z190,Z5645,Z190,Z190⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6640 u119 119),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2223,(R Z7404 u77 77),Z2223,Z2223⟩,Z3498⟩,⟨⟨Z405,Z5856,Z405,Z405⟩,⟨Z1485,(R (R Z6909 u74 74) u101 101),Z1485,Z1485⟩,⟨(R u48 Z2402 48),Z7528,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3829⟩,⟨⟨Z695,Z6118,Z695,Z695⟩,⟨Z1756,(R (R Z7074 u77 77) u101 101),Z1756,Z1756⟩,⟨Z2807,Z7715,Z2807,Z2807⟩,Z4921⟩,⟨⟨(R u116 Z1024 116),(R (R Z6332 u77 77) u118 118),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7249 u74 74) u101 101),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3182,Z5242⟩⟩,⟨⟨⟨Z284,Z5704,Z284,Z284⟩,⟨(R Z1356 u74 74),(R (R Z6749 u74 74) u77 77),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2241,(R Z7434 u77 77),Z2241,Z2241⟩,Z3560⟩,⟨⟨Z522,(R Z5964 u74 74),Z522,Z522⟩,⟨(R u96 Z1556 96),(R Z6944 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R Z7558 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3866⟩,⟨⟨Z749,(R Z6172 u74 74),Z749,Z749⟩,⟨(R (R Z1815 u97 97) u115 115),Z7118,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2984,(R Z7761 u118 118),Z2984,Z2984⟩,Z5053⟩,⟨⟨Z1121,Z6392,Z1121,Z1121⟩,⟨(R u112 Z2065 112),(R (R Z7285 u74 74) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z6416,Z1133,Z1133⟩,⟨(R u112 Z2074 112),(R Z7294 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z290,Z5723,Z290,Z290⟩,⟨Z1375,(R Z6782 u77 77),Z1375,Z1375⟩,⟨(R u48 Z2259 48),(R (R Z7440 u77 77) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3589⟩,⟨⟨Z541,Z5980,Z541,Z541⟩,⟨(R u32 Z1574 32),(R Z6958 u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2465 48),Z7578,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3874⟩,⟨⟨Z775,(R Z6194 u74 74),Z775,Z775⟩,⟨Z1827,Z7134,Z1827,Z1827⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7777 u118 118),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5062⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5459,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1212 32),Z6524,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,Z7323,Z2144,Z2144⟩,Z3363⟩,⟨⟨Z331,Z5794,Z331,Z331⟩,⟨Z1402,(R Z6810 u101 101),Z1402,Z1402⟩,⟨Z2312,(R (R Z7460 u77 77) u125 125),Z2312,Z2312⟩,Z3660⟩,⟨⟨Z565,Z6038,Z565,Z565⟩,⟨(R u96 Z1608 96),Z6999,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),(R (R Z7607 u101 101) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4751⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6240,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1924,(R (R (R Z7194 u74 74) u77 77) u101 101),Z1924,Z1924⟩,⟨(R Z3048 u121 121),(R (R Z7847 u118 118) u125 125),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5128⟩⟩,⟨⟨⟨Z179,Z5561,Z179,Z179⟩,⟨Z1254,Z6592,Z1254,Z1254⟩,⟨(R Z2188 u74 74),(R Z7375 u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3439⟩,⟨⟨Z356,Z5828,Z356,Z356⟩,⟨(R u32 Z1432 32),(R (R Z6877 u118 118) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2363 48),(R Z7493 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3759⟩,⟨⟨(R u5 Z632 5),Z6090,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1654 96),(R Z7051 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7696 u125 125),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4863⟩,⟨⟨Z989,(R Z6300 u77 77),Z989,Z989⟩,⟨Z1978,(R Z7224 u74 74),Z1978,Z1978⟩,Z3109,Z5185⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5679,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1327,(R Z6680 u118 118),Z1327,Z1327⟩,⟨Z2229,(R (R Z7410 u77 77) u125 125),Z2229,Z2229⟩,Z3506⟩,⟨⟨Z471,Z5868,Z471,Z471⟩,⟨(R u32 Z1521 32),(R Z6927 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2410 48),(R Z7538 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3854⟩,⟨⟨Z724,Z6134,Z724,Z724⟩,⟨Z1765,Z7082,Z1765,Z1765⟩,⟨(R Z2865 u52 52),(R Z7736 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4947⟩,⟨⟨(R u116 Z1030 116),(R (R Z6346 u77 77) u125 125),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R Z7260 u74 74) u118 118),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3211,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5309,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R Z6432 u118 118),Z1155,Z1155⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7302 u77 77) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3322⟩,⟨⟨(R Z296 u69 69),Z5731,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1381,(R (R Z6788 u77 77) u118 118),Z1381,Z1381⟩,⟨(R u112 Z2273 112),(R Z7444 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3616⟩,⟨⟨Z548,Z5996,Z548,Z548⟩,⟨(R u32 Z1578 32),Z6964,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),Z7588,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6202 u74 74) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1847 116),(R Z7150 u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3005,(R Z7800 u101 101),Z3005,Z3005⟩,Z5067⟩⟩,⟨⟨⟨Z141,Z5487,Z141,Z141⟩,⟨(R u32 Z1219 32),(R Z6540 u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,Z7343,Z2156,Z2156⟩,Z3397⟩,⟨⟨Z336,Z5807,Z336,Z336⟩,⟨Z1408,(R Z6835 u119 119),Z1408,Z1408⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z7466 u77 77) u101 101),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3675⟩,⟨⟨Z590,Z6046,Z590,Z590⟩,⟨(R u32 Z1642 32),(R (R Z7011 u101 101) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7611 u101 101) u125 125),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z4773⟩,⟨⟨Z936,Z6256,Z936,Z936⟩,⟨Z1934,(R (R Z7199 u74 74) u77 77),Z1934,Z1934⟩,(R Z3073 u52 52),Z5145⟩⟩,⟨⟨⟨Z183,Z5586,Z183,Z183⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6610 u101 101) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R Z7390 u118 118),Z2203,Z2203⟩,Z3456⟩,⟨⟨Z377,Z5834,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6891,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2377 112),(R Z7514 u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3763⟩,⟨⟨Z671,(R Z6102 u74 74),Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z7063 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,(R Z7705 u101 101),Z2749,Z2749⟩,Z4903⟩,⟨⟨Z1001,(R Z6314 u77 77),Z1001,Z1001⟩,⟨Z1990,(R (R Z7240 u74 74) u101 101),Z1990,Z1990⟩,(R (R Z3130 u53 53) u57 57),Z5197⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5684,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1338,(R Z6692 u119 119),Z1338,Z1338⟩,⟨Z2234,(R (R Z7415 u77 77) u101 101),Z2234,Z2234⟩,Z3515⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5874,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6936 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R Z7543 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3858⟩,⟨⟨Z738,Z6142,Z738,Z738⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7088,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2957 50),(R Z7746 u101 101),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4993⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z6364,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u48 Z2045 48),(R (R (R Z7267 u74 74) u101 101) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3228,Z5264⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5362,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1180,(R Z6446 u125 125),Z1180,Z1180⟩,⟨Z2113,Z7310,Z2113,Z2113⟩,Z3333⟩,⟨⟨(R u5 Z302 5),Z5744,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1394,(R Z6798 u101 101),Z1394,Z1394⟩,⟨(R u112 Z2280 112),(R (R Z7449 u77 77) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3620⟩,⟨⟨Z557,(R Z6016 u119 119),Z557,Z557⟩,⟨(R u96 Z1600 96),(R Z6984 u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R Z7593 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3886⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6218 u74 74) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1854 116),(R Z7179 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7811 u101 101) u118 118) u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5071⟩⟩,⟨⟨⟨Z161,Z5502,Z161,Z161⟩,⟨(R u96 Z1235 96),Z6560,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2167,(R Z7357 u118 118),Z2167,Z2167⟩,Z3424⟩,⟨⟨Z346,Z5814,Z346,Z346⟩,⟨Z1412,(R Z6851 u118 118),Z1412,Z1412⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R Z7480 u77 77) u118 118),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,Z3699⟩,⟨⟨(R Z614 u74 74),Z6062,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1646 96),(R (R Z7015 u101 101) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7625 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z4818⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6268,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1963,(R (R Z7207 u74 74) u101 101),Z1963,Z1963⟩,(R u116 Z3080 116),Z5152⟩⟩,⟨⟨⟨Z187,Z5624,Z187,Z187⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6628 u101 101) u125 125),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2217,(R Z7401 u77 77),Z2217,Z2217⟩,Z3465⟩,⟨⟨Z382,Z5845,Z382,Z382⟩,⟨(R u96 Z1457 96),(R Z6904 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2387 112),(R Z7523 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3823⟩,⟨⟨Z688,(R Z6112 u77 77),Z688,Z688⟩,⟨Z1749,(R Z7071 u77 77),Z1749,Z1749⟩,⟨Z2795,(R Z7710 u101 101),Z2795,Z2795⟩,Z4911⟩,⟨⟨Z1018,(R Z6322 u77 77),Z1018,Z1018⟩,⟨Z2001,(R Z7245 u74 74),Z2001,Z2001⟩,Z3175,Z5217⟩⟩,⟨⟨⟨Z261,Z5693,Z261,Z261⟩,⟨Z1351,(R Z6712 u125 125),Z1351,Z1351⟩,⟨Z2238,(R Z7420 u77 77),Z2238,Z2238⟩,Z3555⟩,⟨⟨Z512,Z5956,Z512,Z512⟩,⟨(R u96 Z1546 96),(R (R Z6941 u77 77) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),Z7550,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3862⟩,⟨⟨Z742,Z6164,Z742,Z742⟩,⟨Z1809,Z7097,Z1809,Z1809⟩,⟨Z2962,(R Z7753 u125 125),Z2962,Z2962⟩,Z5016⟩,⟨⟨Z1095,(R Z6382 u118 118),Z1095,Z1095⟩,⟨(R u112 Z2058 112),(R (R (R Z7271 u74 74) u101 101) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3260 u125 125),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5389,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u119 119),(R Z6504 u101 101),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7317,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3341⟩,⟨⟨(R u5 Z314 5),Z5752,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1398,Z6804,Z1398,Z1398⟩,⟨Z2295,(R (R Z7453 u77 77) u101 101),Z2295,Z2295⟩,Z3647⟩,⟨⟨Z561,Z6030,Z561,Z561⟩,⟨(R u96 Z1604 96),Z6992,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R Z7597 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4741⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6230 u74 74) u125 125),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u116 Z1863 116),(R Z7186 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z3032,(R Z7824 u118 118),Z3032,Z3032⟩,Z5097⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5554,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z6576,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2179,Z7368,Z2179,Z2179⟩,Z3433⟩,⟨⟨(R Z350 u69 69),Z5824,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),(R Z6861 u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2352 48),(R Z7486 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3706⟩,⟨⟨Z621,Z6074,Z621,Z621⟩,⟨(R u96 Z1650 96),(R (R Z7030 u118 118) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2674 116),(R Z7692 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4849⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6288,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z7218 u74 74),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R u116 Z3092 116),Z5171⟩⟩,⟨⟨⟨Z191,Z5649,Z191,Z191⟩,⟨Z1307,Z6646,Z1307,Z1307⟩,⟨Z2224,(R (R Z7406 u77 77) u118 118),Z2224,Z2224⟩,Z3500⟩,⟨⟨(R u65 Z446 65),Z5859,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1488 u21 21),(R (R Z6912 u74 74) u118 118),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2403 48),Z7529,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3830⟩,⟨⟨Z697,Z6120,Z697,Z697⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7075 u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7724 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4926⟩,⟨⟨(R u116 Z1025 116),(R (R Z6334 u77 77) u119 119),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z2025 u101 101),(R (R Z7252 u74 74) u118 118),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3184,Z5253⟩⟩,⟨⟨⟨Z285,Z5706,Z285,Z285⟩,⟨(R Z1359 u74 74),(R (R Z6759 u74 74) u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2248 48),(R Z7435 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3561⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5968,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z6948,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),(R Z7559 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3868⟩,⟨⟨Z767,(R (R Z6174 u74 74) u77 77),Z767,Z767⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7120 u101 101),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2985,(R (R Z7762 u118 118) u125 125),Z2985,Z2985⟩,Z5056⟩,⟨⟨(R u85 Z1122 85),(R Z6398 u125 125),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2067 112),(R (R (R Z7286 u74 74) u118 118) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z5304,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1138,(R Z6420 u101 101),Z1138,Z1138⟩,⟨(R u112 Z2076 112),(R Z7296 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z291,Z5724,Z291,Z291⟩,⟨Z1376,(R Z6784 u77 77),Z1376,Z1376⟩,⟨(R u48 Z2260 48),(R Z7441 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3613⟩,⟨⟨Z542,Z5990,Z542,Z542⟩,⟨(R u32 Z1575 32),Z6961,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),Z7579,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3875⟩,⟨⟨Z777,(R Z6196 u74 74),Z777,Z777⟩,⟨(R Z1844 u52 52),(R (R Z7147 u101 101) u118 118),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7788 u118 118),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5063⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5473,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1215 32),Z6528,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,(R Z7324 u101 101),Z2145,Z2145⟩,Z3393⟩,⟨⟨Z332,Z5797,Z332,Z332⟩,⟨Z1404,Z6829,Z1404,Z1404⟩,⟨Z2313,(R (R Z7461 u77 77) u101 101),Z2313,Z2313⟩,Z3665⟩,⟨⟨Z567,Z6040,Z567,Z567⟩,⟨(R u32 Z1628 32),(R Z7001 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),(R (R Z7608 u101 101) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4752⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6244,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1925,(R (R Z7195 u74 74) u77 77),Z1925,Z1925⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7848 u118 118) u125 125),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5132⟩⟩,⟨⟨⟨Z180,Z5565,Z180,Z180⟩,⟨Z1255,Z6596,Z1255,Z1255⟩,⟨Z2189,(R (R Z7376 u101 101) u125 125),Z2189,Z2189⟩,Z3451⟩,⟨⟨Z359,Z5829,Z359,Z359⟩,⟨(R u96 Z1440 96),(R Z6886 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2364 48),(R Z7496 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3760⟩,⟨⟨(R u5 Z633 5),Z6094,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1655 96),Z7054,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7697 u101 101),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4875⟩,⟨⟨Z992,(R Z6306 u77 77),Z992,Z992⟩,⟨Z1983,(R Z7225 u74 74),Z1983,Z1983⟩,Z3115,Z5186⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5681,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1333,(R Z6684 u118 118),Z1333,Z1333⟩,⟨Z2230,(R Z7412 u77 77),Z2230,Z2230⟩,Z3510⟩,⟨⟨Z472,Z5870,Z472,Z472⟩,⟨(R u32 Z1522 32),(R Z6932 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),(R Z7539 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3855⟩,⟨⟨Z735,Z6136,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),Z7084,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2866 u52 52),(R Z7741 u101 101),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4971⟩,⟨⟨(R u116 Z1031 116),(R (R Z6348 u77 77) u125 125),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2038 48),(R Z7262 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3222,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5312,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z6436 u119 119),Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7304 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3326⟩,⟨⟨(R Z298 u69 69),Z5733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1385,(R Z6790 u77 77),Z1385,Z1385⟩,⟨(R u112 Z2274 112),(R (R Z7445 u77 77) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3617⟩,⟨⟨Z550,Z6002,Z550,Z550⟩,⟨(R u32 Z1580 32),(R Z6966 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),(R Z7589 u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6208 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1848,(R Z7164 u118 118),Z1848,Z1848⟩,⟨Z3006,(R (R (R Z7808 u101 101) u118 118) u119 119),Z3006,Z3006⟩,Z5068⟩⟩,⟨⟨⟨Z158,Z5489,Z158,Z158⟩,⟨(R u32 Z1221 32),Z6544,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2162,(R Z7345 u101 101),Z2162,Z2162⟩,Z3399⟩,⟨⟨Z343,Z5809,Z343,Z343⟩,⟨Z1409,Z6837,Z1409,Z1409⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7469 u77 77) u118 118),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3677⟩,⟨⟨Z591,Z6048,Z591,Z591⟩,⟨(R u96 Z1643 96),(R (R Z7012 u101 101) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7613 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4774⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6260,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1943,(R (R Z7200 u74 74) u77 77),Z1943,Z1943⟩,Z3075,Z5146⟩⟩,⟨⟨⟨Z184,Z5597,Z184,Z184⟩,⟨Z1281,(R (R Z6612 u101 101) u118 118),Z1281,Z1281⟩,⟨Z2204,(R (R Z7391 u118 118) u125 125),Z2204,Z2204⟩,Z3460⟩,⟨⟨Z378,Z5836,Z378,Z378⟩,⟨(R u96 Z1450 96),(R Z6893 u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2378 112),(R Z7517 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3764⟩,⟨⟨Z676,(R Z6104 u74 74),Z676,Z676⟩,⟨Z1712,Z7065,Z1712,Z1712⟩,⟨Z2750,(R (R Z7707 u101 101) u118 118),Z2750,Z2750⟩,Z4904⟩,⟨⟨(R Z1014 u52 52),(R Z6316 u77 77),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1993,(R Z7241 u74 74),Z1993,Z1993⟩,(R (R Z3131 u53 53) u57 57),Z5198⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z5685,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨Z1340,(R Z6696 u119 119),Z1340,Z1340⟩,⟨Z2235,(R Z7416 u77 77),Z2235,Z2235⟩,Z3528⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z5934 u118 118),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6937 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2432 112),(R Z7544 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3859⟩,⟨⟨Z739,(R Z6152 u118 118),Z739,Z739⟩,⟨Z1796,(R Z7090 u118 118),Z1796,Z1796⟩,⟨Z2958,(R (R Z7747 u101 101) u125 125),Z2958,Z2958⟩,Z5001⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z6366,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u48 Z2047 48),(R (R (R Z7268 u74 74) u101 101) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3234,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5363,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1186 85),(R Z6448 u125 125),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7312 u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3335⟩,⟨⟨Z308,Z5745,Z308,Z308⟩,⟨Z1395,Z6799,Z1395,Z1395⟩,⟨(R u112 Z2281 112),(R Z7450 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3642⟩,⟨⟨Z558,Z6020,Z558,Z558⟩,⟨(R u96 Z1601 96),(R Z6987 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),Z7594,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4733⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6220 u74 74) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1856 116),(R (R Z7180 u74 74) u101 101),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7813 u101 101) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5072⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5505,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z6564,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2168,Z7359,Z2168,Z2168⟩,Z3427⟩,⟨⟨(R Z347 u69 69),Z5815,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1414 32),(R (R Z6858 u101 101) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R Z7481 u77 77) u118 118),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,Z3701⟩,⟨⟨Z616,Z6064,Z616,Z616⟩,⟨(R u96 Z1647 96),(R Z7017 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2671 116),(R Z7627 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4828⟩,⟨⟨Z967,(R Z6276 u118 118),Z967,Z967⟩,⟨Z1968,(R (R Z7210 u74 74) u118 118),Z1968,Z1968⟩,Z3082,Z5157⟩⟩,⟨⟨⟨Z188,Z5630,Z188,Z188⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6634 u118 118),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2218,(R Z7402 u77 77),Z2218,Z2218⟩,Z3467⟩,⟨⟨Z403,Z5849,Z403,Z403⟩,⟨(R u96 Z1458 96),(R Z6906 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2388 112),Z7524,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3827⟩,⟨⟨Z689,Z6114,Z689,Z689⟩,⟨Z1751,(R Z7072 u77 77),Z1751,Z1751⟩,⟨Z2796,(R (R Z7711 u101 101) u125 125),Z2796,Z2796⟩,Z4915⟩,⟨⟨(R u116 Z1019 116),(R Z6324 u77 77),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2010,(R Z7246 u74 74),Z2010,Z2010⟩,Z3177,Z5236⟩⟩,⟨⟨⟨Z262,Z5697,Z262,Z262⟩,⟨(R Z1354 u74 74),(R Z6716 u77 77),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2239,(R Z7421 u77 77),Z2239,Z2239⟩,Z3557⟩,⟨⟨Z518,Z5958,Z518,Z518⟩,⟨(R u96 Z1547 96),(R (R Z6942 u77 77) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),(R Z7551 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3863⟩,⟨⟨Z746,(R Z6166 u125 125),Z746,Z746⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7099 u101 101),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2965,(R (R Z7759 u118 118) u119 119),Z2965,Z2965⟩,Z5028⟩,⟨⟨Z1114,(R Z6384 u118 118),Z1114,Z1114⟩,⟨(R u112 Z2061 112),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3261 u119 119) u125 125),Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5414,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1203 32),(R Z6514 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,Z7318,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R u5 Z315 5),Z5785,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1399,(R Z6805 u125 125),Z1399,Z1399⟩,⟨Z2303,(R (R Z7456 u77 77) u118 118),Z2303,Z2303⟩,Z3649⟩,⟨⟨Z562,Z6032,Z562,Z562⟩,⟨(R u96 Z1605 96),(R Z6993 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R Z7600 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4744⟩,⟨⟨Z920,(R Z6234 u77 77),Z920,Z920⟩,⟨Z1866,(R (R Z7188 u74 74) u77 77),Z1866,Z1866⟩,⟨Z3035,(R Z7825 u118 118),Z3035,Z3035⟩,Z5105⟩⟩,⟨⟨⟨Z173,Z5557,Z173,Z173⟩,⟨(R u96 Z1244 96),(R Z6582 u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2183,(R (R Z7372 u101 101) u118 118),Z2183,Z2183⟩,Z3434⟩,⟨⟨(R Z352 u69 69),Z5825,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1426 32),(R (R Z6862 u101 101) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2360 48),(R (R Z7487 u77 77) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3708⟩,⟨⟨Z622,(R Z6084 u118 118),Z622,Z622⟩,⟨(R u96 Z1651 96),(R (R Z7045 u74 74) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7693 u119 119),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4854⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6290 u125 125),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z7219 u74 74) u101 101),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,(R u116 Z3093 116),Z5178⟩⟩,⟨⟨⟨Z192,Z5652,Z192,Z192⟩,⟨Z1315,Z6648,Z1315,Z1315⟩,⟨Z2226,(R (R Z7407 u77 77) u119 119),Z2226,Z2226⟩,Z3501⟩,⟨⟨(R u65 Z447 65),Z5862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1497 85),(R Z6914 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2404 48),(R Z7530 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3831⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6128,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z7077 u77 77) u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7725 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4927⟩,⟨⟨Z1027,(R (R Z6336 u77 77) u119 119),Z1027,Z1027⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z7254 u74 74),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,(R (R Z3206 u118 118) u125 125),Z5257⟩⟩,⟨⟨⟨Z287,Z5707,Z287,Z287⟩,⟨Z1360,(R Z6764 u77 77),Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R (R Z7436 u77 77) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3564⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5970 u77 77),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6951 u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R (R Z7560 u118 118) u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3869⟩,⟨⟨Z768,(R Z6178 u74 74),Z768,Z768⟩,⟨Z1818,(R Z7123 u118 118),Z1818,Z1818⟩,⟨Z2988,(R (R Z7771 u101 101) u118 118),Z2988,Z2988⟩,Z5058⟩,⟨⟨(R u85 Z1126 85),(R Z6400 u125 125),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2070 112),(R Z7290 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24845 ok24845)
