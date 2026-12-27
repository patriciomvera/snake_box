import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37480 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3342715) (lf 8560199067492894195748) (lf 1138823)) (node (lf 97318390292645) (lf 9298140907827865796680) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263389532298) (lf 17247977588) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584177088541573166) (lf 882783600478027790) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 918828892453707914) (lf 6420241649148895789096) (lf 1062942978735964202) (lf 918828892453707914)) (node (lf 11879702701) (lf 9372063014101892137072) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 84671523094536) (lf 5436465229) (lf 5436465229)) (node (lf 13946306041455445885018) (lf 909818394126663718) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120409073885339) (lf 9371873825534146887724) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550758555) (lf 141296774594574) (lf 12550758555) (lf 12550758555)) (node (lf 14564368537) (lf 738671712144752652) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 11141021734) (lf 3440925) (lf 3440925))) (node (node (lf 819750800968704134) (lf 9372062981116543303732) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1459212463857270853) (lf 1157554857613033508) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 8707754992490189996044) (lf 1810649) (lf 1810649)) (node (lf 3490125) (lf 882798995788300330) (lf 3490125) (lf 3490125)))) (node (node (node (lf 84122371432583) (lf 9371765723749927010320) (lf 90168141725732) (lf 84122371432583)) (node (lf 6936768500368374268044) (lf 9150666036628746534988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 666610819303325704) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991999184944) (lf 1044913186661007374) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 113810124955783) (lf 9297996775047603634216) (lf 8781713136357328388164) (lf 113810124955783)) (node (lf 64325255864357) (lf 1157515273314795528) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432081) (lf 7453250292487068925960) (lf 14027432081) (lf 14027432081)) (node (lf 115457138711704186634747998) (lf 1044943975134068806) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 121506572230797) (lf 8855274920576303972398) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 11408850977) (lf 12685058221) (lf 12685058221)) (node (lf 122060489179290) (lf 111060070252556) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457321) (lf 130855037943876) (lf 3457321) (lf 3457321))) (node (node (lf 89464347826477860678582280) (lf 9150666024534118629430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211393167559) (lf 1071947979437228070) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098120) (lf 84672328613902) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440993) (lf 108861986865222) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10403029131) (lf 9371765728147973521432) (lf 8781695105466144456742) (lf 10403029131)) (node (lf 97318524510375) (lf 9372026966613175435342) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 747678911131074568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867061) (lf 13154549828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 8043744278822639026216) (lf 108859839381574) (lf 79724190736521)) (node (lf 65425170161703) (lf 141297580081164) (lf 65425170161703) (lf 65425170161703)) (node (lf 120960776315076) (lf 891787501197901832) (lf 120960776315076) (lf 120960776315076)) (node (lf 3187075) (lf 9933111412) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609742) (lf 8043708253324154880046) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325103) (lf 2105460) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 84671791546380) (lf 16980353229) (lf 16980353229)) (node (lf 3359035) (lf 13556990026) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160329) (lf 9298086856935755857978) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 1157552660737228868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 111060204470286) (lf 7449960491) (lf 7449960491)) (node (lf 3244397) (lf 10335764596) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1207006483456327693) (lf 8043708243428550230044) (lf 8781541985277836836906) (lf 1207006483456327693)) (node (lf 7010555477762724118670) (lf 9372081013107238862932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 108860778528776) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393833) (lf 10335977588) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 9297978762848117375020) (lf 129750560309356) (lf 1253401)) (node (lf 12416622761) (lf 9529729038) (lf 12416622761) (lf 12416622761)) (node (lf 14899929286) (lf 74774978936840) (lf 14899929286) (lf 14899929286)) (node (lf 3293453) (lf 107763145932836) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447624741) (lf 9150666020136072118318) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564833) (lf 10335731745) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 747674511876603916) (lf 14967038159) (lf 14967038159)) (node (lf 3211591) (lf 747687708432056356) (lf 3211591) (lf 3211591))) (node (node (lf 102815948431499) (lf 9150503904843137646664) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 141300801110090) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845393964) (lf 738668412133474318) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3309941) (lf 765702104391434276) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 13355786375) (lf 3506557) (lf 909817292870205476) (lf 13355786375)) (node (lf 95119232770189) (lf 9372026963314640552008) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 76974940848136) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191861423) (lf 8781541969884674048014) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43432789811215) (lf 8855220874082240544808) (lf 93466408157226) (lf 43432789811215)) (node (lf 11879686313) (lf 141298653020193) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 7231862342004387381256) (lf 5436448841) (lf 5436448841)) (node (lf 68727732084845) (lf 891806194640404522) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981871590655615114) (lf 9298239971626505338924) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094124061) (lf 141300532936774) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 1044916486806503436) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3522847) (lf 108863060230186) (lf 3522847) (lf 3522847))) (node (node (lf 100067236438150) (lf 9150485880549023481910) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111747322053) (lf 90168141053985) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 891789700221157388) (lf 1777873) (lf 1777873)) (node (lf 3227987) (lf 1071950180138205226) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110511187370119) (lf 9150485859658302554128) (lf 765703204305715238) (lf 110511187370119)) (node (lf 1433647) (lf 9372062994310682837068) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 7231763262812585050120) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107241) (lf 1062927585170522126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600770206283894702214) (lf 7896107275837910876200) (lf 107760327770180) (lf 7600770206283894702214)) (node (lf 1387172460931514421) (lf 1157533965012746248) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6107619413) (lf 765686711362863112) (lf 6107619413) (lf 6107619413)) (node (lf 140754603065566) (lf 108861584228422) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 8117414157133615939724) (lf 7822320302841473335342) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 13154656324) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 9396191244) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 111063962566726) (lf 3195179) (lf 3195179))) (node (node (lf 92919941079177) (lf 7896107285733515526202) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570236615) (lf 141298385240102) (lf 117661570236615) (lf 117661570236615)) (node (lf 132506789159081) (lf 1044916486940721166) (lf 132506789159081) (lf 132506789159081)) (node (lf 3539297) (lf 1062977065743908968) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476787339) (lf 9372062965723380514840) (lf 1062940779712708646) (lf 11476787339)) (node (lf 131403519221927) (lf 9150548947436481200212) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 909808497716707336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675407239156768820) (lf 15838904428) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7674566190327676371080) (lf 9298140890235679752232) (lf 8781713139655863271498) (lf 7674566190327676371080)) (node (lf 104465954168998) (lf 1157518572118163468) (lf 104465954168998) (lf 104465954168998)) (node (lf 990910679573102740) (lf 909801899438981128) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3350935) (lf 11409768490) (lf 3350935) (lf 3350935))) (node (node (lf 270361) (lf 9371873826633658515502) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 2105466) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 7231862344203410636812) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 15570223208) (lf 3440961) (lf 3440961))) (node (node (lf 8560118005452542083208) (lf 9150548933142830039098) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 141300398473284) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 9530408974) (lf 1941613) (lf 1941613)) (node (lf 3244399) (lf 7453232293481722200100) (lf 3244399) (lf 3244399)))) (node (node (node (lf 95117487743115) (lf 9372080982320913285148) (lf 8560199070791429079082) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 9371927891819419615318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 130851011411976) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955257345633878072) (lf 765702106538917924) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774792) (lf 9297996777246626889772) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622825) (lf 1157515273717448718) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 6272532573176966791180) (lf 5973401625) (lf 5973401625)) (node (lf 3293455) (lf 129753378816036) (lf 3293455) (lf 3293455))) (node (node (lf 11544101029) (lf 9372062977818008420398) (lf 11544101029) (lf 11544101029)) (node (lf 1548449) (lf 10335821946) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 8560054939110678544396) (lf 14966972575) (lf 14966972575)) (node (lf 3342663) (lf 1044925283839049764) (lf 3342663) (lf 3342663))) (node (node (lf 102266125508746) (lf 8855365006862502707272) (lf 102266125508746) (lf 102266125508746)) (node (lf 58829979623499) (lf 1157555961688080488) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573168812) (lf 7305676343195658960910) (lf 138554573168812) (lf 138554573168812)) (node (lf 3277175) (lf 7453367401470543560740) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 891803995215036551) (lf 9371648630159615164432) (lf 8781713118765142343716) (lf 891803995215036551)) (node (lf 130303739125901) (lf 8855365009061525962828) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 7305541231908302716936) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788145326) (lf 8560199055398266290190) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1216014783430656015) (lf 7600878305864728363048) (lf 8781541999571487998020) (lf 1216014783430656015)) (node (lf 16174686377) (lf 17247928353) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 738665113598590984) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792889672658419772) (lf 891820488291565636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 7822230230848925761582) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 17248190580) (lf 8389107765) (lf 8389107765)) (node (lf 8255135819) (lf 81373256663052) (lf 8255135819) (lf 8255135819)) (node (lf 3309861) (lf 130853293113386) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 7896134305132256542774) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228750533) (lf 765703206922960934) (lf 14228750533) (lf 14228750533)) (node (lf 1712289) (lf 8707908114877520871436) (lf 1712289) (lf 1712289)) (node (lf 3391829) (lf 891820488694218820) (lf 3391829) (lf 3391829)))) (node (node (node (lf 110512261177481) (lf 8043735258429244735504) (lf 8781532975879558823974) (lf 110512261177481)) (node (lf 34637770743847) (lf 9150548944137946316878) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 8707502788712033533960) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 1071934784559497230) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600842271574514024582) (lf 9371864816135868874792) (lf 909835984165224518) (lf 7600842271574514024582)) (node (lf 12685058213) (lf 1157555955245629448) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596500) (lf 8781532959386884407304) (lf 185823505596500) (lf 185823505596500)) (node (lf 1056895) (lf 111060607516746) (lf 1056895) (lf 1056895))) (node (node (lf 10551960982613844549646) (lf 9371846805035894243374) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228341791) (lf 17248632906) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 747682209934393356) (lf 8389369885) (lf 8389369885)) (node (lf 3326251) (lf 13288505414) (lf 3326251) (lf 3326251))) (node (node (lf 101716168335497) (lf 9371846811632964010042) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1157552658992398378) (lf 1646665) (lf 1646665)) (node (lf 136355079848104) (lf 81373390880782) (lf 136355079848104) (lf 136355079848104)) (node (lf 3260771) (lf 1071986464021921900) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13624500363) (lf 9371720694350722990108) (lf 7453367404769078444074) (lf 13624500363)) (node (lf 131403384971431) (lf 9150566961834990714964) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 81372988211208) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511223) (lf 1212538) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99516339658901) (lf 9298275998224501112872) (lf 1071967769908330570) (lf 99516339658901)) (node (lf 3825639465) (lf 891789700690919436) (lf 3825639465) (lf 3825639465)) (node (lf 7986733143) (lf 1044909888126124040) (lf 7986733143) (lf 7986733143)) (node (lf 3514795) (lf 15570518120) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 9298113871936450363438) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 108861986488353) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 738667312487628812) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 15838658668) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 9150566947541339553850) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 1157554859894734918) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 765696608578125838) (lf 59930564993069) (lf 59930564993069)) (node (lf 3408241) (lf 747687706016137252) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552835723) (lf 9150485867354883948574) (lf 909820591136653354) (lf 112711552835723)) (node (lf 3288719377) (lf 9372062999808240975958) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 738675010411200520) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153058409375531192) (lf 1044925283436396580) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 972878685320454292) (lf 7600977387255553949740) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67624193450027) (lf 1157532865903755278) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 8559928838321111941132) (lf 8120901705) (lf 8120901705)) (node (lf 3457297) (lf 11006853156) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 9371846808334429126708) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105529) (lf 1157532867380150308) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 7305793435686459179020) (lf 761937) (lf 761937)) (node (lf 3539273) (lf 90170289209380) (lf 3539273) (lf 3539273))) (node (node (lf 24741897609229) (lf 8855392028460266979400) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246157188956235) (lf 1157555961956515948) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1957999) (lf 8781415869095107444750) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 882795694837497892) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926016521) (lf 9371720687753653223440) (lf 1071946879187402788) (lf 40134926016521)) (node (lf 103915460010125) (lf 9298122895628379537484) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8781280757807751200776) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 909805197973864462) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387271) (lf 7379535391378320605224) (lf 909834884787814468) (lf 96216999387271)) (node (lf 1532085) (lf 141297177395208) (lf 1532085) (lf 1532085)) (node (lf 16174948559) (lf 747672312853348360) (lf 16174948559) (lf 16174948559)) (node (lf 2089087) (lf 107762072584260) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020239958028) (lf 9150404811357684154414) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 2105498) (lf 12685107381) (lf 12685107381)) (node (lf 122060556427466) (lf 91268860657676) (lf 122060556427466) (lf 122060556427466)) (node (lf 3227943) (lf 108864805060676) (lf 3227943) (lf 3227943))) (node (node (lf 26940786647049) (lf 9150539923744552026166) (lf 26940786647049) (lf 26940786647049)) (node (lf 1468220762757857351) (lf 1157536166049300518) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642313) (lf 1071933684913651724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 107762475286596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900812294115631238) (lf 9372062961325334003728) (lf 8781541983078813581350) (lf 900812294115631238)) (node (lf 61027123585067) (lf 9298140911126400680014) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629957) (lf 639585922064695304) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818464107209818288) (lf 1261716) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 26939175854089) (lf 9371873823335123632168) (lf 1044943973389238342) (lf 26939175854089)) (node (lf 103915996881045) (lf 639588121557712908) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 8560181037701221892104) (lf 7852433477) (lf 7852433477)) (node (lf 2105599) (lf 129752305139820) (lf 2105599) (lf 2105599))) (node (node (lf 122608365592719) (lf 9298077843139431333934) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341879) (lf 17248911468) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1044919785341386764) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 129755928952906) (lf 3391797) (lf 3391797))) (node (node (lf 128104984289445) (lf 9371864826031473524794) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 141298653642794) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 91268994875406) (lf 7315742795) (lf 7315742795)) (node (lf 3211625) (lf 130852219420782) (lf 3211625) (lf 3211625)))) (node (node (node (lf 42333143965709) (lf 9150485866255372320796) (lf 882798993640816682) (lf 42333143965709)) (node (lf 105015105872015) (lf 9298239993616737894484) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 90169080578056) (lf 52232104501263) (lf 52232104501263)) (node (lf 1684415537923153974) (lf 108861987127366) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 98966516727957) (lf 7600842279266732589100) (lf 1062977063596425320) (lf 98966516727957)) (node (lf 12416639157) (lf 1157555955514064908) (lf 12416639157) (lf 12416639157)) (node (lf 122060287959238) (lf 1062924287038291976) (lf 122060287959238) (lf 122060287959238)) (node (lf 3293449) (lf 1261686) (lf 3293449) (lf 3293449))) (node (node (lf 1315079681447624741) (lf 9371909855430677545006) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 141302814687336) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 7231871351402665394188) (lf 14967070935) (lf 14967070935)) (node (lf 3260741) (lf 15972909166) (lf 3260741) (lf 3260741))) (node (node (lf 1342130966965354539) (lf 9298276008120105762874) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8560262142083443769540) (lf 141300532723782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 84671925796878) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506545) (lf 7453250307880231714852) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112711552966797) (lf 8043735266125826129950) (lf 1044928580226449450) (lf 112711552966797)) (node (lf 7583703085) (lf 9372026973210245202010) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 909811796251590664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727732002875) (lf 90169886588964) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 102815008792731) (lf 9298077842039919706156) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 1157552657113350158) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 639588120819515404) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 111061815083046) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 9298122882434240004148) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 1157536165915082788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 882782500697964556) (lf 1827033) (lf 1827033)) (node (lf 3260747) (lf 891803996019802150) (lf 3260747) (lf 3260747))) (node (node (lf 33538124849165) (lf 8855401035659521736776) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410282221707) (lf 141303217029230) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826572574767) (lf 7305793436785970806798) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195259) (lf 8781541981979301953572) (lf 3195259) (lf 3195259)))))) (node (node (node (node (node (lf 1130630) (lf 3391869) (lf 8707773020082839044132) (lf 1130630)) (node (lf 97318390292621) (lf 9371927884122838220872) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860459298954) (lf 17247977590) (lf 119860459298954) (lf 119860459298954)) (node (lf 13503521126143666798638) (lf 7453376396575170412558) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 918828892453732493) (lf 7379481348182792060968) (lf 1071950177588068394) (lf 918828892453732493)) (node (lf 11879702697) (lf 9372081028500401651824) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 84671523110920) (lf 5436465225) (lf 5436465225)) (node (lf 13946297033705294348346) (lf 1044926382948024358) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120409073901723) (lf 8043735273822407524396) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 141296774627342) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885001) (lf 747678911399510028) (lf 16711885001) (lf 16711885001)) (node (lf 3473693) (lf 11141038118) (lf 3473693) (lf 3473693))) (node (node (lf 100067236446375) (lf 9372080995515052818484) (lf 100067236446375) (lf 100067236446375)) (node (lf 178125984563269) (lf 1157555957124677668) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810641) (lf 8781541968785162420236) (lf 1810641) (lf 1810641)) (node (lf 3457359) (lf 891806195043057706) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92918464454791) (lf 7527109330774125920272) (lf 7231889380094826070054) (lf 92918464454791)) (node (lf 8707709976289488486564) (lf 9298239989218691383372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 78074452492296) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279995991998988336) (lf 1044913186795225102) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113811198697607) (lf 9371783751342576058408) (lf 1062957272387125316) (lf 113811198697607)) (node (lf 64325524299813) (lf 1157516372826439688) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 8560054936911655288840) (lf 16174948553) (lf 16174948553)) (node (lf 115457138711704186097745982) (lf 1062958373643583558) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386137229) (lf 9297996778346138517550) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 11409825834) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 127552744914956) (lf 6241869901) (lf 6241869901)) (node (lf 3506473) (lf 13154287684) (lf 3506473) (lf 3506473))) (node (node (lf 89464347826477860678565896) (lf 9372026953419035902006) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113812943986823) (lf 1157555957258895398) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621361844068098088) (lf 882786900355088398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473761) (lf 108861986881606) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476770955) (lf 9371864807339775852568) (lf 1044926380934758438) (lf 11476770955)) (node (lf 97318524510351) (lf 9372062995410194464846) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 765693309640589320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528305913909) (lf 13288767558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316511015053) (lf 8855401018067335692328) (lf 8707908148962381332554) (lf 97316511015053)) (node (lf 1396180759832100919) (lf 738667307118895116) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 120960776315028) (lf 8560199052099731406856) (lf 120960776315028) (lf 120960776315028)) (node (lf 3219847) (lf 9933111414) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 8855364992568851546158) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 966689) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 84671791579148) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 6789194545579406164104) (lf 9371873833230728282170) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 1157554859760517188) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255266891) (lf 127552879132686) (lf 8255266891) (lf 8255266891)) (node (lf 3309933) (lf 10335764598) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1207006484530069517) (lf 9298122869240100470812) (lf 891806192492920874) (lf 1207006484530069517)) (node (lf 8781505959783715651750) (lf 8855419057754612645974) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967755) (lf 111059801817096) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528306077785) (lf 10335977590) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1261056276323049480) (lf 9371765739143089799212) (lf 129750560325740) (lf 1261056276323049480)) (node (lf 12416622745) (lf 10805690382) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 666610819571761164) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 108862657576996) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 9298239972726016966702) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 10335821942) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 7231889365801174908940) (lf 17114587351) (lf 17114587351)) (node (lf 3227975) (lf 765702106941571108) (lf 3227975) (lf 3227975))) (node (node (lf 837765199746654346) (lf 9298077857433082495048) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262142083443753096) (lf 141300801126474) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091597) (lf 738668412401909774) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342709) (lf 765702104525652004) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 11208351879) (lf 3383707) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 130303739125925) (lf 9298276015816687157320) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 693631317555904520) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654084813006) (lf 891790799330131982) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 43433863553039) (lf 9150368779262130241576) (lf 93466676592682) (lf 43433863553039)) (node (lf 11879686289) (lf 141302814277665) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 7453223270889304653832) (lf 7583965261) (lf 7583965261)) (node (lf 68727329366109) (lf 909820593149919274) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981886983952629915) (lf 9372026947921477763116) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107771) (lf 141302814638184) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1062930885316018188) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 111062083518506) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 9371846809433940754486) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 90170759004196) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 8560199054298754662412) (lf 2105561) (lf 2105561)) (node (lf 3277139) (lf 93468824076330) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261111943) (lf 9371846788543219826704) (lf 7305793449980110340134) (lf 110512261111943)) (node (lf 26941189349391) (lf 9372081008709192351820) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 7305550239107557474312) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107217) (lf 1062927585304739854) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600842263877932630150) (lf 8855337967672552390696) (lf 8560199086184591867974) (lf 7600842263877932630150)) (node (lf 11363716799950966136868) (lf 1157536164036034568) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 712789) (lf 765686711631298568) (lf 712789) (lf 712789)) (node (lf 140754603065534) (lf 108861584261190) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 8117414157133615890572) (lf 7896107279136445759534) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 13288874054) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 9396207628) (lf 8389369941) (lf 8389369941)) (node (lf 3244331) (lf 127556637229126) (lf 3244331) (lf 3244331))) (node (node (lf 128104447402149) (lf 8043681238323460374586) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263121064070) (lf 1157532867782803498) (lf 113263121064070) (lf 113263121064070)) (node (lf 136355549880520) (lf 1062930885450235918) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162467) (lf 1071984264998666344) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624270987) (lf 9372080980121890029592) (lf 1071947978699030566) (lf 13624270987)) (node (lf 131403519221903) (lf 9298122900026426048596) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 1044916486538067976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675405039931916340) (lf 15973122158) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252850316) (lf 9371927866530652176424) (lf 1062960570519355466) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 882794047046451212) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 909801899707416584) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 13154598980) (lf 3416479) (lf 3416479))) (node (node (lf 270353) (lf 8043735274921919152174) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 141298251284516) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 7305649320498383061004) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 15570255976) (lf 3473729) (lf 3473729))) (node (node (lf 8560118009301034123400) (lf 9298122885732774887482) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 141300398506052) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 9530425358) (lf 68727060930667) (lf 68727060930667)) (node (lf 3285391) (lf 8707610890496253411364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112709673787531) (lf 6346436652957855711262) (lf 8707773023381373927466) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 9150666042126304673878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 9127755784) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754200363224) (lf 882795696850763812) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 101715094446217) (lf 7527172396562072010796) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 1157516373229092878) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 7231763265011608305676) (lf 5973385289) (lf 5973385289)) (node (lf 3326223) (lf 130852890460196) (lf 3326223) (lf 3326223))) (node (node (lf 12080971941) (lf 9372080992216517935150) (lf 12080971941) (lf 12080971941)) (node (lf 2105533) (lf 17248239738) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 8781415867995595816972) (lf 17114587295) (lf 17114587295)) (node (lf 3424585) (lf 1062939682348564516) (lf 3424585) (lf 3424585))) (node (node (lf 102266259726474) (lf 9150512912042392404040) (lf 102266259726474) (lf 102266259726474)) (node (lf 12175328519692063703115) (lf 141302814376040) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 131957301805228) (lf 7453250295785603809294) (lf 131957301805228) (lf 131957301805228)) (node (lf 3342711) (lf 8707745998485074772004) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1122313) (lf 6346391609265000529936) (lf 1062939679932645412) (lf 1122313)) (node (lf 97318390243469) (lf 9298086866831360507980) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625469003) (lf 7453115184498247565320) (lf 59929625469003) (lf 59929625469003)) (node (lf 139654017433774) (lf 8707773007988211138574) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1216014783430770703) (lf 8855256902879259574312) (lf 891820486278299716) (lf 1216014783430770703)) (node (lf 16174686353) (lf 17247944737) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 738665113867026440) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792886373586534460) (lf 909834886801080388) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1279055281669775372) (lf 9297969756748374245422) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 4094009373) (lf 17248190582) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185290) (lf 81373256695820) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3326245) (lf 11409457194) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 8855364996966898057270) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 1157518573862993958) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 8781695091172493295628) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424597) (lf 1062957274534608964) (lf 3424597) (lf 3424597)))) (node (node (node (lf 110512261243017) (lf 9371900831738748370960) (lf 882796794349125670) (lf 110512261243017)) (node (lf 25841409253391) (lf 9298122896727891165262) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 8781289765007005958152) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 1071934784827932686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 7896134297435675148328) (lf 909835984567877702) (lf 1187857)) (node (lf 12685058197) (lf 141296371925000) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 882780301674709000) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 127553281884264) (lf 1056893) (lf 1056893))) (node (node (lf 105014032031887) (lf 7600977388355065577518) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 15570575464) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 765696608443908108) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 13288521798) (lf 3391789) (lf 3391789))) (node (node (lf 128105521160359) (lf 8043699252721969889338) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 1157554858015686698) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621220008) (lf 81373390913550) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309923) (lf 129752707793004) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7453250302387237781643) (lf 7600842270470639566876) (lf 8707746001783609655338) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 9298140914424935563348) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 81372988227592) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440148023) (lf 90170289455140) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117108525703317) (lf 9372062974519473537064) (lf 1071967770176766026) (lf 117108525703317)) (node (lf 8120639541) (lf 1157533965281181708) (lf 8120639541) (lf 8120639541)) (node (lf 7986667591) (lf 1044909888528777224) (lf 7986667591) (lf 7986667591)) (node (lf 3547567) (lf 15838953580) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 9371900848231422787630) (lf 1319057) (lf 1319057)) (node (lf 9371806279240076607646) (lf 108861986971718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604047) (lf 738667312621846540) (lf 8523604047) (lf 8523604047)) (node (lf 3178821) (lf 15838691436) (lf 3178821) (lf 3178821))) (node (node (lf 58827026571307) (lf 9150666026733141884986) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455598217) (lf 1157555959406379078) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 1071941383239876622) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441009) (lf 747687706284572708) (lf 3441009) (lf 3441009)))) (node (node (node (lf 95118293082253) (lf 9298077834343338311710) (lf 909820591405088810) (lf 95118293082253)) (node (lf 7583703087) (lf 9372081014206750490710) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491847) (lf 765696608175472648) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827377979499) (lf 1062939681945911332) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 972878685320454280) (lf 8043699245025388494892) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1414197357364871227) (lf 1157533965415399438) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901657) (lf 8707502790911056789516) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 93469628776486) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 9371864822732938641460) (lf 161631296618535) (lf 161631296618535)) (node (lf 1450145) (lf 1157533966891794468) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 8560172032700990390284) (lf 729169) (lf 729169)) (node (lf 3162443) (lf 90170289242148) (lf 3162443) (lf 3162443))) (node (node (lf 59926403964965) (lf 9298113886230101524552) (lf 59926403964965) (lf 59926403964965)) (node (lf 1486246157188972619) (lf 141303082811500) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856929871) (lf 765690009763528718) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473785) (lf 882795695105933348) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 40134926082057) (lf 7600842263873569800208) (lf 1071946879455838244) (lf 40134926082057)) (node (lf 130304812884133) (lf 8855419052257054507084) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 630578722407284744) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 909805198242299918) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113809185431687) (lf 8043618178033072422952) (lf 909834885056249924) (lf 113809185431687)) (node (lf 1532087) (lf 10805641224) (lf 1532087) (lf 1532087)) (node (lf 14027448465) (lf 747672313121783816) (lf 14027448465) (lf 14027448465)) (node (lf 69827243729007) (lf 107762072600644) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86322065875085) (lf 9371765740242601426990) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 11007172644) (lf 12685107373) (lf 12685107373)) (node (lf 122060556427418) (lf 93467883945996) (lf 122060556427418) (lf 122060556427418)) (node (lf 3309863) (lf 111063828348996) (lf 3309863) (lf 3309863))) (node (node (lf 31338833158153) (lf 9371900852629469298742) (lf 31338833158153) (lf 31338833158153)) (node (lf 179225630408775) (lf 1157552658723962918) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642281) (lf 1071933685047869452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 909835986715361350) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502150) (lf 9372080975723843518480) (lf 891803993872318502) (lf 900812294652502150)) (node (lf 61026049810447) (lf 9371927887421373104206) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 9933225992) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464106941382832) (lf 11007066148) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 82209907429036952849072140) (lf 8855392010868080934952) (lf 8781713137456840015942) (lf 82209907429036952849072140)) (node (lf 846777897163456660) (lf 1157503178955145228) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544308438262711230532) (lf 8707754990291166740488) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2105597) (lf 129752305188972) (lf 2105597) (lf 2105597))) (node (node (lf 999887088878043278) (lf 9371864819434403758126) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4228243487) (lf 15972810785) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1062934183850901516) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 130855440597066) (lf 3424565) (lf 3424565))) (node (node (lf 101716168319113) (lf 7896134307331279798330) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 141298653675562) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 93468018163726) (lf 7315742763) (lf 7315742763)) (node (lf 3309929) (lf 130852219437166) (lf 3309929) (lf 3309929)))) (node (node (node (lf 42334217707533) (lf 9371846795140289593372) (lf 7453376411968333201450) (lf 42334217707533)) (node (lf 131404458746023) (lf 9372026969911710318676) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 91268592222216) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684412239320891446) (lf 127553684799592) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 116558702772373) (lf 8855220876281263800364) (lf 1071984262582747240) (lf 116558702772373)) (node (lf 12416639145) (lf 141296640360460) (lf 12416639145) (lf 12416639145)) (node (lf 14899937495) (lf 1071931486024613896) (lf 14899937495) (lf 14899937495)) (node (lf 3326217) (lf 1261690) (lf 3326217) (lf 3326217))) (node (node (lf 160531650773029) (lf 8855419035764380090414) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564861) (lf 141303083122796) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 7305658327697637818380) (lf 14967070927) (lf 14967070927)) (node (lf 3293509) (lf 966772) (lf 3293509) (lf 3293509))) (node (node (lf 1342130966965370923) (lf 9372062984415078187066) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7969930299079227113608) (lf 1157552661139882058) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788193594314408012) (lf 6272631653468280750094) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539313) (lf 8560054952304818077732) (lf 3539313) (lf 3539313)))) (node (node (node (lf 774704907479523466) (lf 9372026940224896368670) (lf 8781713122063677227050) (lf 774704907479523466)) (node (lf 3288670225) (lf 9298276025712291807322) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 1044919785072951304) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727731871803) (lf 765703206050545702) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194837147) (lf 9371864818334892130348) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325099) (lf 1157554856136638478) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 639588121087950860) (lf 14564384921) (lf 14564384921)) (node (lf 3473689) (lf 127554489745446) (lf 3473689) (lf 3473689))) (node (node (lf 96218610196615) (lf 9298140896832749518900) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 1044925280483049505) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 882782500966400012) (lf 1827025) (lf 1827025)) (node (lf 3293515) (lf 1044926383350677542) (lf 3293515) (lf 3293515))) (node (node (lf 59926403915789) (lf 9150548940839411433544) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410416439435) (lf 141303217045614) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856700463) (lf 7453367389375915655182) (lf 62129856700463) (lf 62129856700463)) (node (lf 3219847) (lf 891802893958037540) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 9597689991) (lf 3416479) (lf 909817292467552292) (lf 9597689991)) (node (lf 130304007577771) (lf 9150666034429723279432) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860593516682) (lf 5239505895649074839560) (lf 119860593516682) (lf 119860593516682)) (node (lf 13503584176538449985582) (lf 8560181040999756775438) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1171471) (lf 7600842277067709333544) (lf 1071950177722286122) (lf 1171471)) (node (lf 11879702673) (lf 9372081032898448162936) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 84671523143688) (lf 7583965263) (lf 7583965263)) (node (lf 13946306040904549089338) (lf 1062940781457539110) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 120409073868939) (lf 8855419034664868462636) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124085) (lf 1319060) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 882786900220870668) (lf 14564270233) (lf 14564270233)) (node (lf 3490077) (lf 11141070886) (lf 3490077) (lf 3490077))) (node (node (lf 95668787273862) (lf 9371783759039157452854) (lf 95668787273862) (lf 95668787273862)) (node (lf 178126521434181) (lf 141298250973220) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105565) (lf 891789699818504204) (lf 2105565) (lf 2105565)) (node (lf 3162451) (lf 1044928582373933098) (lf 3162451) (lf 3162451)))) (node (node (node (lf 110510650499207) (lf 9297996761853464100880) (lf 8707628905994274553894) (lf 110510650499207)) (node (lf 8707709976289488486540) (lf 9372026965513663807564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 693632417067548680) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991730552880) (lf 1044913187063660558) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198828687) (lf 7527172394363048755240) (lf 1071964471641882692) (lf 113811198828687)) (node (lf 1387141674337476644) (lf 1157518571849728008) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027399313) (lf 8781415865796572561416) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711701987074490430) (lf 1071965572898340934) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506572181645) (lf 9371783754641110941742) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 11409563690) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 129751768203276) (lf 8389369947) (lf 8389369947)) (node (lf 3522857) (lf 13154304068) (lf 3522857) (lf 3522857))) (node (node (lf 97318121824421) (lf 9372062982216054931510) (lf 97318121824421) (lf 97318121824421)) (node (lf 118210990497927) (lf 141298385190950) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621357445551554600) (lf 891794099609845774) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490145) (lf 108861986914374) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624254603) (lf 9371873814539030609944) (lf 8781713119864653971494) (lf 13624254603)) (node (lf 131403519221931) (lf 9372081009808703979598) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 882786899952435208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329169461) (lf 13557203018) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 9150548923247225389096) (lf 1044946172144058442) (lf 114908697059465)) (node (lf 12416639143) (lf 1157515273583230988) (lf 12416639143) (lf 12416639143)) (node (lf 118761551593620) (lf 8707773004689676255240) (lf 118761551593620) (lf 118761551593620)) (node (lf 3252619) (lf 11007115300) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 9150512897748741242926) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 2105462) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 6125057699778824273932) (lf 16980353181) (lf 16980353181)) (node (lf 3375425) (lf 130857453863016) (lf 3375425) (lf 3375425))) (node (node (lf 8560118009301034123428) (lf 8043735281518988918842) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 1157555959272161348) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266859) (lf 129751902421006) (lf 8255266859) (lf 8255266859)) (node (lf 3342701) (lf 6272640672762163413028) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1207006484530167821) (lf 9372026939125384740892) (lf 891806192627138602) (lf 1207006484530167821)) (node (lf 8781442908838841073806) (lf 9150566962934502342742) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 127552476479496) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077753) (lf 10335977594) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1261056277933719577) (lf 7527109346167288709164) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16711622837) (lf 17248141326) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 78074720927756) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 111061680865316) (lf 3211535) (lf 3211535))) (node (node (lf 98967590600869) (lf 9372026949020989390894) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548473) (lf 17248239734) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 7305676342096147333132) (lf 14967038111) (lf 14967038111)) (node (lf 3260743) (lf 882795697253416996) (lf 3260743) (lf 3260743))) (node (node (lf 102266259734699) (lf 9371864833728054919240) (lf 102266259734699) (lf 102266259734699)) (node (lf 1663051) (lf 141300801159242) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 7231871352502177021966) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211639) (lf 765702104794087460) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 13355835527) (lf 3473791) (lf 1044925281423130660) (lf 13355835527)) (node (lf 103915460059277) (lf 9372062992111659581512) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688581) (lf 6051162634893771505672) (lf 51132458688581) (lf 51132458688581)) (node (lf 139654084812974) (lf 891790799464349710) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 43433863667727) (lf 9371729708147047514152) (lf 93466676609066) (lf 43433863667727)) (node (lf 16174686381) (lf 141303082745889) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 8707601867903835865096) (lf 5436448785) (lf 5436448785)) (node (lf 68727329366077) (lf 1062942980480794666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 981886983818403978) (lf 9372062976718496792620) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074925) (lf 141303083073644) (lf 4094074925) (lf 4094074925)) (node (lf 6241869899) (lf 1071938084570775564) (lf 6241869899) (lf 6241869899)) (node (lf 3195173) (lf 127554758180906) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 9298077847537477845046) (lf 26940786663461) (lf 26940786663461)) (node (lf 13691846853) (lf 90168611520548) (lf 13691846853) (lf 13691846853)) (node (lf 1777825) (lf 8707773006888699510796) (lf 1777825) (lf 1777825)) (node (lf 3293523) (lf 93468824092714) (lf 3293523) (lf 3293523)))) (node (node (node (lf 92919001391241) (lf 9371864802941729341456) (lf 8560172046994641551398) (lf 92919001391241)) (node (lf 61026184060971) (lf 8043744299713359953998) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629963) (lf 7453124191697502322696) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192107185) (lf 1062927585573175310) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600842271574581174410) (lf 9371846801737359360040) (lf 8707773038774536716358) (lf 7600842271574581174410)) (node (lf 12416622757) (lf 1157552656710696968) (lf 12416622757) (lf 12416622757)) (node (lf 745557) (lf 7305793433487435923464) (lf 745557) (lf 745557)) (node (lf 140754602934462) (lf 1044946174157324362) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1302559) (lf 8855337970971087274030) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 17248600134) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 9396240396) (lf 8389369933) (lf 8389369933)) (node (lf 3260715) (lf 129755660517446) (lf 3260715) (lf 3260715))) (node (node (lf 97318121824393) (lf 8855337977568157040698) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575174) (lf 1157533967294447658) (lf 117661167575174) (lf 117661167575174)) (node (lf 136355549880488) (lf 1071938084704993294) (lf 136355549880488) (lf 136355549880488)) (node (lf 3195235) (lf 127553684553832) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11476885643) (lf 7526983236581629083676) (lf 1071947978967466022) (lf 11476885643)) (node (lf 105015105904807) (lf 9371909876321398472788) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 1062930885047582728) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 1212532) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850312) (lf 9298239969427482083368) (lf 1062960570653573194) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 1157532865769537548) (lf 3825655849) (lf 3825655849)) (node (lf 7986683991) (lf 8707908112678497615880) (lf 7986683991) (lf 7986683991)) (node (lf 3449251) (lf 13288816710) (lf 3449251) (lf 3449251))) (node (node (lf 1319071) (lf 8855392014166615818286) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 141298653937706) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 7453223273088327909388) (lf 6376054863) (lf 6376054863)) (node (lf 3506497) (lf 130857722298476) (lf 3506497) (lf 3506497))) (node (node (lf 8560118009301034107016) (lf 9371909862027747311674) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 1157536168196784198) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 9530458126) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342703) (lf 8781397866791225835556) (lf 3342703) (lf 3342703)))) (node (node (node (lf 95118293049483) (lf 7895963155152276619294) (lf 8781559999676346351658) (lf 95118293049483)) (node (lf 3288719405) (lf 9298239994716249522262) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491851) (lf 9127772168) (lf 131406606491851) (lf 131406606491851)) (node (lf 140754200363192) (lf 891802896105521188) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 119307280490633) (lf 7896107278036934131756) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 1157518572252381198) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7305550241306580729868) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 11006804004) (lf 3408145) (lf 3408145))) (node (node (lf 12081004709) (lf 9371765743541136310324) (lf 12081004709) (lf 12081004709)) (node (lf 1515697) (lf 1157516374705487908) (lf 1515697) (lf 1515697)) (node (lf 9371950412022486253726) (lf 765688910251900940) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457353) (lf 1071946881603321892) (lf 3457353) (lf 3457353))) (node (node (lf 1417261) (lf 9371873840927309676616) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 141302814392424) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 138554371571884) (lf 8560054940210190172174) (lf 138554371571884) (lf 138554371571884)) (node (lf 3408249) (lf 8781532974780047196196) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 22541666230281) (lf 6346436645261274316816) (lf 1062939680201080868) (lf 22541666230281)) (node (lf 130304007577765) (lf 8043735291414593568844) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 8559919828922833928200) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 8781559984283183562766) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 9150404808059149271080) (lf 891820486546735172) (lf 96216999387275)) (node (lf 12550856885) (lf 639585916092006408) (lf 12550856885) (lf 12550856885)) (node (lf 14027448525) (lf 7453232278088559411208) (lf 14027448525) (lf 14027448525)) (node (lf 140754468831420) (lf 1044942875622441028) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1279072875734892573) (lf 9371756733043346669614) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 8389107757) (lf 17248190586) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 10335911948) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 11409473578) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663433) (lf 9150512902146787754038) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834058006599) (lf 1157532867514368038) (lf 47834058006599) (lf 47834058006599)) (node (lf 2900074) (lf 1044912087149379596) (lf 2900074) (lf 2900074)) (node (lf 3359063) (lf 1071964473789366340) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756688309946753158) (lf 9150566924451595370512) (lf 882796794617561126) (lf 756688309946753158)) (node (lf 61026049810471) (lf 9371909873022863589454) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 639585921662042120) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014928) (lf 78073513803790) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9346855575561) (lf 8855364989270316662824) (lf 8781695123058330501190) (lf 9346855575561)) (node (lf 12148056213) (lf 141296371974152) (lf 12148056213) (lf 12148056213)) (node (lf 6241820741) (lf 882780301943144456) (lf 6241820741) (lf 6241820741)) (node (lf 1056889) (lf 127553281900648) (lf 1056889) (lf 1056889))) (node (node (lf 122606218076303) (lf 7896125293534955274286) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 17248878696) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 882790198755753996) (lf 14832853197) (lf 14832853197)) (node (lf 3506477) (lf 13288554566) (lf 3506477) (lf 3506477))) (node (node (lf 128104447402121) (lf 8855355991966666555450) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 1157555957527330858) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 10335928334) (lf 7449976939) (lf 7449976939)) (node (lf 3342691) (lf 129752707809388) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1155085) (lf 9371765730346996776988) (lf 8781532978078582079530) (lf 1155085)) (node (lf 131404458746027) (lf 9371927890719907987540) (lf 131404458746027) (lf 131404458746027)) (node (lf 43435743043599) (lf 81372988260360) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 93468824338474) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136316053) (lf 9372080988917983051816) (lf 111058862653514) (lf 117110136316053)) (node (lf 8120639529) (lf 1157552656979132428) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822150) (lf 8781713103371979554824) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3178761) (lf 15973171310) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 8855401021365870575662) (lf 1351717) (lf 1351717)) (node (lf 499745) (lf 141300532985926) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 738667312890281996) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 15972860014) (lf 3195205) (lf 3195205))) (node (node (lf 10994736881380318609451) (lf 9298239979323086733370) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128107668906181) (lf 141300532674630) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 84671925747726) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457393) (lf 7231889378995314442276) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112710479126669) (lf 9371864810638310735902) (lf 1044928579823796266) (lf 112710479126669)) (node (lf 3288703017) (lf 9150666044325327929434) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 882790198487318536) (lf 131405532684431) (lf 131405532684431)) (node (lf 69827377979483) (lf 90169886539812) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161560200) (lf 8855355984270085161004) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107371) (lf 1157536164438687758) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 8781289767206029213708) (lf 14564384981) (lf 14564384981)) (node (lf 3375385) (lf 107763280150566) (lf 3375385) (lf 3375385))) (node (node (lf 161631833489447) (lf 8855364995867386429492) (lf 161631833489447) (lf 161631833489447)) (node (lf 2105521) (lf 909817289648668705) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 8707745985290935238668) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195211) (lf 765703206453198886) (lf 3195211) (lf 3195211))) (node (node (lf 59927477723179) (lf 9371900862525073948744) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410416455883) (lf 141303082827884) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 765690009897746446) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506553) (lf 7453376408669798318116) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1188989886728896521) (lf 9371729694952907980816) (lf 90167873273892) (lf 1188989886728896521)) (node (lf 130303739076749) (lf 9298140910026889052236) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 630578722541502472) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 8707908115977032499214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113811198697611) (lf 8855274917277769089064) (lf 1044942873609175108) (lf 113811198697611)) (node (lf 12483739828) (lf 17248092168) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 7231889363602151653384) (lf 14027432137) (lf 14027432137)) (node (lf 69827243663455) (lf 107762072633412) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103914386186389) (lf 7600896323561772761134) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 11141390374) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 107761535320076) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326247) (lf 127556503011396) (lf 3326247) (lf 3326247))) (node (node (lf 57727112224777) (lf 9371909859828724056118) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167279687) (lf 1157554857747251238) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129453998121) (lf 1071933685316304908) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375457) (lf 1062958374046236742) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900812294652559497) (lf 7600761203478323494936) (lf 8781559997477323096102) (lf 900812294652559497)) (node (lf 61026049777679) (lf 9150666037728258162766) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 84672328564744) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 11141283878) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 82209907429036952849072136) (lf 9150539916047970631720) (lf 1062958371898753094) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 141297177427980) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 8781541966586139164680) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105593) (lf 130851816767598) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609754) (lf 7822347324439237607470) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341871) (lf 17248927854) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1071941383105658892) (lf 16980353237) (lf 16980353237)) (node (lf 3473717) (lf 13556940874) (lf 3473717) (lf 3473717))) (node (node (lf 128105521160357) (lf 8043708259921224646714) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1157533969039278148) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255299691) (lf 107761669537806) (lf 8255299691) (lf 8255299691)) (node (lf 3342697) (lf 130852219469934) (lf 3342697) (lf 3342697)))) (node (node (node (lf 42334217805837) (lf 9371864809538799108124) (lf 8560181056392919564330) (lf 42334217805837)) (node (lf 131403384938639) (lf 9298276022413756923988) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 93467615510536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1684415537855774774) (lf 129752708055148) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 116560313385109) (lf 9297942734051098345516) (lf 1071986461606002796) (lf 116560313385109)) (node (lf 12416639129) (lf 141296640376844) (lf 12416639129) (lf 12416639129)) (node (lf 14497276102) (lf 1071931486293049352) (lf 14497276102) (lf 14497276102)) (node (lf 3178765) (lf 91270471270436) (lf 3178765) (lf 3178765))) (node (node (lf 160532187643941) (lf 9298140893534214635566) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564857) (lf 141303217340526) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 8560036924712169029644) (lf 17114587355) (lf 17114587355)) (node (lf 3342661) (lf 999540) (lf 3342661) (lf 3342661))) (node (node (lf 102816082665643) (lf 7600977402648716738632) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560226109437932765320) (lf 1157554860163170378) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788193594314407980) (lf 7231862345302922264590) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178869) (lf 8707628904894762926116) (lf 3178869) (lf 3178869)))) (node (node (node (lf 918820095555379338) (lf 9372062969021915398174) (lf 1062942978333311018) (lf 918820095555379338)) (node (lf 7583703081) (lf 9372063002007264231514) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 1062934183582466056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827243630651) (lf 882796796362391590) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 102814874558603) (lf 8855364991469339918380) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325083) (lf 1157555955648282638) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 9933258764) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 129753513033766) (lf 3490073) (lf 3490073))) (node (node (lf 100616656707719) (lf 9298239976024551850036) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 1044925282161328164) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 7453376395475658784780) (lf 2105567) (lf 2105567)) (node (lf 3342667) (lf 1062940781860192294) (lf 3342667) (lf 3342667))) (node (node (lf 90673421238059478307651596) (lf 9298122893429356281928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119860593524939) (lf 141303217078382) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826438324303) (lf 8560172033800502018062) (lf 69826438324303) (lf 69826438324303)) (node (lf 3244411) (lf 891802894092255268) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 11208302727) (lf 3441021) (lf 909817292601770020) (lf 11208302727)) (node (lf 103915460059301) (lf 9298239987019668127816) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 666609719791681544) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 8707754993589701623822) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 25840603766799) (lf 7895990182247599030312) (lf 1071950177990721578) (lf 25840603766799)) (node (lf 16174686383) (lf 1319041) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 6272631650169745866760) (lf 5436465169) (lf 5436465169)) (node (lf 2072701) (lf 882798995385647146) (lf 2072701) (lf 2072701))) (node (node (lf 837756402579759242) (lf 9298140892434703007788) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124077) (lf 2105492) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 891794099475628044) (lf 16711884953) (lf 16711884953)) (node (lf 3359007) (lf 107763548586026) (lf 3359007) (lf 3359007))) (node (node (lf 100066833784966) (lf 8855337975369133785142) (lf 100066833784966) (lf 100066833784966)) (node (lf 178126521466949) (lf 141298250989604) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810593) (lf 891789699952721932) (lf 1810593) (lf 1810593)) (node (lf 3195219) (lf 1062942980883447850) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92919001325703) (lf 7600959357463881646096) (lf 8781415882289246978086) (lf 92919001325703)) (node (lf 8707709976289488437388) (lf 9298276018015710412876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 6272532570977943535624) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279994892218925104) (lf 8781713106670514438158) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6420178585566483398790) (lf 7600959370658021179432) (lf 107760327753796) (lf 6420178585566483398790)) (node (lf 11363716799950966136868) (lf 1157532865501102088) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 765686711228645384) (lf 16174948497) (lf 16174948497)) (node (lf 140203773386943) (lf 108861584212038) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615939732) (lf 7600959373956556062766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 17248370730) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 130851279847436) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 13154336836) (lf 3162411) (lf 3162411))) (node (node (lf 101716168335525) (lf 9372080996614564446262) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393151111) (lf 141298385207334) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361843598065704) (lf 909808498119360526) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3514795) (lf 111061010169930) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403045515) (lf 9372026936926361485336) (lf 1062940779444273190) (lf 10403045515)) (node (lf 97318524477583) (lf 8855401042256591503444) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 891794099207192584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675407239156768852) (lf 15570468968) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 6493974569610265067656) (lf 9150566937645734903848) (lf 1044946172412493898) (lf 6493974569610265067656)) (node (lf 12819292327) (lf 1157516373094875148) (lf 12819292327) (lf 12819292327)) (node (lf 120960574849172) (lf 8781559980984648679432) (lf 120960574849172) (lf 120960574849172)) (node (lf 3318163) (lf 11141333030) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 9298086850338686091310) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 1319034) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 6272631652368769122316) (lf 6376087639) (lf 6376087639)) (node (lf 3408193) (lf 15570206824) (lf 3408193) (lf 3408193))) (node (node (lf 8560081976655523119240) (lf 8043744288718243676218) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 141300398456900) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 130851414065166) (lf 7181262891) (lf 7181262891)) (node (lf 3211631) (lf 7231871364596804927524) (lf 3211631) (lf 3211631)))) (node (node (node (lf 86321394720907) (lf 9372062967922403770396) (lf 891806192895574058) (lf 86321394720907)) (node (lf 8781505959783715651726) (lf 9298140915524447191126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 129751499767816) (lf 122609439695047) (lf 122609439695047)) (node (lf 113643749955258445145505848) (lf 747687708029403172) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774792) (lf 8043618180232095678508) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 141297580097550) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 6051171644292049518604) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 127554355527716) (lf 3244303) (lf 3244303))) (node (node (lf 98967590600869) (lf 9298276001523035996206) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548465) (lf 10335764513) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 7453250294686092181516) (lf 17114587343) (lf 17114587343)) (node (lf 3293511) (lf 891802896508174372) (lf 3293511) (lf 3293511))) (node (node (lf 95669055742090) (lf 7896134315027861192776) (lf 95669055742090) (lf 95669055742090)) (node (lf 50033081294923) (lf 1157554862176436328) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168844) (lf 7231889366900686536718) (lf 138554573168844) (lf 138554573168844)) (node (lf 3252619) (lf 7305793448880598712356) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 13356032135) (lf 3506559) (lf 1044925281691566116) (lf 13356032135)) (node (lf 130304812884139) (lf 9372081006510169096264) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710789) (lf 7231754255613330292744) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957436039342) (lf 891790799732785166) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1215997190170869775) (lf 7379517376979811090472) (lf 8707755023276515573828) (lf 1215997190170869775)) (node (lf 11879653521) (lf 141303216980001) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 738665113464373256) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672658419804) (lf 93468421472298) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 981886983952621706) (lf 9372080991117006307372) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094074909) (lf 141303217291374) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978123) (lf 81373256646668) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227941) (lf 129753781469226) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 9371864823832450269238) (lf 31338833174565) (lf 31338833174565)) (node (lf 14228717765) (lf 141298251022372) (lf 14228717765) (lf 14228717765)) (node (lf 2105553) (lf 909804098730672140) (lf 2105553) (lf 2105553)) (node (lf 3342675) (lf 93468824125482) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110511187435657) (lf 9371873810140984098832) (lf 8707745999584586399782) (lf 110511187435657)) (node (lf 26941189316623) (lf 8855401038958056620110) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 8559928836122088685576) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 1071934784425279502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7600842271574581174406) (lf 9298077839840896450600) (lf 8781560015069509140550) (lf 7600842271574581174406)) (node (lf 12416622741) (lf 1157554855733985288) (lf 12416622741) (lf 12416622741)) (node (lf 745559) (lf 7453367386077380771848) (lf 745559) (lf 745559)) (node (lf 2105473) (lf 111060607467594) (lf 2105473) (lf 2105473))) (node (node (lf 1288081174635479071) (lf 9150485876150976970798) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 4228341807) (lf 13557309514) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 738675010679635980) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 130855172161606) (lf 3309867) (lf 3309867))) (node (node (lf 128104984289447) (lf 9298059835337991585850) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661570228358) (lf 1157536166317735978) (lf 117661570228358) (lf 117661570228358)) (node (lf 131957033337000) (lf 81373390864398) (lf 131957033337000) (lf 131957033337000)) (node (lf 3228003) (lf 127553684586600) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13624369291) (lf 6420241642551826022428) (lf 7305793452179133595690) (lf 13624369291)) (node (lf 96218744414351) (lf 8855419056655101018196) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 1071938084302340104) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511255) (lf 1212534) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252833928) (lf 9372026945722454507560) (lf 1062960570922008650) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 891789696731193356) (lf 8120639543) (lf 8120639543)) (node (lf 6376054855) (lf 8781695088973470040072) (lf 6376054855) (lf 6376054855)) (node (lf 3482023) (lf 13557252170) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 9150539919346505515054) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 141300398768196) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 8781388846397831544844) (lf 8523604055) (lf 8523604055)) (node (lf 3522881) (lf 15838642284) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 8855419042361449857082) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1157552660871446598) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 738675010813853710) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375473) (lf 747687705881919524) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112710479093899) (lf 9150404802561591132190) (lf 909820591002435626) (lf 112710479093899)) (node (lf 3288719401) (lf 9298276023513268551766) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 9127804936) (lf 122609439694991) (lf 122609439694991)) (node (lf 140754200232120) (lf 909817294615035940) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 828750302635262088) (lf 9150485875051465343020) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67624059232299) (lf 882794047180668942) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 7453124193896525578252) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 11006820388) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 1515681) (lf 1157518573728776228) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 765688910654554124) (lf 761945) (lf 761945)) (node (lf 3490121) (lf 90170289192996) (lf 3490121) (lf 3490121))) (node (node (lf 59926672416811) (lf 7896161336625625464904) (lf 59926672416811) (lf 59926672416811)) (node (lf 1486246156383649867) (lf 141302814425192) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1135039063399170220) (lf 8707628892800135020558) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3424633) (lf 882795694703280164) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 40133852274697) (lf 7895963147455695224848) (lf 1071946879053185060) (lf 40133852274697)) (node (lf 130304007577741) (lf 9371900864724097204300) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 8707493781512778776584) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946281) (lf 909805197839646734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365063) (lf 9371765736944066543656) (lf 8707773037675025088580) (lf 87420906365063)) (node (lf 1499317) (lf 1157503178686709768) (lf 1499317) (lf 1499317)) (node (lf 14027448521) (lf 8781397851398063046664) (lf 14027448521) (lf 14027448521)) (node (lf 140754468700348) (lf 1071964473386713156) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10478164998020239958028) (lf 7896026214343152943150) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107741) (lf 1319066) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 90169349013516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 11409506346) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 9371873831031705026614) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757857351) (lf 1157533967026012198) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908841) (lf 1044912087552032780) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 107762475253828) (lf 3473751) (lf 3473751)))) (node (node (node (lf 900803498022609030) (lf 9372026932528314974224) (lf 7453376409769309945894) (lf 900803498022609030)) (node (lf 34637770743823) (lf 8855419053356566134862) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 639585921796259848) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107210014896) (lf 78073513820174) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 44531361898509) (lf 9150512894450206359592) (lf 1044943972986585158) (lf 44531361898509)) (node (lf 101716973625493) (lf 639588115115261964) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852499029) (lf 7453376393276635529224) (lf 7852499029) (lf 7852499029)) (node (lf 1056881) (lf 1071986463619268716) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592731) (lf 8043699246124900122670) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228309023) (lf 15839010924) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 891797398010511372) (lf 16980353243) (lf 16980353243)) (node (lf 3359023) (lf 127556905664586) (lf 3359023) (lf 3359023))) (node (node (lf 97318121808009) (lf 9298077849736501100602) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 141298653626410) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255283307) (lf 90169483231246) (lf 8255283307) (lf 8255283307)) (node (lf 3178857) (lf 129752707842156) (lf 3178857) (lf 3178857)))) (node (node (node (lf 24740957921293) (lf 7527109337371195686940) (lf 882798993372381226) (lf 24740957921293)) (node (lf 131403384971407) (lf 9150666041026793046100) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 10335879176) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684415537923154006) (lf 107762475499588) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 117110136348821) (lf 7527055302971760164908) (lf 1062977063327989864) (lf 117110136348821)) (node (lf 8120639513) (lf 1157554856002420748) (lf 8120639513) (lf 8120639513)) (node (lf 122060287959238) (lf 1062924286769856520) (lf 122060287959238) (lf 122060287959238)) (node (lf 3211529) (lf 1261684) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 9150548926545760272430) (lf 29140078370853) (lf 29140078370853)) (node (lf 466993) (lf 141300801421386) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 6272640659568023879692) (lf 8523603999) (lf 8523603999)) (node (lf 3227973) (lf 15972876398) (lf 3227973) (lf 3227973))) (node (node (lf 1342130966160048171) (lf 9372026955618059157562) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128106595131529) (lf 141300532691014) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 84671925764110) (lf 62129722466349) (lf 62129722466349)) (node (lf 3482023) (lf 7305676355290286866468) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 9371873817837565493278) (lf 1044928579958013994) (lf 112711552868493)) (node (lf 3288702993) (lf 9298239996915272777818) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 891797397742075912) (lf 131406606491791) (lf 131406606491791)) (node (lf 69827377979451) (lf 90169886556196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421711769739) (lf 9150503889449974857772) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107355) (lf 1044913185855119374) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 639588120685297676) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 108862791794726) (lf 3408153) (lf 3408153))) (node (node (lf 161631833538599) (lf 9371873829932193398836) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105505) (lf 909817293339967524) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 8781532961585907662860) (lf 1827037) (lf 1827037)) (node (lf 3244363) (lf 882796796765044774) (lf 3244363) (lf 3244363))) (node (node (lf 59926403964941) (lf 8043744296414825070664) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813212455051) (lf 141303082860652) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826572574799) (lf 765690010166181902) (lf 69826572574799) (lf 69826572574799)) (node (lf 3187075) (lf 8707755005684329529380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1188989886728962057) (lf 9150404794865009737744) (lf 90168141709348) (lf 1188989886728962057)) (node (lf 130304812884109) (lf 9371927886321861476428) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 630578722809937928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184976) (lf 8781695092272004923406) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 96217938911367) (lf 9150422822457658785832) (lf 1044942873877610564) (lf 96217938911367)) (node (lf 1482805) (lf 141297580048392) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 7305676339897124077576) (lf 16174948557) (lf 16174948557)) (node (lf 69827243663423) (lf 909835986312708166) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 121506572230805) (lf 8043618181331607306286) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 17248337958) (lf 16980091067) (lf 16980091067)) (node (lf 120960977551514) (lf 108861046964236) (lf 120960977551514) (lf 120960977551514)) (node (lf 3408169) (lf 129755526299716) (lf 3408169) (lf 3408169))) (node (node (lf 89462576903014139050622984) (lf 9371927874227233570870) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179226167328839) (lf 1071947978161569825) (lf 179226167328839) (lf 179226167328839)) (node (lf 66527500509225) (lf 9933275150) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 1071965573300994118) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597722763) (lf 7600842268271616311320) (lf 8707908129171172032550) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 9298239990318203011150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629901) (lf 738671711876317192) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727597867093) (lf 11409719338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 9298113868637915480104) (lf 1071965571153510470) (lf 82209907429036952849055752)) (node (lf 65424767508519) (lf 10805673996) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 891787500795248648) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105585) (lf 130851816816750) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 7896134300734210031662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 1319028) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 84671791529996) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 13556957258) (lf 3359031) (lf 3359031))) (node (node (lf 128104447385737) (lf 8855364999165921312826) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 1157536168062566468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960523) (lf 108861181181966) (lf 7449960523) (lf 7449960523)) (node (lf 3178861) (lf 10335731828) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1206988891270283277) (lf 7896134290838605381660) (lf 8707755008982864412714) (lf 1206988891270283277)) (node (lf 131404458745999) (lf 9372062998708729348180) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 107761266884616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 130852219682926) (lf 2039929) (lf 2039929))) (node (node (lf 116560313417877) (lf 9371729710346070769708) (lf 1071986461874438252) (lf 116560313417877)) (node (lf 16711622839) (lf 141296640409612) (lf 16711622839) (lf 16711622839)) (node (lf 122060287959238) (lf 74774978920456) (lf 122060287959238) (lf 122060287959238)) (node (lf 3244301) (lf 93469494558756) (lf 3244301) (lf 3244301))) (node (node (lf 160532187676709) (lf 9371927869829187059758) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564849) (lf 17248239732) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 8781397853597086302220) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 999542) (lf 3162439) (lf 3162439))) (node (node (lf 96218878664843) (lf 8855355999663247949896) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262138234951729288) (lf 1157555959674814538) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749316948012) (lf 8707601871202370748430) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3277173) (lf 8781415881189735350308) (lf 3277173) (lf 3277173)))) (node (node (node (lf 918828891648401546) (lf 9372080983420424912926) (lf 1062942978467528746) (lf 918828891648401546)) (node (lf 7583703057) (lf 9298276037806919712880) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 1071941382837223432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69827243499579) (lf 891803995617148966) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120407060603019) (lf 9298086849239174463532) (lf 120407060603019) (lf 120407060603019)) (node (lf 105015911211163) (lf 141296774578190) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 84672328597516) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 130853024677926) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 9372026952319524274228) (lf 100617059360903) (lf 100617059360903)) (node (lf 1459212463857270853) (lf 1157552658589745188) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 8560181039900245147660) (lf 1826977) (lf 1826977)) (node (lf 3457357) (lf 91269800837158) (lf 3457357) (lf 3457357))) (node (node (lf 90673421238059478307602444) (lf 9371909869724328706120) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300426) (lf 17247944820) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438094895) (lf 8781532962685419290638) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277179) (lf 891802894360690724) (lf 3277179) (lf 3277179)))))))
set_option maxRecDepth 524288 in
private def p37480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc2e486b90d7a26944d186af243a19a43f687ef0fea1b2c36686d110061f4c37e922110820524074801324262084911c27f0926189a910c6bb0d72269c35780d301a2266c4b6852b243f0c44349521d85ae0b4c42080d112d9486e35f86bb0bce17a435c858506ee0dac90d921d10aa01e4095521d81fe172435c86bd134a1afc4d186bb134e1abc2c5837706e214c418b86932432200c1ab82d505ae1b2c44b88410fa203d43138033091e262a90dc6b90d7a269435d89a70b16161431f84c31335486618b85310cd21a4c3f69217900a200a90ad0f503b1484e2c7837706ea01dc067520fa41e0e1a908c6bd0d7e16b2907c75d241b1c4c0af520b8e220a9e3cd875a81ff1ae435f89a30d7a26942cc898b0b36225c2cb85c90d76269c357837506e217a42f380ff087a0e244cd863f0a5647d40e6815502c625b418882d3054e1a4c39d87f1100d47d635d86b9134e1af44d2899b0c7e1afc4d185991316166c44b802b006647d48d1920a81ff1ae435f89a30d7a26942cc898b0b36225c2cb86bb134e163c2c5858506e20dac26083e307b248344cd803302c618fc15d80db01fe46aa906c6b90d7a269435d89a712da190435f89a30b32262c2cd88970b2e163c2c5858509820f8c019920b81ba2c42904c02b0005481e2888bda96272c4c3308b0aa40b19ec5b552038a620462900c38323ff16543a991fd8fee1eaa8fdcbb315ae07c45c051f98d7e1aec2f451f78b160ddc1b880f0a3eb26145af51f386020a724cfc225130b013400140ff82362b6c8f986bb0d72269c00191d701fe26144cf867b180147ce004800d15fe1ae42c7837706ea2acc06680b5104147c65d98bf1046a2e728f7cbd908a62ff28f6c047021d47ae35f86b90c1547a60208002a3cf007438a86d58fee1b528b4c71d22d20e728f2c37506c6003c0068260a3c7011c00151e18d7e1aec2f351df8d72159c2c951dd8512058c0e145478d6a139c2a38574a3b7139c35a82cf066a194c1ac8667235e1d228e6c49d2399465e8cb8118a36b15f435c91b4a3b30d8c2be813ea3af03f400151d5808201fa8e5c14f0a72472a8e9c739055547461a381790591473e1408224a39b0e241ed51cb8ab6164a8e4c4fd098546e624b855b238646e42c983f5159b13f41c8463d8d7e128c31e4acb95962b341bc51c78afa15fc1bc51c58d7e18f28e1c5330a6a0e428e0c3f508f546fe3a38358a1e7165487981d6a37b185c30151b9892e46e42c951bb82c607328dcc3c508f546de1d18002a36b183423f51b3808201ea8d8c6d30f5146be36687eea32f15d437f88050f3d044e8cb8112a35b201439942a5865a0a928d5c14f0a8601e409447a58da21e942ba4735862a1cd28d3c57908f51e061d180108e6b14b42ec81ff083e1cd43d38780854b0c141658359234e0a928d4c1cb001e0f828d3c739100a1d1a8d2c5030ce1468e144832102c608825c5cb8b171e0de28d0c1512316162c1bc519f887a088a8cec11905561c043f8873aa3370c84144837881df0544077519989fa12741c483e2a32f1c141ac86d10e992e465c88b9306f146560078002a3270adc0d3816aa323036406f85012315463e15a80d8a25b0fbc89681d8a31b054428280f2a317054407951538b2a454c0b946e78fce1b9a3a0c80b0e811a9635885530d49462640286fea30f1adc312918586b21f543eb874aa30720143e851818fce1ff28bfc3c707511efe3fb87bea2fb1b043df85daa2f71afc35d86b9148a17e451f489f846a08f4576489d8b1e0ddc1ba80770195226635f86bd113e22642cc889ca2cb45941cd472b8f361d9a362c6c50e5545e611481daa2ef08cc0ed51758ca6167c1ce517382e60574535d1450e291cc635f86bd14d51b263648730a2e31cc41c186c90eb945be1f9912d03b54486890839aa2db1b2438e516b8e3a0e7c8b4c6c90ed11b963fd86e4a2c711548b151678d7e1af42d585ad0762062c1cd817322cb1d9c3cd871a93431afc35e859d0b3e2682535c59d0b3e29aa3c3c7610ff61e1a8b1c5b9225f44bc2ca47778fce1dda8b0c5b50b291c4e3648712a2bf1afc35d9150a2bb10ac1c84727a28a1c9a3c2d11b0f09456635f86bb22b1456e3cd878c8f171f2c3c55159841617a28abc3c70b5545562ca91538e2e1fec3d651518852179a8a7c19302b9453611e8176a2972ffc25c8bc8a2932fec2298bd6a28f105c8a041e1800607840b651458fee1c2a8a1c7f70db945062dc913f8d8e0fc289ed0f10eed44ee01280cca27303040029137807e02aa89ac5bf0b822eba899c65512d144c63298a42a25f1ecc88ac77b07e5444e35f86bb222a444a896c72f0ef71e6c3bd512b96f2064c5ed46c78ef6165436387b2a25300fc893c00d000544961f99123873e44868808774a23f103c88ec3f1070e1dcc88dc7f70ea544660c58172a22f0af40bb51158d7e1aec2eb85d912c5444e46e85d311b5444639486c30e2e05ca887c6bf0d72256c4af85f707e5443601f910b800a000a884c03f0005441e0f9815ea20b16541cf91038f5a44063fd87608e571cac0ec50ff8b2a43cc0ed50fd8fce1caa87dc6c521f31ebc2ca50f78bae176453b50f58b2a43ce39590f18fce1eba877c72921db1fec38b50eb967a08d459350e98d7e1ae4128860ca1cf2ec411a8be8a1cb0dd41b881790389) (ReplayFast.packedGroup 6 0x39207fc6b9022e210431086bf13461af44d284c91316166407f86bb134e163c1bb837506e20dac3f7864112da1c944c785d317ce215415d8223044e035c0218821000601f4009801b019a225c00591dc90ab1afc35e81630b65208607f86b90d7e268c35d89a70ba62abc35e89a50992262c2cc8be7022e210416b84f1091e1abc1ba836310aa189c30f827304fa09fc2f8891b112e20840da80c104d121560a48771a43a1f4a392c6b90d7a269408b884105ae0524264898b09e21afc4d188550e4a01dc410827f246a265a392c8550d721af44d286bb134e1fbc320896d022e210416b86bf134613244c5859909e2123c07f858f0b0a0dd41b5844b044e0dec0aa81630782225c3b8827d03461b4c39247ef8d721af44d2811710820b5c35f89a30992262c2cc84f1091e03fc35d89a70d5e163c2c28bf30cd2174c3f9898f0d9e1db442a83c10fde0dec22548558d72045c42084c91316004c00b92131041045e31086b90d7e268c35e89a50992262c2cc84f101fe1aec4d386af06ea0dac90c899b23ee0354069896d10aa0c441698669022e1fb411386cb02aa474a4cdc6210d721af44d286bb134e19044cd896ca433188435c86bf13461af44d284c91316166407f86bb134e162c1bb837106d6238c2ea8be717e619044b680d5057603d48fac1bf02d1266e06a91f68fdf015435c86bf13461af44d284c913161664278848f0d5e0b5c33487ef0d9a045c0a486ef10aa01cc410827f017d045e02a86b90d7e268c35e89a50992262c2cc84f10d76269c3579219022e174c4108077131d1886264838f0d72266c264899d0c41267e013918a8c4316142c780ff0d721aec4d386bf134613244c58621131e112c02a8441008a1af44d2859906ea0dc45f385d511c601dc03c882110aa47d416a82d705a6225c420896d02c607340138002933b1afc35e85aa8c43174c1be8bc289931ae435f89a30d76269c264898f0ba603fc59c44c98c42004c35f86bd0b1e162c264899d071216b41f1499d8d721afc4d184c9112e188400986bb134e162c1b8899d0baa238c9098821002a48c24cec6bb0d72269c35e89a5133618fc07f8bf28993267407f8bf30c42004c07f86b90d7a269435d89a70b1e162c2c2837706ea0dc431f8641133625b41c491cd0992035c220844b008a000c006800f019a477403d499d8c42004c07f86b90d7a269435f89a30d76269c2c7858b0b0a0dc42ea923311c6484c410899f0882112c1f183db008a015403c859710aa267408b864112da46548ee499d8d721af44d284e7133a0e9400141178d761ae44d383170a62052c35e89a50d5e045a8fac6bb0d72269c18b853102961af44d286af0c7e13b408bc669022e1fb24cfc6b90d76269c91986bd134a1abc1bd8389133618fc276852b133e165c33487ed0d961e4425d499f8d761ae44d3838913361af44d2863f0d7e268c31080130baa238c07f858f0b160dd41b8836b07c2072c007818917d6185c5fc8251245e0892310c0ff0d721af44d286bf13461aec4d3837506e218842cb859b112e267c55781cd0baa238c0b1896d0c822aca4cfc6b90d7e268c35e89a50c42166c44b9221244a00cc0158031108220840a484f3092647d44c792390d721afc4d186bb134e174c07f858506ee0dd41b58ad700b2016c42a88e3133e04a28fac6b90d7e268c35e89a50c42166c44b8031104200cc420802b244a488407f858f0b0a0ddc1b5923b0896111c1c4923d23ea238c02b8855248304a491fc04f000548f635d86b9134e1af44d2899b0c7e2b6a91dc6b90d7e268c24986bd134a13cc0a4923980aa48de05f92358dde487636686f901cd486e03780028c4303fc35c86bf13461aec4d3858f0b0a18842ea85d311c6263c919921b243a112c02a807700f2208442a814b04fe14c418b89970dda045e36586ff022d48ce35c86bd134a162c1b882d7244a48c68c58840a45f01c4001521b8d721af44d2899b0d76269c31f921b156548b60b185aca4371ae435e89a5133613b435d89a70c7e1abc33487ef0d9a1bbc35f89a30c42174c4c785d511c603fc2c785852442265c22583d717d5265e02a80771042052c90d462181fe1ae435e89a50d7e268c35d89a70d5e2abc5f383cf07ae488431087d30d9a1fbc9128997133618fc2768668932f1ae435e89a501fe2abc9128be7079e0f5c5e18bd1076212cc4cb84e724570e74914c385244f446c3af522585aa0b5c44b80331081265e07f8aaf17ce0f3c1eb86b90d7e268c91086210fa61b343f786f9151a1af44d286bb134e1abc2c585850cd21904264896d01ce0354420462181fe1ae435f89a30d5e163c2c2857d0c4e18842458485092617c44c789971042112c060847ea44309f413f88970062208290ec0ff0d721afc4d186bb134e0e244c785d3155e0f5c5f3521b892602fa07fc6b90d7a269435f86bb0b1616142f380ff09da13c44cd898b0712130207fc6bb0d721af44d289a7243603fc31f8641133625b406a80d7108221540a48531062e487436586ff0229487635c86bd134a0b5c0a483578dee039207fc0ff0b921ae435e89a50d7e268c35d89a70d5e163c1bb8375243a21540a38531062e4864349835705aa0b5c4018809112e210436586d10fa21c143138119091e124c02a898b104200cc067521da4361afc35d85e70bd2)) (q (ReplayFast.packedGroup 6 0x1b740324a29889e11442ba4a2580a2000a50fc0e9112e04623f2c7fb0fc9285e0d4816a93cb01048ec47ef8e4a0ef43f7484197a2134c5fa47398d7e1aec35c873910822a0a4d1c0450005267e2cf88ce92e72f242078be29277166c45648fb80322ab2401c6bb0d72163c2c5857d06ee0dd41b883631006003400780cd0282462c41d887f109621d44ce8781116329140448ae490eb1aec35c86bd150a1afc541858f0b160f8c5078599002e2ab2401c6bb0d721af454286bf1506163c2c583db133a200c507485d89be210e35e86bb0d722a143298a729083175c4874821838a00ac2d547398d7e1ae439c480586ea0dc41b58363000e4682401c5990e4a2f043f7c3b9179d1fb635f86bd0b16163c1ed85b30d72283442488d300361c9239cc5d30bb2242a399c6bf0d7a163c2c583db0b550aae3f7800281330aac8f086b90d7e289435d8a2b1042175447d87ef0d7a28a4001809905aa267c45840998d721aec515880301321ccc08d86bd14521ce450b86918c7e2d7a04cc2ab23c21ae435f8a250d7628ac41085d511f61fbc001880300aa1a4435e8a290d5e163c1bb837510ba01f40a38531062e046437f87ed0d9622c42d9874704fa00940668099012e24ec43a833b05aa0d62399c2ab0d721aec51586bd14520dc41b582bb0e6625ca39cc6910b2e1af435c8a290d7628ac35780d301ae210c4b984f30e711fb62c7837706ea0dc4011884103851ce63208311055219a439c88050fd9267e35e86b91452162c1b882d7133e210a4cdcbe10a2230024cbc8e30705263e1eb838c91c7482c0ae482d8d7e1af40da85ac9043478459c48038556478435c86bb14561afc512837506d6089c47d85d516711cee024910a8e67190458846918d221af435c8a290d7e289439988b10b362c2a348c2ab23c21a443f786b906d60dd411380030d7a28a435f8a250e6622c42cd82230afa0ddc1b18b5902360c0403e8107012e0502399c2ab23c21a443f7837506e207340e28701800e000a348c2ab23c21ae435e8a290d7628ac35f8a250b0a0ddc1ba837106d623ec2ea8be70b32166c4f288b1137207340098031105a1db442e869123f6261409446918d7e1ae4512882d0926478435d8a2b11f61754546831504f20aac357805500fe238c05f8043008a010437688210d96200c34845cba2061652155c6bd0d7228a435f8a25055622c42cd91e10d7628ac2e58701131e2f9a380c6bd0d7e0aac2d645cb8d7a1ae451486bf144a0aac458859b0b5a2faa155c5cb00aa055435c86bd14521aec51586bf144a1abc15589e509e2123c2cc835711f6058c4b9864106220b4c33487ed0d96474a1abc2790baa0c540ff862723061cca155c5cb00aa055435c86bb14561afc51282ab002600c4416814b04fe124c05f86ed0d961ccc1ab897302c623ec2ea831503fd0d5e35c82ab0066210c018882d0d7a28a435d8a2b0c820d5a155c5cb23c21ae435e8a290d7628ac35f8a250556190431f8973142e058c47d85d50e02035c58647018b1e0ddc1ba8083010200fc06642ab8b9601540aa86bd0d7228a435d8a2b0b1e0ddc1ba82ab105a033401f870110ba0204298831702c625cc169814723391c062e591e10d721aec51586bf144a01cc4cd42aba3c21ae435d8a2b0d7e2894155816313350aae35c814b0b9601540aa86bd14521aec515858b06ee0dc44b9831105a60d5c42180f505561cec3668701132e480c42e499782362d7a1abc6bd0d7228a427982d30d7628ac188814b02aa0aac39c86cb06ad172e0aa91e10d7a1ae451486bf144a0dd41b585cb0b32166c4f288b10ea620b44cb814b134608940b189730d7a1ae451482d30d7628ac18886bf144a166c458859913ca478415587390d961bdc50f80130066210c89ec4f301d1287e2cb837506e2072c5f9861721d22fe24dcc58f0b160dd41b8802b2351269600781ca9347265c35c86bf144a478435d8a2b133723ec2ea8bf2932f1ae435e8a290d7e28942e5859913ca166c4588753105a478435d8a2b0b0a0ddc1b586410c7e25cc50b816311f61db442e80d702551d4e2c7837706ea00c406745cba3c21af435c8a290d7628ac35f8a250b0a0ddc1b585cb12e6265c0b1875311f621742ea812b17e6035c31f8a16932f48444cb47538d72172c4b9899723c21aec51586bf144a163c1bb837502c606fc47d80cf0eda20b2361c6bf0d7a06ac2d645cba3c21af435c8a290d7628ac3208bf30d721aec51586bf144a172c2ca87ad0d861d8438b87ab0d821d4c35e86b914521aec515864115220c444cb86bf144a163c1bb83750b5a16ac0c581bf03560ec40678ba5105a05cc0ba827f0706476c5e3839d078e2f524cbd1e10d721aec5158be717d6263e3448bee9317165489e83ee92db002c001491b8706482c0ad48e38d7a1ae451486bb14560dc41b586410c7e25cc50b82bb01ae035442e8843028e14c418b811909e60b5c07488978dfe201437b48558d9e1f52420c00b0199208635c86bb145616142be836b06c60c0c28e89b90cf6287a3f7c37506d6089c02182228edb04440f685d500ae020c56b472595522a9c1db8aac8c431f5c3b644c98046000a08bc37506e2442c0e540ff8d721afc4d184c91316123c35e89a50b321aec4d380ff11c6175435782790c4e1f4c36686f9022e210416b814909e2) (q (ReplayFast.packedGroup 6 0x52491b46d182921fd436886fd01c912ee52d80d712fd124635c86bd0d7e2a04016884705ae13cc0a480550d762a0c07286f70d961bfc08c886502362c6219dc0d70dfe046443243378d721afc2c7837506ee033441b858b0afa121c248848d1482282404c847b08560f6a13dc6bb0d721afc54186bd150218fc3208a5b01aa25fa0cfc23b1745034e405873e805b0dd41b8836b06c6468435f86b90d7a2a040168003004e00a42d984ba805b0ddc1b8858b01e21aec35c86bf15061af4540857d06c600fc0a0887b005a2194069806f00da296c04c85ef121618fc038c5d917e500b60a2803f0086004c02a86bb0d721afc54186bd15021abc1ba83630a620c5c08c86ff0d961c7c3a38071121600b446782d504ea0d6419d83370662259407f89d704c205bc14a819f02ae25fa016c6b90d7e00cc0168a09106e09dc40340718d761ae435f8a830a62051402a81190dfe1b2c376803f0086004c1ba836b06c601a403888370132123405f827104f6259446782610352478411148078d7e1ae424881470dda162c1b880bf0026005c8c58846900b09cc31347ef8f26152c1db90e71735152e5cb8bad046a2f4a188c6bf0d7a163c2c5831107b616ac2a547ed846a2a923c9cbab178a08d45ca454b8b0a0c442c586b901a2163c1ed8693098227d22a3c04b12d90c4635f86bd0d72163c2c5857d06ee0dd41b8854707c20e341c78429087a033c2a58a81141a20e436e88d303960c443f68aa90f262ac43ce847b0c151e4e35e86b90b1e15f42f8879308f2290a3f6c6bd0d720eec00b8ad3109202d44028af30006011c5aa431186ea1af435c86bf1502163c2c583e1141a0ddc067883904fe052c24786af155a189c00b87d110921b2c06a80d30dfe260443383110a62045236ec59d11f5152e2c7858b0a8e0f841c684290afa152c23d86dd08f11e7635f86b904ba183236ec6bf0d721834367c09d0adf028c001454b8d7e1ae430585470b1e162c1f0838f06ea0ddc1c6843d019e1b7421486bf0d761ae41b8856f039a1e443ce8a091056052c13f86cf0fda114c2a58bd48fdb1afc35d86b917c2152e320854b12e11b3e35c86bf141212143578bf917a62f7c31186410cc611443ea89710d9e035c3d1885b0a6215d23cec6bf0d72166441b879d07761e4c558479d8d7e1ae45ea8aa90c82005c4bf80d5108d1e4e1dd845315551e465e78bdb08a62fa236ec6bf0d7227b4520882f0b322ab45f580170c82211406a89768adf163c2c583e10d720d545e78aad17b62fa422989ed1172006441745478d7e1af42d580d10d7e1af435d86b90b16151c52f91cd0bcd0b4e32082d30dba15bc3344725880e179a08cc3170231151e06885970d7e1aec35c86af0b16179c2f4915f239a484c52d88330296124c13f86270faa1b3c3d186c10a8e293236ec641243d151e35c85850afa151c28c8a548a8f14942a346938fde1c945de83bb1781152e0b185e881a3034431f8b4089df16ac01585ac89772cd41aac6bf0d720d542cc899e86ab1afc35c893b141109e61ba8371237503461aa91e10a5612cc35f86bd0d722a0436e80d1109213bc34980db01ba12ec2a58055086201e403a811b121a20e413c87930d7a1ae4357858f0afa0ddc8ec847b10fa290c2aa80890aea02ec37887a28a9712ec00086bd0d721abc2c7858506ee0dd41b5844302521e4c2a580cb080a290c41c80fb020221f44ed855501120cc42ba813109521e722a5c6b90d7a1afc54086af0b1e15f41bb836307ea29f43c8883904fe11fc2f886230faa1b3c3d185750a96050443e47938d7e1aec1b8800500161fb48ee85e88f23163c1bb83750f2112ee35c86bd0d7e2a042c7837706ea121424984bb148620e421887918136032a349d1e10d2612cc2c7858508861c1e2c2837706d6490406d4693a3c2486c25980da81a31b7435e86b906aa4784295858f0b0a0ddc0688867062e1a4c38380030f2621f44038791088601c403591b3007e4762403c58f0b0a15f41bb83630026201c09e804f08851e4e35e86b90b1e16141bb83750f26004c4038443009e0fdc0258ae71486032c0448838900f1ae435e86bf15020154038806b0232243441c870304f2124c05f86f18d9e1bc23c9c6b90d7a1afc54086af0b1e162c2c2857d07b62834275848f0f22110c02a803f232e11ec2aa8a428f231af435c858b0b1e0f6c506804f169e2d541dc8a9e8e0f0dd41b8836b06c6468435c86bd0f2621f4000858f0afa00143838a4308f60fd408487908f27162c2be837706e20d8c8c5800502811e4625c8b4e8e0f1ae435e86bf150200840028029004e20e450688d30b6602242ce8af88d271af435c91e106aa034443383170dba14ac357869310121b44382811481a31af435c858f0b0a0ddc1b580d113021914383800300de110c02781288e0f2f545e3858f0b161c1c01483da8e0f1afc35e86b9141a0ee41db8ab317d6009c2d946dd8d7a1ae40a3814910ce21240688a910c8a2602360c58b0afa1362347c7cf0953202c383435586aa478421486bd0d72162c2c2857d0a3229f425484d914e112ee35c86bd0d7e2a042c7857d090a124c5218839013611ea1aad1e1087a10a41bd84070a561abc31f84ed09761e443c986cb0d9a1e7c40386930d1e0d5418b83150d5e2f545f08adb0b8628a41f787730d82) (ReplayFast.packedGroup 6 0xc441d80330b1e162c2cb83d904fa004c3b880f70352219c2f8827b80aa00b424986bb0d721af4542884b09e60b5c0a486af01d21bf43d387d90c4609dc434870900b2243c51581630712260c06e8a610c862c4213bc3770b0a0dac094827b000503de02a802d0d721aec35e8a8500ce1664507859b11aa00c441d84930066212c27982d70292163c2c5859707b209f4009877106ee16142be836b01d21be43f886ef017a068413b800301b61c1c094847b01ee1cfc522427780aa1aec35c83770b0a0dd41b583891456016402d8869121e04a44c2822083431aec35c86bd04ee2a12033c6bb0d721af454288511022214459a86b90d76019c41d814b002606843d386fd0d7a2a1418988d5006644f44254313831648420d0c6b90d76019c41d8851166a15c413e80130d7a2a1401686af0e461f6431285f110ce05bc0da88d505aa0682033c85100261dc435d86b90d7a2a141bb858f06ea032c018802f11aa212c16a86b90d76206451586bd150a13cc02a800300ce01a4434890f0a5e0c4a2b8c0130d761ae435e8a85005a0ddc2c783750ae615c4249848b107628ac0658031005e01dc03a805511aa212c487886905aa0c4e189883284fb00b435d86b904fa09fc46a80311075219e2c7857d06ea0d8c433487b9306190c5304851933a2cd2155cae90ee21aec35c80030556243c57d81fb03e62aec0218aec8ee31aec35c86bd150a00b43b88a0f0b32214459a486788fe09a4423485b84d225aa428c7711339211e35d86b9148a00b44b585fb10cd1dc635f86bb0d72163c2be885b1076211c22683a308f61dc443d91b48ee3211c42885f1005a1ae435d885b1076124c13f814b0d7a2a143578013005600a446a884b0b360b5427987710c4921ee114885b0d7e1af42c7858b06ea0dc41b183e107b616b40bd81c304c221ec44b88a322ce2a8c05a8ac691472aa405a8ad2912f0004104887d885601fa43dcaf322ce2baa433c6bb0d72291435f896b0c22022c57e48478d761ae45228867108e216c41d86bf06ee162c2be837106c603cc0a0884b10fe022454b8afd002a184429688d490cf211c01684850d721aec42d883b04fe052c35e8a850d5e0ddc2be8363002600ac0a088d510fe166c0448625017a21963ec87a70de5216e1bb858f06ea44ea423c6bb0d7200b42c5857d06ea0d8c2f885fb12d609a40bf800f108e269a428c58f0afa0e8c23f40238d7e1af41bb858f06ea033401280230b65212613f84930175211e26f86f6903301ac001481185aa0b5c46a80331095202628c83f90005201e37b89a68f3f1afc35e858f0afa11ec1d185aa8e7f022443f46dd805a1aec35c858f0b160dd41b881cd07c2235436e8a0e8e7307cc5bf448d8d7e1aec24680988e1300b435d86b90baa015c434470587920e3237fc7a70e091bde4218b4486770cec5ad46d38a222d5a366c46b08091b2e369870889771afc35d80990bde1ce425d4691879200e2298c02d0d7a1ae44ed859b114514ae35d86b912d6257c902892489771ae41ba836b15ae089425d881100ba206225dc05900b62142016c02d168101c615a80dc805b0dac016858506ee1ae435f807110ca04ac35d8a830d7a2a0431f8641097512460239126891b17bc39c8ad686772d5c20b8ac0866f08842f443118b920c4218bc36b06ea088435f86bb013217bc39c91fa85770124001427b8b92163c2c2837506d601340278225088e1ce404c41158096000a038c0710d961bfc35c86bf0d762a0c18b8531017f051c08a40718d721afc0a386bd15021bdc038884709e60b5c07240718b160ddc1b880f104f62d02016c6bb0d721afc54186bd150201540168847029213cc16b88090922000c35d86b90d7e2a0c35e8a81017e25fc320806d00de242c2f78071013102fe24880bf000601045af40bf817e1ae435f86bb15061af4540858b0b0a18fc2618a5a84ef2c4c58840bf8576124435c86bd0d7e2a04016884705ae13cc0a480550d762a0c15a852b000600fc19b80e90dee1be436586cd0dfe1bbc08c886500da019c037890b106e026413b848d017d0cde35f86b90b1e0ddc1ba83710026073406688cf002a20da15dc4910d721afc0018041066e0aec52d43378d761ae435f8a830d7a1a4454042bb8d7a1afc39f85ab105a0aec1e3858b0b0a130215dc6b90d7e163c1ba837709221cfc3618003007e033441b804506e20dac15d852b100e21ec35e8a81005a211c279814900aa1aec54186af0afa0cdc23d8a410aaa02242ba8aff0f3e18fc365833b14b51bee37d87218fae1c82419c149143d14ae35d86b90d7e2a0c298852b10ca035c52d474986b2039c3a4882b8fe21be2403c491100e000a404c8650a62046444b80e4900f0ddc01f89e48e7f124400186bf0d761ae41bb837506c6010c01f8041100e09848ec896510f6021c41b806b00d202642f7873917661cfc5ce48078d761ae435f8a830b0a15f41b58363008600fc02080450606147458189d70cf629e23a3c6bf0d72183239fc6bf0d720dd41b18085046609844b246d18d7e1ae42c791b50c2114b635f86b906ea0d8c0bd860b04d1124658386b90d7a1afc540802d108e0b5c27980550d762a0c35784910ae214c4295852d10ca296c04c80d700f201d44bf890b106e190413b86d10cd2165c38f8017002a28244dc88ce8e3f)))) (q (q (ReplayFast.packedGroup 6 0x53c095441f83ba473a138c28b044906861bc82ad044103962bb857b088d019e27b8561092e164a02ec37d0912107a00bc017103a09cc41b401784fe09c44b2401580ce005400282bb002d005603380170092000c00a8802802f005403386bf0d7a1aec35c858f0b16005c002800d0a5d005e00b910900cd005e2c2858f002a017422180670096442c00b405d80ce005c00286bb0d720ddc2c2837506d628ac8f08225121e123402e886923c604a200dcbe9046a2e6a00bc6bb0d721afc1bb858f06ea0dac067883b002e006c2f3822480371ae435d8a2b121e016c24640178b1e0dd41bb80cf002a019c35d86bf0b1616141b583630886112c0258017001a11ac05591eb04c60eac1f186c3066d005e35c86bb0b1e15cc00ac6bf0d7a006c00b80150d721aec2c2806701ca011c1b58377007e04a4434858f06ea1af435f801b0092012c00b80cf107600b40a380850d5e165c18b85c924461f643d386f31092015c4878059145609ec2c581a10b5a47348d180de862f163c2c2837506d6089422384ba85ab08c48c341a1933a006a00bc3d70b55005603380e5007e2af458886bb0d721614023836b06ee04a44348049003609ec35e8a850b1e162c1ba8371019e03d454c883b1096005400b805900ae23545078a2b121e47348d1887a81cb000c1b8806700160d8c16486b90d76006c13d89a70d821bda00dc6bb0d721af4542802d0b1e162c07281a1003616642cd8a0f11aa48241f0401b8342039400180670d761ae41bb858f0b160dd41b8800500162ab41f081cb01e6283c46a801b109509f6001800507c106860728067010a1aec35c86bd150a00b41bb858f0b1616141b5803f008e04a44348147034216642cd8a0f11aa0f84018801304fa00cc41d884b09260b5c27992350179068609f806681cb019c35d86b90d7a2a14016800d01ca283c2cc8003027f011c5ac40f7849e07aa072c3c900ce003407283770b0a0dac8848003008e04a40d08371056a4642072c0670d761ae435e8a85005a0dd41b8836b039a23542cd8b7f000644240248ad504422ec40f8890e80cf1aec35c86bd150a00b41ba837100ce039409f80f704f62be42cc859b141e23541e481cc84f71afc35e915681ef04fc57880f715fd09de11084430bdd04fe03383770b160dc409f827b079e03cc13b42ab8086000a13bc6b90d76163c1ba837700ce04fc13d83cf019a20ec1e380e50b1615f41b88363109609dc00a88d50386050426d887f0dee021c4d3817912d509ee09f80e500ce1aec35c86bd150a00b41bb857d06ea0dc41b18b350b3623540e680311076050443f8087011225ac52290e50742201a074caff15f2198458040e581d21ae435d858f06ea0ddc15580cd1076052c03383930b1615f41b8836301e60504425887f002e283c07283a11161039635d86b90d7a2a1427982d706e20d8c53985511682039437a880b0f2a13543308843166a269c36182c881d30aac35d86b90d7a2a141bb858b06e203cc42584f305ae03a213bcaa7156603de35d86b90b16161426080f681d300b435c86bb0b1e0dd41bb82ab019a20ec249827f02961dc435e8a8506c60384074871f0dfa1e9c3ec82770b2e16642cd8875141e235413d85f10c2e2abc16a915904cd0b562f886b90d76163c1ba8377019a20ec2be884722be11f213bc02d0d721aec2c7837506ee0aac066883b092609fc03387710d5e2ab4313899d078e09da155c1550d761ae435e8a85005a004c09f827d055600c401788d51096166c16a86dd029213cc37d80e8855704fc03383c90ae209f400987710d761ae435e8a85005a1abc1ba83631076052c18b859b11aa00cc0d4884b0df22e9416b84f301d21c7c57f86fd04ee1e9c3ec82ab0c451be635c86bb027e1af4542802d062e166c46a8033109606a441d814b00ce0f242b8827d00261dc4357837506c6199433180e90e3e1bf437c87a70fe21f6437780bd04ee188c2f8826912d608f411d8b9d22b22e4a13bc0550d761ae42c785850b9209dc225886900b228aa36ec2d503450c5e033813f079e2cd2155c5f1047a216a09fc99d005a1aec35c86bd150a283c2cc8b3481ef12e453040678d721aec2c7837506ee019c066883b0d7e1af438386dd027e03dc2d5413f8e0e0dd41b186b90d76163c1bb8067019a20ec2be847f108e099c52287710d7e000c0ef804d027e17a443f8089055503de35f86b90d76163c1ba837700ce033441d87070dba1af439185ad0b2e03dc016849304fe2a14357858b0afa0dac2f886d121d218940bc82210faa269c48787d7059e0c5c3f991cd14c213b442e86668e471ae435d858f06ea0ddc03380cd10761b7435f86bd06e21c260e185ac8e0f1ae435d858f06ea0ddc03380cd10761dc435f858b0afa0d8c38383e10d86219c36882610c16289423d470781ee1ae435d858f06ea0ddc03380cd10761af4542802d141e16644ce8af9155a02d456a45738d7e1af42c5852f87b6283c2d5869281ef1dc435d86b906ee15f41b1852f01ee21fa297c77113461aec35c858f06ea0ddc03380cd10761afc2be847b148a022457a8af308a6182c57e43138856011403e40f7a3d204fa033c6bb0d721af4542802d0026019c2cc859b141e235413e80330062212c41d82d709e6124c38f86b90d7600b435e8a8500ce1664507859b11aa) (q (ReplayFast.packedGroup 6 0x225c229830117c61b4c34d8a6893eb162c2be84d70f1a2e6c5d38989139219845d249c98d7a1aec35c85850afa29bc53886770cea272453289eb8602146a4f2c24f0016276e14d818893af48a41cd49c7a44e0e0a44cc59d113121762de85c317bd211e423886710b926fe38b8b3c92f300b435f86bb12f126063448bea90bb1aec35c885c92f326fc33b8a3e92b70124058489597a62f5c5e78bd910de1a6c016478d96322d240b7878d009a07ac38b836306ea09a408b8b3d12b6260444a8bec92b7163c2c5827c8adf01342b747b5a3da027c00147ad809207a23c6c30116311d9e2db85bd17e11d861db873189720e1238bd0e90e2e2c7a38ec141021d1c5e35c86bf0c1a095c58c858f0c1615f423d80510452113435e858b060207a40f687310b5a459c0c58bd717b22f5426b81730e361c7438b879b0e861fec3c687b50fd61c343b0829d057a1d9c4ad884122b2056c5b947678d76225c32d850b0962190c31f89788ec3062c0f6829f02c605645b94731965a2c6418086b90d7e182c226860d0452163c2be825708f601441bb83630282245c087839f0c4a1d848f087fb0f5a1cc44e38bee8e63245c1cf87670f361c6c0b9858b0afa135c39889d68dd71d0c37546e98f361ba24ebc39b0ec22d243fd8b390f5a256a4e1c9c306a9274e5d68bb1076e2eaa43bc877010e20ba4e7c6bd0d72273c89880fe939f193c32a899490df2f4c30b8bd0903f21bc044881e8f2f1e0c3eb879690e321c40448828914f1afc45389cf0b3e166c4f449cf8d7e1af451e859d13d527361aa858b0afa0dc41b184df0592270e4e188a2939718fc4a947e98f961fa23ffc7cb0ffd271e4ad8be69387195444749c18d7a1ae45cd8ba7110a270c4e048858d7e1af444289450b36250a4e1c6bf0d7a193c2fb8960938300b44b4859b111922e60168a430b3622e24dec009000526ee35f86bd0d761ae44dd8a2f146a28c451988b30b3619dc5f7490b921628d24dac8c5135a2ff2443c6bd110d229e35f86bd114d22a64548bb89367062c8a949a197b2134c601498993422e9a4c3cbcf09a62fb2445c36b06c60c0a444c989130e2f4a443c8871112222c2cc8882935b1aec35c85850afa28d451989590cee146c18089ba934f1afc35d89430baa251a0cfc19f046608f45da419f833e2e4a4d0c4d3172d22a62698bac91471af445188a8933f0e7c4c8d1010e51262622b845b1799230e207914091471af446187311145261e22a8bde9153230c4fd859b1151260e0af870b8b2a47f438549818d360d5459a48cb8d7a1ae40168a7d0b36232a4bfc6bf0d7600b453b8677139d25c62078bc092d70e7c301896592aa1d8a3d7c5bd0d12458434191810f5d20ce2ca8bc70f5a0edc3fd883292b716dc2ca46f58d7e1ae437a49598d761ae45198a350cea28b24abc6bb0d7227fc4fb867513f9225e35d86b9112e219c4e68675139525563f387c8927f1fdc385815a9277134c882492f8b7a1a6c49049278d361a12492d1ff070d225e35d86b9112e271a490c6850ffb43ec3fe49198b7a4412443c6bf0d7a221a0b0c19302c1245e596890d89a62d12462c6bf0d72231449f490b9322194451848c38d7e230a47dc5c121fd239e22688e58452184246dc3550d7e1af443486771132274c2cf89ac90d31afc35e86bb10d1234e395839e9187230c39889f8912b22541aac6bd0d7200b41aa88d30b3a283244ac69b1689224e2cc89308cfb1afc35e867c9113166c2ce892e910f2584444859f125919f64ab88870b36255233cc6790cfa00523d8c7b10b29223e35f86bd111e26844c3859b1311223e35f86bd112622542cc888e91b345540ba48d5924219dc4b148b78b8e1aec35c8949128e19dc33a916e914f22d445b8599114d234e35e86b906aa234a467c69b0c091b7635e86b90db9233635f86bd128a250c2cc8926918b28d42fc8a2e8dbb1b7446286510c9e245a462c6b90d7a1b7407f865312b122c60f685e88f8f1fec3e348a38b32231244bca670cee29a243fd15502ed21ee3da859490eb1eb42ca486994fe23342cf8a0690cf19fc33d801490bb211c51d86771471216e203913e90af2fc42298bd090a31a6c40e484b880e0fc2423c6bb0d7226f44e186751381210e35d8099136e19d44d94837881e2d3a419c7610735208e2e3912c903b1ae400a895f0cf6249240cc8db0bee2362408c5f712b51dc656381f717391db635c89010b1e0f942c284470d7e23c447e88d90bf21e5219dc67511d10c5e1f2858506d60ddc09483170b1e111c35f86bb06c60c0c19d8771100e208c42b89b50eda26da3b8c33b0b1e0f942c284470d76074440389390cee2daa19dc3e506760f942c2857d0a3a163c223877116d5201e1f2833a90070edc1c147d595b207dc5f8479595b2105c5f8477191ca19fc479473f91ce19dc48347238e4617ee2ff85fb00591c8e35f852b0bee248433f8b6a8e3f2e8c0d48ab08e0f0ad406f46fd943a286c2ea88f28df71654881839a8df3026435f86bb142217dc47885d514251bde21e85e68deb249c4f685f913d11bce14580ca8dbb246489989568d8318042cd86588c4f03ac06e40f3804e03ca1efc4a7052603321eec3dd0b120f7a312c495238115ce24e85350b2515c635b86248aa305440a0453d894a032a297c2730c45123629e86968257) (ReplayFast.packedGroup 6 0x465e27c84daa307185c2d2517b849206bc0c2516f85da20128b0c109029e04842c951418dd21cba515d0f9145617ca89ec3d7071d44ee0078b4ea2670e0c898c0630dc61d72896c6c903ad44961e4838ea2470f0c1d5510f878e0eaa881c19102b543ee2e590e6a1e308ec0eb50e788a60e7a1cbc453072d2eb604b8140972743bc0eb4b6b846605da160c2c1057e1d025afc7830f412d3e1e383ac9683172c1ce4b1f881e262a58cd1ff0e6d2c4e1c7838d09ea14ec2c94b0d832e454a585c3b1161312cc1c74b07a1f208cc57dd0fd03ad2b9e1198ac18322454a55ec387095a0fc2358c23303ad0ce632d86570d620ce440786a095770eec1ce4aa783da2a9c557c18b02d12aa615e818b030d2a9e20385d7071a0ec42d24a9f8cc2192a54cc45522460fba54bc44d13152a4625080cc951b141c06e4a85857205b2541c249034a0612540c349028129e620b8a73816a018a538c1f314c929a62698ee294cf126414891c494cb06740ad4a618316056a52dc4cb089a0eba515d0fd228a28aa522c6e10e5d290612e818494770eac1d88382946b06240c38229031628d251cc3b1089a0eaa51ac1d70e4e056a519c2290c2a183a518c7570f6e1782517c7730efa4514516c6c91457056c0eb8a298316287e1148184941f07b40b64a098cc227fe43a87e50cb527f618d8224901f1e9440749fb8b421a6430a860a93f3198432385d30b41274e1f789ad876222a6203838c90171e141c348058082046c08647fb8792002401b47f7882e0fba3f8c6990cad1fbe14f815e8fcf11541cf47df8236037a18bc1cf062d1c8e285872283430c840d04113828e044a3eec5bf221d1f5e06887ee8f970b6c8e847c18be226b21abc6b306ad0b4e35a82d28f4f03444e9479b81a222a2297c6b70a5d03ce17380f280bb14a402e454b81a2152a3b7c6b7100904660a3811886230c4400a46a385c2466a334c6b50cd1199e35a86668d431ac4351461f8d621a8205dc14b0175052635b861e81c7052407140e78292039a311c6b70c451d0e3d3876e8dc71d0c37146db8e861b6a370c79b0dc11b663cd86d88f071f5c3c1477f8fae1dfa3b5c7f10ed51e6640587988f731f2c3ef47b78fce1f0236fc7e70dbd1ece3fd87b88daf1fec36b47a98fee1f723d1c7f70f6d16563d985948aeb1ea42ba47a18f4615d23a6c7a10ae90d663a683588e971d2c1ac49f78d3616f4302412f828a04ba098c145026102f60a580bc8f6b16f43da45518aca1542312c55b0c49123635d848c93eb1af48d246f382a61bca29ec1530a79107e18d841e9093052c42449c98d6e488a4dfc2e123b926d62fd917a819f054c06740c982a60322063c153018d03360a980cc824f053c09340cb82a6032a094c14f025105060a68140827b053409e463b8d7e18ea31cc6bf0c7118de35f86368c6b1afc31a49a18b8e0fc207ac15101e903c60a880f08ce31af4338466f8d7a19ba336c6bd0cd919ae35e866a8277053409d46ad8d721ab2355c6b90d551aa635c86a88d2f1aec34b46958d761a524b6c04313910f7e0a983de92b70c9c8d5495980a210123a7c0d117591d16226860e8e830d642ba91b10e9d0bce1ac82f30e821d12462c74506b11d461ac87510e9d225623a800d075d20260c981748f93170c2e285b720d51ed62e085b521011eae2e184d30a224492135c59521e21f22132c26506be09aa39bc40f07051cce2df85b517b91c7641687328e2f15f42c7847f17f62bf4444890a8da7242c2fd86dc8adf202c39b40d1965a03443d586c30afa163c38b856f08fe0ddc2c2837506d60d8c36980510802101428d830103d21c7411380790282041a38ec6bf0d7a163c2c584290b5620b41ed46d38afa1c5c1bb858506c6146459e86d316d60134180871c8f5715bc38b836306ea09a42be858f08fe16143d58051080a27ac0f547ab8ade1c5c1b1837504d215f42c7847f0b16135c3d58bfd134226b446247ab8da626fa2b7c04912da1eac024857d01a21afc35e858506e20d8c2b78401080a146c18081e9059216b414e91dd000a20222b7cb1900920c042b781ea8f5716142be85190b1e1c5c23c80490b16135c4df86d313422f945b591ef06021ed44da478d89a62f8a3adc1ed03d117f6385815a8be71eac2ca40e98bfa17cc01640d181d21c5c5e9858f0afa2f645eb88950b7a1a6c2e480150b2a1ecc3cd875b0f1a11fc579895900a210042038429177a0e1c0688b0892b32f6435c85850afa2f3428c88890a2228ea3c6c71701d21e345cb83770b1e15f41b18959049e002c07b847912b60c0409e40f7809203da4e7c04d13770c040f540e98f1a03a45d4871717fa26ec2c7857d12b211fc581845b139d2566028824f12b207aa4e7c58b0afa135c35f86bd18062fbc4d0890b14622314517859b02f222ca4ddc0e9180626fc3c68ba90b1e1c5c2be84790b16135c4e789ad134226d45b5890b02f20c044dd49cf8b1615f426b858f0e2e11e41278be5134247bc4da490b939e1af435c890a93db1af435c802d148616644f649c9842207a24d6c88908a62bd2074c9bf13ea1b4c028858b0afa135c38b858f12b207ac127847f122e2724074845b1359256602887170b1e16142be83010536146c202847f112f093c00581888da7162c2be84d70e2e163c23c89170b0a15f428c86b912b2))) (q (ReplayFast.packedGroup 6 0x2ea494488b8845b08ec116858f0e8e15f42438479136a004c2df80d1006200cc11c928901cf1af435c802d148620bc4228493017a0b5c27986ef1056039a11cc2350476004c35c837506d62ad45818ba90bf244e40d48adf04422e3c0f889008297163c2c587470afa121c23c80f50dea0f8400985bf01a21afc35e86bb0d721abc4a48943128e251411c88850c3a26e40188033103620fc0a582d709e609e4169891d06160ccc3a442d397760dac1b182ed0606076c8eb872f10a647a43bd8adf00b20fba13cc6bb128e1ae44a4836b06c619dc33a891d128204161818105000508e62df80d1047103d62df84870b1e1d1c2be847901a20ec4556845301ea233411cc961176103d6556845304ee0dec2c787470afa121c23c80d113da2ec400d823b15f2002c0c2928d01a22ec41168239151626d42e486bd0d721abc2c58371091e17e43b78a430fb21f6c3e887d309e21d0c90b91af07820b4c0098977062209e407a8901108a0c5416b8750a51b2fbc016928b8d362fb24f6c58f0e8e15f42438479136a2ab422983b10b7e03442a983bb13da17e455a92898cea44ba55ac6bf06ea0dac5dd8ab5047608d45818ba9227206a456f8221171e07c447e51a3880e262a556c3b10b1e1d1c2be848708f22f3c55691a313d94a1e3308bd6a3472f6434d8bd6955b1d3c2df85fb12c31afc35d91a291bf17ec35f86bd0d7225842fb896884ef162c2c783d90e8e15f4243847911be1bd43d385c10d261afc35d8aad227209dc8d1d0f5161f22c40eb42778b16163c1ec87470afa121c23c88df0dea1e9c2c2823b04ee2bbc1db8af8955b163c24386bf0d76161422185e68faf2f645e583b717dd09de2c5858f07b21d1c2be848708f2237c5e785530dea1e9c34980d104761f5c57981a9227209da46fc48701a21d1c5da8bc517be2f4c5f483b711be2e0c55683830b8e47fa556c6bf0d76101c20885ef043a2b6246fc74701a22ed42438bdf0b8e237c38586bf0d7622c40ad42778d7e1aec2c7858506ea0dac13b48df832606740c58ba30d422ac240cc92d1032237a496c5fb0d7e1ae447e85f912011fb602284310801121e94187ed0b16163c8af83d907ca1d1c35f86bb0bd2179c0f68407086224b424386f50d261e9c2e086a10fae4a12350c0070309154e44385fb114d121e2c5858f07b203445da8bc517a62fa456c83b70706221c1aa88a70eae0a9c2a9833d0dbe165403185c5090e022c350845d0f062032496c36b01a20dd411081ed0b16163c1ec83710316468c5568693039605bc94386f5178a1c7c1c187550eae1b5c36f801f00ca038408880d9161d1bd635f86b90dea17ec49685f712614a1e1ba837106d60d8c5648ad9159617049004aad8026062c5568bc517a62fa438f83b707061d5488090ed0f660e740ba85a70ca62fea556c1a9031603445568bb11736170400d8b92955b06a40c58aad0bf603a4942c0d121f2165487e82a703ae2eac3d38382a507457c06886bf0d7a1aec2c7858b06ea0dac2d585e90bce16b41ed8431037e0882940c1f10bf91fb68af87ed0afa163c3a3847f0096045c0014aad955a1d3c2a585c121e52ab60688aad0f4e1f5c1db85c1172a2e4e5c98172955b0e6c3af8769223645b455683830f252ab60b983831729045e0058116938f0edc4e347ed8afa163c3a3847f0fda04524e3c9c70735220e1db92008fdb162c2c783d90afa1d1c23f844d01a20dd41b8836b06c6002c0028693110622b43f68b91172e170437d47ed915a0dc4068837506d60d8c5998887032e1fb2456cab117d2065c5d148838b16163c1ec86bf0d72220c45688ab0bf22cf2551d281155a064c5515281832206745cd527f8d7e1aec2f7837506c647ac20081df04cd49f604c867507e149ee1938224a4f30a1c31c5277801e062293ac26504ce003c1418186a4e713f427a83a8a4e3185c2ef926f8f6e43e2578c45704764812577caef15e2164a936c6610b4549ae1d885aea40b43e487e877712aa4812058c0b101520a14067526989a60e7a933c4d321cd499622983ee966b05ac19091ce96672cd45998378a4c71b8c3be5261846a454a902d20503ad497e1199240a4bb07b40b6829f080e176492dc39109661932557c1ed155d4966226839ea4af0a241125255889a184a929c32105020de2928c1a902d1493e33085a6936707b44d98168a49b12e4326524b8cc2192288cc1d703da44640b4524193664902924d21905220e34923c49f238949162038704a4870f240e5524182d207b4879523d9dea48ee25c8f00a4730a3431c5237853e05aa91ad0f90b2a1ddc39589d2a4670ad4918c1bf02d5489630a85a4a44711541f7516f8a1645ba910c4d30739487e29d8446a43b12641d5521b8356061290cc63d05220a340b45213837a0adc0b5520b89421bca904c1f700c544b6896877ca40b0fbc2eb86028f9b075c36487cca40705e451a51fd85be19ba8fbc46507960eaa4e9c45513a51b16362870ea3bb0af432c49d393a60e6a8edc4071341474e20791d2a3b30f1c1c651d3963e165422682a7147547463978a39854e1dec1c18a3907dd4736174866ea383070433746218c421e828dad14522052af687c85950eee0a9c55e51b1895a0e1a8d5c0c300f546a62ca845511a54696229898aa343127c31c519d893218e28cdc72b0739) (q (ReplayFast.packedGroup 6 0x11f2295c0170e92003c35f86bb0bd2179c2c785850db6005c3a4800f030a49dc3a1852b091e1afc35d85e70b1e162c2c2857d08621c8c577823b1756014414d81ea8e931d0c295848f0d7e1aec2f485e7002e1d1c2c7858b0b0a15f43a48793172a084411e844315de1dbe02891268e931d2424786bb0d7e179c00b87470d7a1ae42c2857d085209ec28c87d30ede2e9c5cd8b991752198434d851114f91f4e2df885d17c91dbe00b827b091e1d0c11a86bb0d7e179c214876f0d7e1aec2f481ed175e082c2f9912b127e2de23b7c6bb0d7e179c24787430bf6468a3a4c6bb0d7e179c2958bc708522f8424787430bf6101c2df898a8e87005c35e86b90e9249dc3e9827b0e8600b400a89690ede2fac44986bb0d7e179c3e9842917c210f456d848f0b7e005c13d8749001e06142f481ed080e0dd41b883c90ea62acc0e69159176e075c39786e10ef6018c1f780b5089a08e457f47d38a56123c3e98bc90d362f2a3e9c0170e9249dc29586bd0d7200544b48bc70edf190414b89148e931af435c874312d200b4295801706ea0dc43a48bc904f61f4c5f647498e8614ac35d86bf0bce005c3a4842904f61dba3e9c59b0b32223492189308edf1ae42c2857d0a32257c4cd86bd0d7225a400a86410cc224545f7829910391d2635e86b912d200542c58585178e13044e547438a56123c35d86bf0bce101c00b87431796300c600842904f62f945f785bf0cc2237c4c54743891e14ac35d86bf0bce16142be85bd0d362f242148be30a3214442ca877b0fb91c7e33b895c8b3f0fd428c452b802e14ac0078009001a0dec24786bf0d7617a42f387470d7a1ae42c7858b0b0a15f426087490b3e25344a789510e86254c23e83f50746252c2d589290cea16645f7459f8b1e162c1ba83710e3e082c0e1921107c6167c5cd823d15f1167e35f86bd06aa17e452b88bb0b3e27c23a4c58506f6162c26080170a560dc4004918b001e0034000848f0d7e1aec2f485e70b1e1d2406e80db137e256c90883e30ea2221c4dd871e8ea312e45f5474989722c423a1c6bf0d72254c4a685f71279121e24383ac8e47012c23580ab0ea60eaa377c94f12a21904488452b8dde14ac35d86bf0d4a179a38fc37506e20dac1b1889f06222e4237bcbbb0d362ee2295c58506f6162c26086bb0d7e179c377848f06d60d8c001804f009601441fc83030a56211c5dd8c01160612e411d893c8a571afc2fd8723102214aa377c37b0d7e1aec2f485e70b1e161436dd22f08851a961fb80028c3b4a2c5f744f1801e070a247c7471679121e2c5857d09b50c5643a87b30b4d08e62be8363015602bc0a5c0470279005e3a38017167903d606888890629005e00b86bf0d7a16ac1d884870b1e1d1c2be847901a21aec1ba836b047203d40a586c3044217bc13b840709e2114c24744f18e9e2dcc0f88ad2891f16fc1e0d12107dd052e00b86bf0d7a16ac11c85ad03160ec40a583c10b7e1afc35d839b0ec61ddc39283ee87831d1c00b86bf0d7a16b40c58239090e052c2c7857d08f209e20a5c5bf0d7e1aec2fd84530e9e052c5cb433388ae114c5794315833e459a188c23b046a2baa13cc74f0a9622dc5ec40f5847216fc35e86bf002e16b42d584870b1e1d1c2be847901a20c4418a81bf22720ccc44f827901e90cce00b86bf0d7a16ac2d68311062a163c3a3857d090e11e489c82390b7e03441ba837106d60d8c5c88aeb0476258218ac6bf0d76163c2c5837506e20f6c0e1843d043a17ba188c6bf002e1aec37b871c84731af435f80170b5a062c2d583b10b1e1d1c2be848708f203441ba836b179a2ebc11c91f904420c442fd823b046a2bd45cc9139001644dc55580b3003a0e6c36d876886230dac0688487002e08e41ba91f9044207b45d785c1179a1af435f85ab0762163c3a3857d08f209e45cc830b0f820e6c4c881d68617002c88442798d7a1afc2d6837506e205bc8b381c322721f0213bc6bf0d72206211cc0d1175e170435e86bf0b5a062c35d86c3173208d40a5c1730e3243f4587410583da075a00bc4870b1e1d1c2be847901a21afc35d837506d6005c5d78bdf0b8204142f481ed0442052c0738b99045b08d4879414b979a2f6c2c7858b15560f841dd86f4820b09dc35f86bb0ded005e3a3801717d2034413b858f0afa121c23c814b000208b457e8889020a08e48f482790d42067c44242798e8e004c068827885a707c45154279976a171c35f86bb06ea0dac2f4822124be1c7a11cc6bf0d761bdc029422d82961d1c00b804716b9052e3a3801717d22f4c0688bb50b1e15f424384790b921afc2c580030296001408b800b07c22ac444389cd174622b44538355077608c4455844f0d4a14bc42a880c82971d1c5f482770b1e15f4243847901a22bf44448105000e067c46689b91109041657e8be917a6163c2c5837507c22ac4066838d077610f441380b515b1005e2df80170bf6114c07ac9610e9d039e0d486a0802f052c2c7858b0e8e15f4243847901ea1bd41f080d10d7a1ae41168bb11776005c350819f15da001408288b8802f2eec37a86b90afa0d8c4dc80310066041400b8085028221da00bc6bf0d72005c00980e6820b26d435f836b06c617e433a8979020a28da116c14b046a163c3a3857d090e11e44da858b01ea1bd41f085bf0d7a1ae411686a10036) (ReplayFast.packedGroup 6 0xcde00b82290d7e1aec19b85e90bce07b42038750866f05242f780d1027e04141d886bf0d760dd41b587a717620e3421e83bb154a229c0d483368bdf03a42abc58f0afa11e43ce847a8293034400b837506c6052209fc10507622672082c0170d7e1aec1ba836b06c6041409f827b01a217a42f3843d04421b0c0a4c26304c21b3c8f5413f802e1afc35d8557027e077c2f4413f829203a45ed8bb10b8e04fc8f591e1089a101c2f783ee827f05242ab801706ea0d8c09f82668aaf03a40a48bdb002e08a435f86bb0aae034446a8bb10b8e47843e785e88aaf005c3cc81490cb246dc2ab8bee916303a45ed88bd07dd196600b91e5000517be074814917b6171c00b82290d7e1aec3be86c9161d04160a4801706ea0d8c4668659176224048f288b1089a47ac133910901d22f6c2e38bc1002e08a435f86bb0b1e161456a8443082217bc8e881049203052432c88b111ab03a422691eb0f2122c60a488cd0cb22ec40748bdb0b8e005c11486bf0d7617a43e785e68cb3233400b82290d7e1af435d858f0b160dd41b185ad0b56062c32c871d07b6098c0df91eb23c217a4226840703da22c448d8b6d22ce2dca458c71d177a459c5ca4659a3c2101c46686590d861afc35e85ad031603a435d88b10bd207b448088d51236171c5bc4901977e171c5d548b1a3c2101c35e86bf0b5a005c466865902f21b0c8f286bb12022eac5b888b11469240635e86bf0b5a1964361818b0d7622c400b822911aa45c40eb48d592362dba466c0e90d7e1aec2c7858523f2179c1088442919703a45ed86bf0d76101c20885ef04222b52464c0e917b622f62e18bee9157456406880e9002e163c2be837506e207140e690e9049e05ec1e488aa917316142be8518915711f41d547518b8e1d42450c1ed002e08a48ac90e9171e2ea444dc19302b6224e535817290bb45b43de414982922d22425c0170452209e2e389608a27062c91b41498292171428947cf880e07b43a8d12d07dd14c63a885308cb3005c35f86b906ea0d8c131826108ea182a0a4c149002e196406891f903be46dc3ccc00323d620ba298c53110ce232a3a8c6bf0d7a1aec3a888670cea27544ec859b11411d4635d897f0e4a166c464867711351c9635e86bb14f619dc4e8465982922ee45db80e9175e170c35f86b90cb21a6c5da860b089a03a45d786f78b861afc35d87251315196633080170d7e1ae41ba83630f62165443a87e90e561ecc32c85a7057a062c37b860b089a1d4413084750f1b0e6c3a747518d721afc30580e9002e163c2be825d030e0e8c23d46f786ea0d8c13382630016061a339d0f503a9121e37b8bb48293052400b855723ca121a292c8670d761ae4292455781d2005c35d86b90b0a15f48fc81dd0a32155c43385248aaf1aec35c89ab140619dc5004525936219d44d7414981d2162c2c2857d0a4a052428c84d70aae255a0a4c5c50b2a21ec3bd86c90291155e3c68bcc8a4b162c2c2857d0a32135c3cd89568a27005c11489608293171400b82290d7e1aec0eb81db03da219c42585ee81d31af435d86b90b1e162c8af882710ba034494183d901d222ac45c85c517622ee43308a0b0ce62832074c0e910ba162c2c7915f25060f642c2857d0982135c0a4891713dd052641384b9112503a600b885d01a222b44499283104e457c35f86bd0d72162c2c2857d0d26130426b80e9179e2f5c25c866114ae297c524859d0caa22f44cc81a921c903a68af882710ba4a0c44988ab01d21e9c2e088bb08e215f42c584d70b0a130422683e5002e08a42e486bf0d761ae41db83b315f2261c3a88a4d1496291c1cf81490ec61d943e786e70f161e6404988190aae149428940e98b16163c1ec91eb01d21e9c2e088bb97d20edc5e940e9a3d62cf42be858b09ae1704074879b13cd22e63d385c50fad22b635f86b906ea0d8c131826108e2182a455d15f10ba4a0c00b82290d7e1aec2f385e9080e07b4942489f845243ca449d15f10ba4a0c0688bab002e08a435f86bb0bce17a420381ed250a17145e5488d8cc2195a442c5bd0b2921de2e081d690bb005c41f882f06ea0d8c42e9159022a099a42ec6bb0d7e179c2f4836b08620dd41108051002e20fc417800290a7165415384b9070d211e2e281d6907f1afc35c84690c15209e6008017107e209c2348bf90b7a113411490f912aa27dc5ff4827a2be30045e380d125062f545db8beb076e17148f091ff104d2116395839a907f005c8f58845000220bc2008407107d211660091eb17f216f48af8bc7002e0dd41b1884704ce49fc06884071089211e60091eb17f216f48af8bc700961004203883f108b0eac1d892008e5b1ffc396483f980247ac5fc85bd22be2f1c9418bd511062faa417c37506c600340078268904f457c5e3881d880e0e0a40dc23d02e51bbe35e86bb0ddd206625c84b0902300241d6480d8422010c0f347dd846a05ca3edd0fd0eee076c2fd83f28fb31afc35d88d48e3f1aec4bf85f90e3e247a3e9c58f06ea032c066804113791e4e01880cc8e9347fc1c247438a56197238fc5f90e3d1c8e88a872e8db717dc4b1452b8fd21ec2247c86703b1005e35f86bb0bce101c24787430bf614ac2148017226a262c5984017802e14ac13d86bb0d7e179c2148749001e06142f487470b1e15f41ba8371041607341e483ab0e76))))) (q (q (q (ReplayFast.packedGroup 6 0x1bde2da8bed0c2e49bc2ee46ed805a174c00a46cb805a005430b89808d1b45548a6468b800a478a332c05103d1198e00b8b5b03e62d2a30fc05103d5153e022842b0801104e2eb85d5136d0cf620381498b72262a08cc0170b1e16141ba836b044a111c3b689a702322b6411d8ac88233105c0fb86f9176903a635f86b90232182c19e814901d222f442085b90b32165c2c7857d089a11ec13e8407078109f601f858f0b1609f41c6433d81d2052408c88bd0b2e163c2c5857d0e9e0cf4203838d07c247ac23d803f01822f6403f81ed091d0e5e12e80e6867b046435f86b90c1622f442085b9152d052608c80e9108222f406885990d7e1ae48f5844d02921d3c569841703ee23243a841498b720f0420b8adf082e2b242dc801710ea123c3d98aa7113104660a48841117a166400b858f0b0a15f423c8119088e0cf4425841715a50cf6068837506d6005c11285970d7e163c2c5839708a61be4365833d07c10e5e1ba836b002e08942dc86bd0d761abc56c8795176a2a3c4c581f70132113c22888f90a9e23da08cc58f0afa11e40a480e9117a21042dc85990b2e1afc35e86bb0b1601541cb83e1071a101c20986cb151e262c227845508a2187c3318a0b0baa1a2c477807900ee216441488490dda462408c46638cc22fea30fc6bf0d7a1aec357802d140e28142a7c6890d161984331880f0c3d104e00b86bf0d7621bc50387cf13d10e5e06880170d7e0dd41b186f7072e1d3c4378bd3221a2bcc133845710d10e5e009833d0f9a16e437d433d8826102c2dc80170d7e1af435d86af06ea0dac30b8453005a28f451f86650cc61764320868d11fa25d487c88750446058c4aa9101116a46f41cb826f067a22942a78a890e81212e00b86bf0d7621bc5118a110f9f1a248f746f78b721bdc5e9898b08ae443457946f7802616e437b898b0f9b115442546f78b7246920a4c8bd108216e40a485970b1e162c37b83e1117a03445db8bd501d221042dc86bf0d7615f4203841715b61f3c23c8bf90c2e114c51f85d9114a1f348de47cf81a22f542f890f910ea1ddc88089d315fe00fc060807f03da1f3c60046f781d222f442085b9115205260a48bd48d97185c22989e882931afc35c898b089a114c3058bf881d322f442085b90b32165c00b86bf0b1e162c2c2844107b203a45e3840f13be185c37b8bf881d3163c2c280170882162c2cb83d901a203a420788cd175616e487c814921fa076443386ca919b1afc35d88cc81d3005c35f86bd0d760dd41b589df13c6278446586410b3623ac074896e908322f42cc88db002e210246dc0d1002e2ecc2e38b4117a123562d288d18f6621d2466c5d70bb2281a465c6bf0d76277c2ea89e2919308a430648a5802e0dd41b58229125a088c11280e722720c42074c0e9114922f60688599002e2f745d785bb117a11345f1801717ba1afc35c860b10ea2f7c3d986170b4219845f048bd8b3203445d78bcd002e2f742dd86fa8aa71afc35c83ab0aa64794458c61117f916662cc8b489157003c1d648a7841205a2450c5970bb6229a44fc19f15f9227600b837506e20dac1b18bf7171607cc5dd4899a3f622645b781f7158922660f981fb15911e66003879890d308ec4a1484b95fa44345584827a50e2f523ccc1a90075154e2cb85db075647942a945db86ea0dc42ed4149881e21ec2ca86c90ef6075c1f981490bf62f12365cbe5081e2f2a2edc3ab001226922ccc599005a1e642db85db0cea1a243658826906f132c258482f801a0eaa413d13f17c11b2e2ed8599005a19d435f86bd0d9622e453a47db906e2d5a365c7990bb6101c2cc802d0cea0ec435f858b0b0a15f428c838d12e6193c26d8a628bb71e642db8599076217cc3df85db080e0e3435f86bb0afa00b435e8a7f0b1625cc32784db14d915d636585748f33166400b86bf0d762f743cc88b90a2229da3ccc01717ba166401685850afa19d43cc8bb30a3225fc1808b5a8f3319d433b85c3002e1afc35c928910f643e422686c90fb6076c4728bf08b332cc43cc85988f9f2edc2478bf88f331b3c30b85d30b862cf437bca9723d51b3e00b8b388d231a6c32b4337889a0cdc46f45ef8b861afc35c83ef1342113443391790c2116662cc8b310d7a1aec2c2857d0a32144453d44dfa4de1782247c5c310f643e43648777038b123c0a4c6bf0d72075c47383f2827f113430841058f5217ca074c1630445005e35f86bb0b1e161400b80e9020a0ec409f814917b607145f285e70bd208440ee844311560d542f788db0cee22620e2c0e902922f940748149175e171435f86bb0bd207b40748149175e227c00b41498292137c226884b038a1bdc5dd41c58292137c36786bf0d7617a48f08407038a11344c585c311410716425814909be113409f81c50f3223244c541c58292137c3678475027e212c5d890e9173645641ba8371038a2dfc226801704521afc35d91e10bd2101c44e88b10eea43b40b98aa300121a423ccc13f1762232c5e046cf8292137c8f08407152e16fc2e18bfc8cb3064c0b945ef87621af435d88690b3a166446844df820a0ec400b91eb066f20bc1d54149802e08a40a488270e9d05260a485ef23d604fc08283b101d20cdc3c8839508a60edc1dd8bc515620e3421e837501a204141d886bf0d76162c2be836b0bd208840d484df1145) (ReplayFast.packedGroup 6 0xcf68f58ba2822f03fc0078ba706e20d8c164800d15d6002459886bf0d720dd40e5879f121614b422b8611174503fe59880170d7e1af435c858f0b0a03fc2d685ab022e003413d83a3074a14b42208611067a2c045fa8bfb12e608f422b8932867b0dc41b1816f05921afc35c86110da62cf208bc0a301a22c9a07fc0a301fe03440748bb081ff05bc598858f0afa0dd41b88363001200340a080cd0396045c1d883a3074a0cf457280ff0a96065c54e454b90da22cc044881681ff0dc41b1816f0592005c07f8b39153a2d142dc81970ca60c5207fc6bf0d7a03fc4c988910b36265207fc0ff0d7a115c40f864f23d62fea19ec37106c60dd41b58b32822f162c2be84db06ea0dc40b7800903960d8c1b58b3306e20d8c0b782c913862d12051c6bf0d720dd41b88363039e0cf405191e50012003408b83110c221e7c1d3878103960b24277823315f2270c58044ef9736270c5d34117814600240e791e5067a045c0f68b310b8e1afc35c837506e2075c39782a709de152c5cd81cb0cfa221c1d1861113822e8a2a5c017173a1afc35e85ab04f60ec439b8b9489df073c59881170b8e0dac1ba80172482088a051c33d039e0dd41b184ef01460cf408b81ed0d7e1ae430686f5166203a436d85c70d7e1af42c7857d08f21c2400d854b0b560ec438b839b0ec643f43bb81d907e6219c5d44717839e43aa384c6bf0d761b744a346f581d22cc42e386bf0d7a1ae422686110f2216b40c586f5172e152c5c946f588a62cf236dc0170d7e1ae45f38bd10db6113430888568db71afc00b8b9d039e1ae48b3860d23e113be19e811703da2cc42e381cf002e1afc35e858f0afa0dd41b1826108f61b4418881d70e521cbc88090ed0ef613bc2d685ab03160ec43ca86db06661b741cd8bd08dbb1d442e9894289df03a45988017179e2be45f3879113a625c41f7433d839e0dac1ba8017022e088c0f68b310b1e162c007800700161b0c0748bcf07c22be45f3845502fa08a43a88407081e0e345e0417d81d22f3c5988af908aa005c5f3858f0b160f842be847b0da22fa437a833d071a1a4a08bc0170b1e15f43b6811709de003c074847b02fa05a4361817b15f22f9c368888917d208ec4d3417d89de003c07481170eda1afc35e858b0afa1ce42d6817d02f61364368858f0afa11ec3e086d30e2d13be08b876d039e1afc35e86b906ea0dc41b1826109de132c38487470b5a1ce407482c90f821b744e18311074618423e0c0170f991d1e35f86bd06ea0dc441081c28e1313bc26581cf022e0dd41b182610eda000400b86bf0d72163c2c2837102d21c2400480cd03960b2413d879f0882184403f83110dba2202384c169039e045c1ba836304c21db400b858f0afa0dc4074847b0da20c4438481cb0e8e2f445798889134d1d1e08b81cf06ea0d8c13086d1062213bc4c48b3d0f82459a384c37506e20dac1b181bf166513be3a381170eda1afc35e881501d21c242778738902b073c1ba836304c21afc35c800909e21c2433e83110c220e9c3c088a28cfb221c1d2867c8623073c188889e8e8f073c08b837506c609843b680011662005c35f86bd0d72163c2c2837102d21d1c00480cd039616ac13d879f074a1104308807f117a1f543b8823512691d1e0b481cf022e0dd41b182611662171c00b80e90da21d1c0df8af917ce2f3c00d911315311d1e00881178eda2cc42e380010d7e1af4005800d000a03a43848169022e1d1c2d583b116822cb2384c6bf0d7a0dd41b887090e711d1e1b883630016132c164800d00022cc42c7857d02d2045c40a886b0e8e11e459e82350da62e9a3a3c8150e8d220600b8bf503ee2b72435c6bf0d721b745d38bd722ce11343089148902b002c1b181cf06ea028a3b6c1cf06ea0d8c3b6800b102a028e13180a323d520563b6800d0d7e1ae4306858f0afa11e413b8b3c8f2b05cc5d1476d902a05a40e780011662005c35f86b90b1e16141ba83710eda003c8f28009019a072c13d879f0882184413b807f15fa067c3ca88d6902b073c35f86bd102a21ac3b68ae9001e479400484f116da2a842d6823316fe065c440486b8d7e1af41ba83710016003400280e9038616b45bf48158d7e1af41ba837106d60d8c40a800b001a001407481c30b5a2cca40ac1cf0d7e1af42c7857d06ea0d8c3b6800f23ca00242788141019a16b4551886b102a22040438ae48edb073c2c7857d08f647ac2c7857d08f603a40008b31002e0dd41b188b504ce2bf45f88be91112008c3b688eb867a01fa3a9d1090ea5239e13591bc91cb013408748dfa3d22d6a46dc8a514412336176886711931aec04c8a1d0cee210a37ec6bf0d761bf245fc7bf0ee522f61ba837106d60d8c45e84171596103c45ec0171786104456b48b58b1e15f41ba836308fa099c13b48af82f6098a454c3ef0ef61c42452c6bd0d76289c2ea88f690df10444c54733802e16e43998bf090d3442456a485996f2114c5b9484b84d627da424c00f030d14ae295869090831afc35e86bb144622bc2cd8a269053010408d808089e30dd41b8800909e1203e35f86bd0d762f145fc8be909721a2452c8a5d0b3622fa3e7c59d02b51ce600b873917cd1f365fa81f3170d1be61db86fa8db7005435f86bb0db6251a19dc0170d760dd41b583630806013c02280510606089439f88670675)) (q (ReplayFast.packedGroup 6 0x2cc400b85110b0a15f428c801b013a09ec5e186bf0d7a16b40c586bb0b162e040be871102ba2fcc26084b914a61904528417d966214442e1877b02fa0fca08bc19702e503a61d08a6e813b045c04e801701d2067c5d940e9822e027459885c3033e144400d80a3166203a4259913f080e103c1c88baa833f028c15541179662170c07f8b31002e163c2c284470036028c89f8117117903fe2888b30813b027459880ff039e142c43385990b86006c051837506e2067c87c90fd03b6076411481ed047204642988525079207340e5816d052e062211cc09d01fe005c2c78585088e006c382823906ea033c0e7836b044a22640b6839104ee12ec06b812a84ef073c1ba836b002e089444c816d0b1e161422388670cea0a6400b86bf0d7620944ea805b08262b5a11cc1cf06ea0dac00b822510ce142c35e86bb06e2026442186751082289c47c81cd02da0a5444086511319067e07f8b31039e170c00b86bf0d76163c2c2837506d611040cf88bd044a026433a88f9144643e44c590fd0eee17dc2f787d4833f163c2c280170882073c07f850b10ce028c08c884323d21f6c5ad41198146067a07fc5850afa146459885c3227e027405181cf166203fc45e819f12fe47a408c8617081e175c2478bc48233005c5ad40ff81fe04620cfc36b06c647a418141199662170c89f4117872243e42ca84b30eee456c1f98a5b096103fe20380ff09660e4207fcb310b86006c05180e981d212c426583af01eb113489740e98f161ec204ecb31002e2f9c0748417013a2b52074c5850afa146459885c3240e0fc43bc87ff002e163c2c280e9119a027422340e9802e2f9c4c08682813b028c8f48b5880371afc35c80d101d202740b780ff176203d4114801a81eb03a407f8bef01a22ec404e816f1662163c2be837506c603d423c82630f2222da07ac0e901fe2cc40688bb10b8e43d407480ff166203445d885c70d8e2cc407480d101fe2ec45f780f5022e17ba07fc09d02de034435f86b906ea0d8c07f8263023208e207fc5850afa03d407f851d013a0344445858f02de2cc413b85f108f20c440cf8279046a459a188c5f10bf647bc428914884ef03d407f86bf0d7208e4226861116b908e607a80ff0d7e1af42d583b104721d8c1cd8b5484732cc407a80ff033e171c05180170eee0fbc8848806833f03445a6401b8c1a006a0bec6bf0d720466226860a81eb02740b780d11662163c2be847b23d604640be819f0e9e03d4576419f81a205bc1ba836304c2005c35f86bb0622459c4a1894717a2175436e417d96620ccc4448afc8233034404e816f06ea0d8c130858f0afa11ec0748b31002e2ec45f387910036269c11c40ff808e028c001409d8b1e15f407f847b08f21e7435f86bd023216ac2d6858f0afa03fc23d80d101462cc400b837506e20dac1b18b910ea644240018225013a011c18b411981fe03a42ab8b9a822f005c5f380a31662105c43440ff81d203fc5cd811902fa045c0cf423997d2005c5f38bb106ea0d8c57c826704761c220cfc01701d22f9c0688bb116621afc2c7858b0b0a0dd41b5844107b22f04207809911e21d4450889dd044a08a42fc88bb0d2644e4368411782fa046400b80e917ce03445d880a316621afc35d858f0b0a0dd41b58117044623fc47e85d311e21d442238229125a44243688be882fb03a45e78b310d7e1ae43c884550c22097457c411782320344051801706ea0dac1b1817d24a2039c1129109022d05f60748bcf01a22ec40518b31002e163c2c5858507c20e34203844722122be40be845504521d4208cc01701d22f9c0688bb101460dd41b181ed0e7207dc56a9251221205f408bd1eb04cd03fe06880a31662005c1ba837106d60d8c07f8b91022e1dc48848b97002e2e74068837506c6098457586d108aa067c4d3411781fe2e5c00b8b9d06c60dc41b5837501a22e44598811704c22bac3688455033e1c2208bc0ff1662005c5ce8117082e2b1c0519108822f03fc5cb86bd0d7e2cc41b1837106d60dd40688b910b56171c1d886b9022e08a43088ba308a60f0208bcb310ea2114c19e40ffa3d603441b58375002e1b0c11186bf0d7a16ac1d885ad01462cc439980ff022e215c08c885903e6480c13b4119822e222400b8b3110ae1afc35e85ab076220b436180ff0e6616b40c580a315622e0c57e81f302b628d438681790dae00740598238822f1afc35e85ab07621b0c07f8b310e6603441b58375002e088c2d6818b0d76045c5f88b8303e623f447f815b0ba622a208bcb310d7e1af42d583b10d8603fc39980d106d60dd400b82230146045c5e8839b0ec643f408c88df1131045e38e837b0d861af435f85ad0316034408b87630e1e0d545b981f302b50d5635f86bd0b560ec41cd411786d60dd400b822321fa1ddc1f783f3082e102c08b8867113a046649681d6822f076c0ec826d136a07cc39a40ff96621ccc068874f176a114c37d40a39662005c35f86bd06ea0dc41b583630002028c07f811701a203a43a78bb317222ec400585ad0d861e7c0118aed02f6088c22a86d111d6046208bc0ff001e0034575858f06ea0024066857d06c6050435f86bd06e20b245d38117074e0e942d585db173616644508355111e1944438411781fe003c5d3837106c60b240068aeb16621afc35e81170b5a13bc1d1890b08ae) (q (ReplayFast.packedGroup 6 0xaf40b88ba70d8605e411187c111b9098e00b8bf500461a2400d8a9301a21aec357837506d60a7c14b864d0c9212cc276914b096e1d048ae82cf044a22044704239802e008c34d8bf50d12034424386bf0d760dd41b18333053227542fc823904c6248a199c0d1090e008c34d801b16ca013c00b8bf50d120ccc19b86bd0d760dd41b1833d0bf208e413189130dde190c4b3433d8d7e1af435d8a7f12fa190c52c43378d7e1af42d5801717ea008c00d858b0b0a13041c484030a161eba199c01700461a6c5fa86bf0d760c4437b89d503da1f0418bc29902d90c4630b861c82631a245fc40d1803601441ba836306220344098831704d2079c2c2857d1376146c20181eb12b246dc2c5895b0532000c004837123160364261838f0d7e1af42d581cb080e07b43678023002e1d9c40786cb24e2187218bc01b00a2449c0684311803601448ca80d085af163c1ba879284d709ac302427d8d8a057a13dc58f0afa026c3e9847e84f30a9c3f042778c9a48343f142398046005434d85b70c2e187436187c10ce507163ec802c833f238c1c24131907e006a08cc17902f628d2011c01717ee04c45dd85bb0d7e1af40118bd910f61654389916d0e5604645f785ad0b56062c1d8839b089a07145d486c3033d071635f86b902e608d411488b0823307140118bd9002e2fdc0988bbb0b7621d43d985950e5643e43db837506e20dac1b18239071a0ec408c8b8b04ee09e430b8bfd23d611341cd42798b4a2abc2ef427786ea0dc41b5836302322e2c2cb802302622eec00b8bf70b76300443d81c504720e341d888750f661ec43dc86c924ba09dc2d2818b02d2089413e8b0303ae08a411d86d117f909de1ba837106d60d8c08c8b8b047207142cb802302622eec00b8bf70b7630041c683910966163c2c583e10f621ee400d86bf0d72185c2e98bfd0c9a0a7c306816b035222b208cc239038a04c45dd801717ee16ec600887b0e260e341c884b3076221d43d987b10f720dd41b5815503e6088c08c89f91805046635f86bb023223d447c859b0c82056211cc1c5002e2fdc0988bbb0b7621ec364801b0d7e1ae4203842b15be07dc0eb9271045218345fe41c582622eec00b8bf70b76008c6008595054e21ec38986bf0d76163c2c58585179607141ec87d7098212e41bf89f30ba627c20e2c6bf0d7a163c2c585ad0b56062c1ed81bf033f2e3c44e815a828b10ac4c74023802e2fdc0988bbb0b761afc35e814517de16ac13d83b1179616541538383070a101c20e8adf0036011425986bf0d7a16b41bb858b162a000c006802309e203cc03f816301b905f60c5816a828b005c5fb801b107e2ff430b8131177616ec6008c030cc243e443a89550f6616841d88553066e11ac8de823b160504c60a28bef01a2006c0288131080e10042358b03089a005c5fb883f17fa16d487c8955237a08a411e81eb1752003c4ed414581a2006c0288131080e100435f86bd236e16aa098c01717ee006c068883f17fa16d435f86bd02622fbc2d5827b076248045e54131802e2fdc00d80d1107e2ff42da80510b0a15f487c927112aa07b40f481e7045246f422689eb0809006e00d8b4882331afc35e88da81ff21d43d9918281d31bc438140a38316169a04ec7b30fca169c554865a8133144489f401b802e2ce405185f10b1e161400b801b013a09ec22086bf0d7a16ac1e7837506e216b4598857d06c6026407f81c3026222f428c851101d2082413181190e3d04c607f80a30b1e161400b801b013a09ec220857d026214640be413181fe028c2c78585002e006c04e827b0882026434f869d0be21afc35e85ab16621aec357837506c6143c33a8a23144e17e430c85f71272284c13480a5074202144398a19028a04c4273857482fb02642f886bf06ea0d8c50d817d0bf2098c49b40ff8146163c2c280170036027413d844101321a6c07f40998dda026207fc09d0d86163c2c28017003609ec220857d06ea0dac07f819f04461464074c6bf0d7603a447989070ba624120cfc0ff013a028c2c78585002e006c13d8441117225cc0bec6bf01321bf44648a1b03ba17e449b40e983da1afc35d90f70df9028e35e86bf013a16b41ba85ab00360f3c1b880e9038605f40c5827b1662170c051819f178a2dc48748bab03e6056c3878a2f21fa07120cfc09d166209dc0be40e982fa006c04e827b0d7e1af42d583b116621b0c11c819f01d2027459882778d7e1af42d583b10b862c62074c6bd0d7e02742d6818b0b56006c13d8b310b861aec35c8bc7172a1a2400a887522a643b411481750c22195432880e8833f0274361817d0b1e161400b801b04f6110435f86bd0b560f3c2d68b310d76162c2be819f178e1a2428c84c10a22287453b8a7b14a6175c3218907137e25ea0cfcb31013a165c00d827b0d7e1af42d585ad03160ec42c78585002e11040be840f033e163c2c280170036027413d84410d7e1af42d583cf16621aec2be8ab30d1214642888a1c833f103c2e187370eaa1d5c36b8777003e007493e86bf0d7a1aec511819f144d08e62e18b191789067e16b84f3092609fc333857110aa1fca0bec01717e205f40aa8b31002e14442c2857d0a32006c04e827b1786163c22086bf0b2e1aec35c858b17e6130425c8a1514aa294c5278411081222f433b8357138a240c104811882fb) (ReplayFast.packedGroup 6 0x100c1c684fd0ab614cc24b80d08d3f178c4ac869d87560ebc2ccc5590b3119de10585ec8c9f0824453864f0cee05b2349c04d03d119f611481e68cf300040f481e702d205b433883190cf119de18c86768cf30d0433bc283005919d62a1812a8ce714fc095467182da0b840b446678dc61f120ddc1bb02d5198e1de83828c9f082445382e102d918d600783aa8c3b02d400e461b894618ea30cc1a90bf117ee005825d031117e60b4832102d517de0d581688bdf003c1d74487840e0d9c1ad81e503d201240b6816904d20c940d584868bc701442004449892a11f2222c4490b0611122c5c049049e002c2c580f68bb707ac18d81e68bab0904148828d0ba7061400081e68b4309440f3459b836a1a822ccc4f704c5164e22b83f28b0b003c0c2858503d5109e21383c501a1163e028800f0c3e162e0c2858583ce0cfc2bec2db0aad15d60f5855703cd15ce1a4856902810d0e1a181408aaf0a2418d802c8aa70b6c016454b835616c2298c4a307c114960a98151000e1492296c14d029e0c040834525835200d2287c153029a143a28ec14f02a2463a287c24f014d13ce8da871489e3053c0a880da89df0c942f184ed891a0e42273c5e90bd60c9426bc5410d2d12ee24c8609050e18ea25bc3b70b4a0e6c247c72b0f75121e2f684798bd2110624f863a882709440f580010311102e2b2813a87b718343098a670309040e1a1855f020604f21ecd0ed22020e743298174878313e433843a78ac60e920a5c0af015615941a4814a874b0d2c356437f8b76075a1bcc42908010dde0fb9209148a075a1bac3d50b610dc6128880c86d710f41c643638086079c1a081e886af18a41aa834f0c150d56314860e867b020403e828b01990cee06f80db05c6462a19bc43f066718a42f54317808a10bc2004015802a494a16bc015162509ee00a916084c700542b94067802a019a0d0c0150341075600a91b882e300548e54119802a1a8a068c0150b2500b600a8378804718ec31a8287003708140f34017802a079c0c28189040a0b6c1bc4015803600b48f58015107e1d3c01181710cf211343cd9104802b0464068836b06ea005c00d86bf0d7200b430688ad002a1b0c11191eb08e21af42d585ad05ae20fc38e86631132013c43e41198d7e1af400a85ab0762006c06886b9005a183445686c3004605c433c822923d6113441f81d70e52440408c839b16e5046635f86b9005a183401181710cf2006c06888ad0d7a005408c85ac802b006c016883f004605c433c91eb089a00545ea893b17fd005600d802d107e1b3c01181710cf2219c17686bf0d72183411491eb0d7a1aec344801510ea43e488090fd03aa098c4138a7f0e4a075c2eb83f503da2292131c02302e219e443a9101005a47ac226890d073d075600d802d23d6113441f8bcf130e0e7a0b8c1d50046098c2db86bf0d7200b4306822921f243f40ed857d0b16006c016883f09ae008c35f86bb02e21e6c3448a6c83ab1afc35c802d0c1a08a400d91eb089a20fc0688023002e1af40ea85ab076209ec5d98bd10b8a076c188c991073509ee01185b70d7e1af40ea85ab07621ae4016860d045221d487c910121fa076c00d802d23d6113441f878c83ab075400d802d23d6113441f80d10046005c13185b704f62ec45b7874f10ea17cc880914507360ec43d3859d071a10ac44c815a84f7098c01185b70d7e1ae4016860d045243fa131c6bf0d7200b4306822901a2008c00b826283ab034435f86b9005a18341148023002e0754131cbb30b8a43fa0eac01b01a21afc35c802d0c1a22b4361883f0b1e162c0ea81ed0baa175c13183d90666232c928869284c7006c06886bf0d7200b430688ad0d8647ac41f858f0b1605a4928817b07c21a941c641d584c6008c2db80d10036005c35d837506d60c440ea827b0a160cec2158225062e23a20eac01b01a21afc35c802d0c1a22b4361822923d6113441f802306660cec28586830ff2200488086c903aa1d3c3d3839a8667162c2c7801b01a21afc35c802d0c1a22b4361883f07b247ac00b86bb0b0a0fdc22583330d2626bc14c800302f605aa199c00724a206a403b80388623098c01185b70036034435f86b9005a183445686c30cea1a2413d801b005a20fc8f5844d17aa20cc5f5427b8036034435f86b9005a183445686c323d620fc011858f0b1609ec1c6833b07c20fec380427b803600b48f58471107e034401180170d760dd41b586250856089418b873e84c7008c2db80150baa1a2435f86b9005a1834114867302e303445db41318a161134202402d804605c400a8131005a005c3b380d10d7e1af41318bf3176e175436585ad031643e443d90fd0e26075c11a8ba50d86056c5c2426382e2005401186890d9d04c600b813117e108e620381c5889a10020b8cb3d00461a6c5ff801700461a6c5fa80d1090e006c35f86bb06ea0d8c3448b65009e08e4176817104c609ec48487c103a2071400188af02d109ee00b8bf501a21afc35e837506d607b4111922d0ded098e00d804f002e2fd4011868901a2162c2c2837506d60cf426184c10006098c112842b0a9e046c13d807c84c71afc35d890902da1f020b8c0d1090e008c11c82ef05da1a6c00b8bf50d121a7c34e87670d7e1af435d837506d617e430c861b062221d42f985ad21da1ea40c58263053a)))) (q (q (ReplayFast.packedGroup 6 0x40524b0cf8f0b6e3e1a0e2c407038a0e6a4afc3b70ed21d74401c39b0472200a4aec23b08b625aa4abc5b50b6e42924a9c15b0ba219624a8c18905b606124a7c28f1295253614f815c929706140c482db039925264a485b50b7a40524a4d0110b6e406a4a3c3b907351f3e2ca90f90be60a9c3db91450f9e0e0a49fca65127e0e0a49dc93b00692516142802c928716dc2de90ba8f9f1f3c2ef494189723a9a49fc5d70b4924f61288188927703bc0788505007124e603d807f0a86049a26cc02d238e163426c443f887e034249bc4cb0bdd24d61d884cb115502ee05d85a49267064c0c88c2e9263046c06d492d808a10940688461080124a620284010ab214d428d492388ce109248fc07b1522020248ec5bf21f5246e8ff8886917722ec70d85c51bd5245e0a7815300f524561248182922716dc8ff491188da1ab2486c6150b65242e200855b0a3524260d98182920f0ee4611490586420c6433249038d121a0a480c15f0bc21edc38748ff887e049404048fd8b8221ea106c44d0bdd048e091820d00f522be19f802c884b109445748f987720e7247bc33f068249da47ac31f0d2d23ce4798e150b8237aa479c5bf0b8e37c2478c341031123be003818691d7001c8f448e9869a0502473c5b50b292396232862b0c1d238e0a8814f01b12386114818291bf09442ed48dd83da0bb433248db876222aa46bc25103091a7623484050d3a1002466c2350cb1232e1dc838491930a0413448bd8a6614ec20143eb881e0faa3acc5c707e519f61db85d9870a489c91045d183da19f22e7c87b057a45b40ba44c780120f3c1d644c5898e160426245cd83da20a20fed1ad03f909de2ec8277070e1d743ac87130f72173c0af42778ba2173413b45d98f6221ec49287b90e2619342ec815e9177170c2e38df6917316e42078924916f08a432c48b5876e1d22459c5110b86447a0cfc193076e067a458c2290c2522be21780d0915b166420248a9915217142dd8e2c915337dc2db8dee914f49cc26048a5a3164634451c4fb0751228622687ec913f15e428d489d8b8e497a44cc5b511cd14ae2de852a912716d493840ff8b6a03fa448c5b92409223e2dc8b1e84f7010413d453d835214f237ac5250de9109e1e184268b0b161493b46a38d461002445c5b915e1210624a8840817709fc05d474785b61d1a3e2c4290f89207e12681848b1f163c93b41c98016207a0e3c1c906da071a33cc20b0cf11bbe02286ee8b17162c2fd450f8092143a1bfc1f706fd22261288612902b0c0447243ef8b8e0fba079c15101e5200619388148f330124400456b80961e621a8c3510ad51bb629286ec8a5b013429643d987b2169a443c3bd07091b3e0c38189034e0694367488180a2100a43ec6290b59210624b838c8a430bd43e940bb892602ec43288408a3f14842bb851e90e714dc34b487185020982436c21d02d121ae141834702f20982434c20b03c9219e3d4864c90b30114201409d8cc2027242bc1f1130508b62e0822c909716f442548518c521832421c4710809210613f86228cbb1a6c32e483f808a10c42014793829a053c0858b168dff1f1c30043598b6e1e4a161c3590dfe02fa069c0d3058520ce39b80d0905b0a0411348279cea12e4735482583e2056a369c7f90da520861db8b40903f093c0c248178476170430140fb81f614e4094481580f219d2408c28b019d203e28084c0900f10a4201480184ae07aa3fcc3ad092e0eba2e7c5cf0c991fce194828104410e6691483988fc7100c24a84048fc308743c0843d09df17ac27785ec8fb70f2440845538602013415a829d137607a40b58281068e081c2a947d98966037a3ebc3010cc915ae2b586ac8fab17042ca47d384a6090c01643fb87ea0fec351457d867e05b42be816a878b0f141c747cd8b6a17ca3e2c3790ab6100a3e0c253018200b407580348f5f0f1c2d747a783f6056a3cfc5bd22a51e76128860e8e6712e439988188f370ec40c585b08f33054c0a6800d08d602a23cac1911126440a3c9c68909bd1e460f6815e8f1b0b8416c81868f0b0c8419285ec8e3f0ef433083850e3e169a3c0c21d02d902be15a816a815b02b400080ae8ee3041c3b6c53902551d9e1e7800907551d4e2d685af0a060b943374751806a00ec25286f28e9f1044899474785b205aa39fc03b006a13dc25280d08ae316fc93244e184fe124c2b844dd89c215e426e4739881210343a6473789fa13d41d647358a72146a10cc21b042a00b2109c213043200b2399c78507091c96192848c8e3f0a9c3dd471d809611ac20040678742019c1c6853b071d1c5e30d921d0c751c560078635075e13dc1f14709850e12ec30d86348e07002c52046fd88e2100237bc4f90cd51bd600381a924a2039c541816b04b614f400a46f18936156c23f46ef8862087403f46ed8352001c90d816b24a21b760c3834705b2005236dc763073514f6003853d05c605aa29ec0350a7a1e62369c3e307591b1e10086c68da307742fb46cf849a00b2365c1ab05ca05aa363c207035607740c1833f02d60b64016464f8412193a362c4990976079c100820b2389193e0f381e906c6193a361c34f068a187a35fc347067e187a35ec31f03d11aee2b383a48d73159c1a286ac8d5f014435185e28d4b182c30982872389019e0338561071e13d406846a38722) (q (ReplayFast.packedGroup 6 0x454a3fbc5b90fed2c9e2dc89c2963f06448f38174963306440ae4b15a2d205da589c1f122052c460a6814f009a0422587c42907192c0e285810896030f1c1c74aff882e2bf60fb835895f308ec42548cf88ae08ec4674af58356060a579c5c703ad2bb656f8aec95e3170487847238e46075a3c9c7110e1e1dec87e879307e52bbe119889a95db0dcc1b48add04412bae22d839e95d308cc0b94ae586f62c142c6814f0b0e054426080da95bf1474582479383b2142c176879295bb16342bf814d06d216442c383610a321e4c13d8302910f12f425f80d084f3221c13c8a9e95b70a240e54115800a045256cc53b09852b5e0d382ad02d52b562b084da951b13fc5464ad3956a06241a6802c95970edc9154ac988224472563c16b0aae05b2562c50323f92ad60c3828303112ace003800f07b92a862808aa0956306ac0b54541851e033a192c3250d2d111624a8443088a15042f44aaf9f3614447d24aad872a0efa22fc39508bd2a26142861094d329a47774a7f864e08824a2c3471289271e25089c706ce032a4e3c075151121562ae85188e7b0d1c19f81ea8beb0a140f344a7894e29fa2ebc2010a5f06dc0b444b7851249ea167c53f09850aa60c983b7138e12dc2eb839b13ae122c3af8769220245143d1916d02ba169c0ba8173061a0b3c32182a90e7a215429785f510e9175e4e385d7096d22be16c88ae8c5b18b42734aab8db20a9c00f838501c22aa625980dc954f036406e853f02512a960c89172954709240d78182954303540784a5184aa29424f2c5d50c1903de4f280f6906720cc23f4a9d80a20bec12681ea893312643049278953301440f34a919522147a54bc7750f8e27da4b8c04d12e2041a44fc533113e130a549d1c30a352a4628d85350bc52a0e81a8689205d174e10381e8827b06942e940ab814e04f40554305860a2a0a547c00b03012a2e29f81269513150c0944a8385a2231253fc2930195174e10082410ba50a1e1a382870059126e03e849b01360cf253ec62914f717ac2f38a778652123253ac53309ea15640684a6f88220fc2536c4a30bcd1a0628885c30d0129ae2b0847c94cf157c0864a6388560e3252fd055047a408a2e8c191220617440b94a5d8236247a502c04f00a23d8a212c0410849228e02088a28a4b001c29243ff892e0ffa1bbc5bb06ed26fe1f289be8e3b001c38e453d86da14f24e0c5bb138127362dd89cc8247010c091458b809a2812287c58b0016143a52dc0c1000a00e2496c5b71ee5248e28280da914724b428b89228a0b141445143cd879a098a52cc11b020d295e049850b05da04b4087492d924614544964a55808a1a72529c6130d8b1b143064a51848a00b24c9c00f0a1e01244c94a4f880e0ff202dca6500b60072526c469075d292e2519238949311341fe4a478ece131c1e781b50ac2465c2d848ef836a23ba327c0430c9d29168c58581025115ae025846b001a15aa12ec25d103d27a631485aa90af170442b481fa20243b41cd89e902e5200e1db8a190e560a9c40145258c3214940d492510402207a521c1ed113529067fc85bf1fe928fe0d58186947b05ac0b681a7042528de7e88c992462410a515c49f1455207e40f802c945f16c4515c2910c71289e23883549447142c41f4a219c6616fc70d49038b6e240a50ec5c50b6e417a50dc71b0cb12866388871b12a5285650a90b30b8e419a50ac5c50b86416a509ca13217e17048334a138b8a16f48304a119e1228362e28f34941745b44a94a078d361a024dfc9bf0b863ef2502c20f05f207a2501c4070bd9280624d89f9851e03324f9c5630d5127c62e085c51eb127be2e385bf1e2127b62e385c31e2d27ae31485ae93d3062c93549e7886217b24f1c211086217aa32ec5bd0cb9097630a86028297052c314825c93c307b42f549df915a464c01649dda0e2170486849dba05216f481349d98b7a32aa4eac20b0b41274629b85e6939b17142e090de939741cc2de906c938b27043e490809387270c2e185bf21bd270e86785bd219127062e285c7219d26fe2df85bd1f4d26ee11d81da93731a1c2f649b78cf649324dac42d0a2a22024d8c5c51e8126be4d785c30b7a3cea4d7cf410b7e3d624d5c4e702d9269e2da90d28ad70eac2b583ae93371efc2ee498d8a16263232ec7b10fd21972456c20715090ffe2c1857b093a146c1ff471d8a4a266a2c2c2510b0915ae2b5846b115a1c724d2c22922a50486090833c933b08d488c4209841205b2212c42501a214541ff499b8c32039c0d49251030e05ac14083470f1a00b236ed21b035605ac36e81689333127438a49958f1a0052327c64f0412245a12ec47504ba183a4c9c24f0b0920761d8881c932316e488f498d880e22024c4d14514c91f3e20e81fb0f9d261e11e8092887f10dc21f498183e6075a4bfc40f0b7228e24beca390e2125ee2df8457225d25e62df859492a7064c4a9494f818201f20a5c89508ea09742fd870312f2253c0a54979912a11d412e85fb0e06052c01883aa9247101449184028d6f098430743f5880a10041fa86350b3217ba2d1c6b70d6a168a4bbc579028115be0da8702847f15bc11f49758dc21c4209ec569027925ce0c9882492e30c9c0f447fd8b6e1ff4481496f89723aca4b5c50b080525a615e85fa92cf16ec0ec4165839605924b1c5bb0b8a) (ReplayFast.packedGroup 6 0x156c24a80d0869f08040168345069e07aa5a4c5030cdd1af62b082d689eb131c89e87050ece13d429d85611022034204ac6a1000e0f5c4c7803909421c0404a806b0d792d1e21e898e968b0d6c1b38260967f10740fb85e0967b11541cd49e3901a278c25d87ec96732d3c88783c7166f1584588431d821e042418e867486232bc422d8310966720fc3f6855b08622c3c420839109fa470c06843158cc20c52597c1f115e52cae234850c90ef08d443b4b29915a05ac0b6828900592c8e0b5803b15420e3a4e2c17f1389031e14780c6963b013458dc20b166207a40f3828382da19c41418a3c962f013c2014b11871a0e3c24a870e80cf18d4455849500cd2c167cd80451a6d2bee20e8924868704241a1810c95db010408d880522520d0c0844ae58c1e21943054ae3899602724bcc453108a25e24cbc3bd033a265a441c72b054e08e61cd82390705071643a88832202071202dc19d0daa451402d4abf8dae44041dd8abf0735052622a814895bf04143254add880e20a2569c5950776466a563c28b018d2afe045801c9553046c24d4a9b800210ac2014119853a04640f44483882e0d62012c4a5004a033222fc48308bd13e62c484f9115611fa54bc35b06ce099a544d1cf05020d6c13346bd850a032a34ac69506521af2432c34f0d591fce2f387f30bd514b619f852c89c30c7c016427f89c2219413f4a87852216a430d429385262a2253ac3d5071d295641e8d2f1ec607dc7b54507820e042c027851885d70bac283918a805300a48c6449d8a761274068436189420d82249c50705d619ba22fc54d08bd09fe249827e94a32954528905f03f6359252acff71a9607dc7eb4a5183e607c46c04a3d86320d0401648f182da05ac14e88f10a592786288912e93bf003c0c2884902d605a44e2c34700ad27060268584932b18a4305438582ba0e1414f8aa892eb0de440381d5161d25c633d81d887470e8c24b83e09163000420081d5080513a621584e88d0b172c91041db8d0a076c34c88b0928b140c24b80d0922f41040ce8fcc91c7399c0cb8e70915f064c62048a39e323cac1de8c60910f064461d48619dee134c781485f889a1bea232c46501a1213e21e8390909b39cc0fb8d0088bb12041f3845c90873ecc0f98f8a907b20f40fd81f11f0d20f669d81f31a6509fe13f80bc9067156c1d7482b8bde1fe42ad80d0902f0c0430f80150fad204e0f8815e8dff0be44b8468d8b7a1a321f9c5bd08ae2a5c1f941b18c2e1bfc43a41ad835a06c401641278a8a0cac0934811892a1fee1e8838c8fa710d416b47c986ca0b8455347c193821f244e285b920e50fa63f3875f0eca440488d878b10ea0e1c1f488188f2745ac0b9405780ae26523a6c05712891cfe02b8a508e1f015c443428780ae0a1a37ec05714e91b7602b88ae8d9f015c56346c780ae20ca357c05715a50f3602b83cc8d47015c451469f80ae28f234ec05713bd10fe02b843e8cf3015c36e458580ae1612212c05708490fd602b83f48c4b015c52a45f580ae1a722ccc0570d9d148602b85208aa7015c2a9421380ae084a10cc0570431164602b86788b1f015c39f458d80ae1f4a2c3c0570f810fee02b83fa8aff015c2cc457d80ae15f2033c05700cd15d602b86c68aaf015c2ba452d80ae155a28ec0570d5d109e02b84268a1b015c34f44f180ae163a274c0570d45005e02b8016802b015c00a42d780ae0b5a131c05704c5068602b81a083ab015c0ea44d980ae477a08cc0570231034602b80d0805b015c016447b897244721f6c05707e2443c8bf800107d90fc61e1842107190fb653a840486e710a40008379236e0e321b7c42907210da6025884286c301dc408431382d20e342f285ae84fb255487e845b0476170440b81d70c2a2782058c047026a02c20a9c0cb0de617d20a8c97514e5053e2db8594829b14441f8414383162092071c04b0df902de0fd8358811b10444d0405985da24ba02bcb3f00ae14b458b405780ae2afc02c804515b901660a9814f15ca245c1898b2880af015c57188e3162e0a64576405780aa238c14f8153029a0da41b9805700b22b7c58d8b170a5a02dc5918221009e07c4597815f1026171c387808d15f5016602c80e30b0e163426140e38a3a238c14f8b1b162e14b405b8b23009e07c4597815f0b8e1e4a05bc14d029e14b40838b2305da2d1c0f885c504f901662788b0480af053c0a88b0501b6015c05a8a9b0b1a054c2c381510ff6130202bc057162e02dc58280b51536021402a814f06d20dcc1b0804f0e022c7428e852d16362c8c110826103e208cc4274057816e2c140428055029a053c1b4837300ae01640718b17009e04245998625168e0d6428e852d166e08842f640e3962e16342c3804f09820de45a38359166d02de58288e3016a2a6c05b8085053e15fc1b7815306d216441b9836102a22cbc42687fb165611ec26c8455162e038c02b805907da1dcc8a2851d02be2c6a071cb2f150e15fc0a1814f0b0e054441e885f099e13a4071882b0e9a143428c8860909b2cbc25980550b22161c594844308220e1c3ab90fd0eee2c5c05a8a9b029a053c1f684550112022c595884d137a015c0268af316450fb61f683ef0a162c445914aed829a053c5764b3386d2161c34b4aed808e041a471c8e316090c4e1898aec9663082c0b44b2d8b7e))) (q (ReplayFast.packedGroup 6 0x1bd25ffc5c310f51c7e0ce871e97fb064c11991528bb312e42ec4bfb85ea012400dc01b00592fe62e285f28e6f037406c87370a7d2fde2dd887497eb0c043cc43a7874e1aec1d7499f88b6267c4dd4be78b8a2f9a5f9c4550f5517f60f985bb0bf91ad61dc87308d671acc35a8646945328a45974bf184522cba4bec7110e361742412c41112fa2092270c43110510d061a084e097df01dc90545558aaa04ba5f6ce2d217a11548674beb883a07ec0a887a6851f0d7c1474be98862038a1b0c05106d2038c238879904ae040c0f383610159281e50391e897cf45545b54a598082296259bc5d523890eb600783ab166e0eb25f2c2c5005921561a88107021e14e442a47e38fc6100c21680d097c710ac0714be188da0342205d14101210a3e14780aa8277102c09d8569075d06c62da81b097bf2a5c4a54bdd86ba07325edc5c50b8e426a5ecc7c70c052f1611e889894171c4c5054587849a00b2091c5870182048a039c28b00e649ea515c5b1145616aa517ca2f0b55297e52f8bc51bc9297e52f8233047640c2571c5ef07622b8a1ecc3bb032e1ecc1ec46f58a661cdc37a4bd7835621225adc00f0d7b1f6c1e48b5b0d7a0eaa5adc84122452d3e020811b15da04242bd8569067a0ea48bf9198969b06740ae4b3f86be2d6a1f4c4b907d1161e1218586922f055448b44f98a0613e2554c2db169d0d3e103834e940f010455440998b860262058c57b01610aee00682ba8937000424d44ef89de05b24c0c5bd140d25762dd898091c70d745a6482b8b762cfa1f5c5b907d51bd6007882a8297002c0a5459f8b8225721cbc3970de90b8617088e2892b167c24a49bb8b8226ea593c591144927961f28b2691eb09044f245d385ea174a296c2db0a5920be23a882e892b14d424a449d89fa127229bc53711e926762e0899c8b0f00142c3469d827a1a725eac36b087a08744368a870bd527e6120801a894b129401889f897a723f45e8c6c915e11c263848ba6979f479c0b9428583f6440a132c265050a0d8c1344bcd839a071c16d9276976f2edc0f881f319e52f2e2b085630c2503260f881fb1bdd00de0648036979315842b1860a978f07c41164bc59bfe08d46f347238b8e1c8a311cffb0f263f3a2c7d1850c45032606884fb01960324147858e8a9312e4565445d8a9211724b2c19103e22592426c84d03e207cc6854aad89ca2ab25afc2330f25117622e852316bd2f0e5c88f10978338f4443c8871c752e6e1a0801491c70a248dd44eb89d62e6c47144438b0216242214bbf851a18ea4cbcc6d1dde3d244cb8f24977b3ccc79f84551b952eee22d8af89233116c48c40d587ae44f491881bf01aa00f208ec11d05ee041a5dbcce703ee377a566c429159a2c3a595c42906f21f141b946fb8b6a16f475d46c7809600342fa464b8b6a1f3430b917c86e70e441c684970e1d08e63b7805106e60fc440387c506f20dbc59585330d8d01ae8868db904723bd45dd8ef70c963be45db800100863bcc37d83b1071a01ac1c746fb88aa171c37d4bb784723bd40018bb71dfa0dac015886c954300f41718aa0976f44346dc82391dea192c77c8bbb1dee16e45db840702912ede11c8ef517763bdc8868db90c963be422a838d07621bea325c23916e23bd211cc64f1de62edc77c80450992000c77e80091dee16ec0e28efb23ea48c40df81ed053e16ec0e28efb0b2a43e42f9872b054e1edc3d48239076216c42d7865f0c2a3c042ef837d0c9507161db81c49777449438283c90012000c035d22f00d605b43388aa1006d2ede5db8ef7177300248f48ec6976f44346dc85c708aa223c2ca8efd0e5608741cd91f5076e3bea264c04510da13243774bb59a32104423d4bb387761bea1bac43b01a20dd45d8c4ff14e91dfe2bd877e975f08cc88886b097570d842a084a507192ea617380ee974f003c0c24ba5837e0f5c18949f7823646ca4b2c7dd21de21da1c2c3c70b5613fc58040e192ca27da00fc6d5228a446c00f80e107092dfe23384610e1e2c4421383908db70f1c5bf427d88b62c3c21483b104fa1b6a5d1c67f0c091f668a1911b00ca0e1c08887d894f307ec53c4b9d83e62bca5cdc191033a3a0a5ccce4309a6393a5cbce4d172b12e4720459f8af216042cf48af87fa1004027851a8eff11b435244eb989622bc61f405d8a5213ac3d0877f00b92e4e0c8819319452e4611a823d1b75245e5c88917192d2e460c88193199d2e3e7f084b91fa92e2e6b38d8d03e635323e9c5810d2d15fe2bf85590fa5070e2d8829103852e1e25c922a93b327646524b85956a06243c68a3c953f046c06c4a31883a07ec5188386820b041454f4b83880e0cf25c0c8e708b6234a5bfc3ad0756204435e4ad5875a2b541d540a58ad202944744b7988421c3a5b9caa9080127862e189e096e30114274446588e611925b7c7cd03f626225b6c5c308aa278229fc53f09812d9663c840f18f927160c3816b030a27140b44b5d867e0d240834b5b947a0d3408342b9857200b2335ca8d0cd512861db9220824f020c2f691d5024d0f7e1ef80cd094217aa5acc03f23552d5e3f68431043a1bbc23883df0bd52d560dc8168969f0b240d2802c969b0d7c16381ca92cb25941cf4b4b855a005240bc589234d02560da80948b2716fc2c946cd80961b3236ec2af102d0c6618c86dc892b) (q (ReplayFast.packedGroup 6 0xa7c5554a3b801a28ea6b3c1ed05da139c14e4ce783e60d62652c5c30b8e3e3a1f3c8750f6212e426991010f16249425883e7073d2fee7ce8be19f422f3625c88b89387101c4e14a49831629225d8c19111b12b7e1288a4c958b09440078b5b074e2e9c47a8bcc949b214435d835494930ec44f549fd87761a12033c067071927ee0da83cf13d5270e0f68332926f2e9c4248229057a212c32e844d126d265e2ca872b1253134c47c492393d62b1443e46c183162e9c4248229057a1b02489c3590d12101c92d448f891e4882453c4d307762aec247c48f249d148629082fb17f51c2e38582848a93134c2a448a586ca4642447c3b90bb11e6e88090ed073a1e6c0ba47f1856e06ea3cfc9e9132a197c3f8479789a62822354c457111d181e11e879e8a8716e43d844e58b762c1a037c54300de04a20d7c02d035e0b2226ac4e509a9153630386a889ab15341ca845f0f2e135242ec5670d51090e24b824290a70e5402e84b0908b0eec8b281168e4f12e456f46fd843a0cca231c95d0e4e29c21fec3fd08c62f8236fc4a3161d1a8e8a888070d4617aa363c38d07221c7433c84fd07c11ade2f585e70d470ca44394637961e18da312c04512e9130e2bb8579098518760c5861c8c2f178c0ea88808beb3cfc79b86611e79161615e88ee87f3185c1fc45399d463aac3448ea68a0b0c84112446997620f4a213c28913f9108e0f68a7287ff2a7401643c38b0616241e143f9822e21746f343c389860f0c1c743d3878e28ba1e6c50b14910e861b7842907e21bf41fe83a1161d0e0621983d307190c5e203809884c7082c0b6411191ce116c42240db809e1454202406188d201844ac85e3080e044406d82630ab2145c1d48edb1da60ec4489838284c7036c234806112b201444fd811081b711a403089590bc614d4512800902220dec6c684231d66098c28d406180c211a40888381062e18940048e3f06f6229c06d811b1d910e061e6804f0bea0024088806107f231741de8f0d079a11a402784050a2a145c200811106f60e021fcc469079a013c2008407080a145428b85f500120fd4088837b00c20fe41c08f0c87f30e0c3aa90ed0f663bcc5198c5c879b0184764411188d204441e683f10a9e0fe41ff85590dfa146c1c785390792036c71c43cd80c20f340888f80879b04442348051144a16144ac8a91125200242ae83ff0c261fb42a782290c9e3e647bb8c751f263d942db8ac084c711a402784010fae17946b3411184c611a402784050a2a100428b8111080e17d400483f500c21b1c68e8dbd18be3bd478380b5079a112c6c685911e3a3b8450c86e100c607b43eb43cd88d2013c200849f1acd098e234804f080a145c20081110d4649cc28289311c810186131806108d21a8c93985051262011420285170a1610042a787ed1f0e0f341d484cb1c821004203880b1c99098e2348061008a1004203854f12520ea41d88ecb1db61714900406188d201841318405009e3b2c1fcc469080a000452683ab07fa10a4213426380c211a413183ff12520fe435b87051d951ade13183ff0ab2146c299853908d2036c35b43ff88d229341ff800119ce0de4200877f02211ade71c826388d2013c28b85150bea0fd4200811104c60e066c683cd08960ea42c484da84c70444363800900c236f477a82331e4e3bd413185c522a5098e77a8c5f032e3c72088cce708523e1a030c46906f60e0402785f507ea101420080090a16145c28a840710a6018445381111c9a30ec5cb880b070e132c3aa83a921da0f346528e4682231b1c23481cf0702013c1fa84010bea002420285170a2a0444203837b01ba098c2c4844b1b1a1adc1c384b918d6198c7a346b7853e0dec15382b5132e16542e28f5d18de270c13c8f4a84c711a413184db07510446282918b01a20d741b6849f0d6d036e06f88a501b50186203850b06f63c0491e8d1918b638f41c380b510161d5c26586df07520184131849d0222248a429c469009e10043638dcd0b8a3724203885287033b6c234837b07fe24a400083ab0762132c1c087331dad0e06234837b07fe24a400083ab0762142c1fe8407095a0e0488d8bf887ff11a452683a9000200241ff8405080214d428d844b1b1a3aca7cdc1690bf234024fdc469080214d41bd86c70a36273c47489fa8eff15743bf4f8788d2359c24f85629467045c5198de69d6715e42ac83e30751359e234860f1ace182a415c689105510b6216842301a1158e75986a4884f339c21385630efd3ace43286ad0c1e0d7c92349fb8a2e14d41fc84690fae273c1808865020e182c400811b093e112a446c7e50f6619844fd888c901712e440588189bcf065c2d248a585c622926f2cb550059377e5db8ce90192376a6c6c46906aa26543148d6790ca11a45e4855d149a00042024ce7878e339c1c74d65880e29ca6a5c8b1071934068e78225051a183a673c46907d93296119811684ff09fc2ef4ad9834a069c0164a2d83e21c4c5164a3d878e20ba4f2c04b08522b3440383912386130a49ac315126a28224e1c4b91eb9032e25c8f308077032c06780050075269e1c78ad907191f9e26987e684d716fc135425393ca270c2db89a6848722f427e80d0802b090c1298015147a1eb263cc19311b105660f9815898830904601c2f5005906c634d81b098030edc34246f5801e) (ReplayFast.packedGroup 6 0x21c7b98f6f0d0e3da44f088751ca6113457183ac86e3067418a41b58cc206742d340899db23b445048ed6810f021c76580591d9e022476c40178016093c02488970bb61cf400b40898112052e2e18eda8113165439592670fce24a404484a11da1022676a8db50ade315a043cec51d9a3b2c02c8ecf010e3e0400789b8810f021c02c8ecf0296264c0448fc31bae3efc2e1851112f611ec7dd841106e23502044c00f1d9e3b6c2e18089127a235c15e818b1dae24d47684089801e02220a5cedb194a003c2ca82a711820ec43988ed6819b115c4f04087810e033209dc1b50b360f3c3b384990b5d03367678edb0a22230c769408780b2003c043880d01133b3c4df8ed709721d241d888c11db5021e76c8ecf00b2147c007814b10b6291c09d8ed523ee45ec0668ca51b6a3b2476d8ed70a2212e423d840714fa0ccc43c883103da022404387228297052c32a485b994a21d43e38ca510b63b2232acca5010a003c76a8ec90caa28b447e49b98b2a25fc769497183da08a457949538b72474a490c5c310f61b2443a87c7047626ec4bd8457174523fe147894a8f3f11341d8879e919f23f487f8713118f0bb40ae88b9853e0a7242dcedb119e36d2429c18b1039203656f893c8feb0af432e472d92ce1cb448147af88a627823d2c85b07211e4636489668d7b003436d46559a2a44a46da43958a221654153915b0e6244bc1ca88188ca30a7c3c884e684bb1f1c12e40599d8e016476c40d390f61c4c43a90ed022e2d345d89103066a0a8c150826d01a62312308c3b1118101667628ecf0caa016476d86510b8621d43f285f30f46454c1148ed11dae3b3493686610f56134c34186150cae113476a86990c2119460c98ed0838f0bb414e40599d8a195476780590a3e19440e38e650cd630f20e3cedb17fe144438981c70cd70f2400488c0838f071c6408c7b0cc2064c0ae88c7053e19aa328cec50caa004c0e381910a3e3b3c76d85c317fe14445d88713057a19440ae46559d8a016476786bd0caa3b6c2e185110f621e2c18b879b18ed0c5e18b898e8f37134c5a08b0b096119560c88edb0b862ffc5d8871302ba0a7c15e85c30f621e2c288829d05da248432a84b10966026420383908def0e3c4f489eb097a473235ec4f518ae0f1c0c88edb0b862ffc8a9871322da2304000800d0ba236d41198ec88247170c2ca877b024626821c2c7af22ae0e148e646879672394a341c4530f5519a600486bc8c43134c3c9452193d647044f441fd83224a0202cc0591d95048e0f9897109bd016676780591f863dc42e181fd1f46048c7d68363904212ac45a41239f860ce40918fb48673144446141239efe3f0c2e185f322360ce464185110b2a1dec5378d410f621ffc3c5887521da398c2e4852112da2034108836305da08a434181730d0e062c2f4881d02463aca290cfc30b8614445378b6316c23e343ac89a11f7e114422788530e610ce61dc87311f7d07f67e185110b863dfc0fe8fad0be621d42ca914521da1dec5378d412252375c5fe8f8d0086254a0fecfc31efe14442e18b6316c217cc2ca91450ef63ecc5378c831a8206445d88b192206454c1658fbf054644a419a826d0972375c8df88b3046607f202ccec71d8a3b3c02c83390a420df476645219f5e3e941db85d91f810ce676783390a22170c1be85950ef629bc2908bfb1a6e010c72c85110b8608444b68fa111fe0bd423d8697140514861be852117f50df62e187b10f161444269868509620df404c45218b8616543bd87b10f1621d43f285f3223614442cb85210c421eac2698685089a114c40c83b10f3e3ee2310cb5316a23e0c7d089a10eb220643988409081a13442668621155914862e185950ef621d488085f3228a144449489b923b63e0a25ac36505910ce67678fa506723e0465289bf09a612d46428fc1170e0fa41d88dd913d61e640e08520896b223c7e0433989a62da45b3859710ea1a1488087e507620ed41d9839f21ce11342288fbd0f3e3edc45c84b9096a0ce43d2865f0fea1e6c15f866880b33b1428f8ecf00b23b6c2e185110b2a1dec53785f32236451437b8c57001223041d8873116ca0aac69f4b658b8617cc88d800911820ec439885110b2a1dec5378ed11f1634fc5fe91291ba923067d383aa8def004c0c88bb11632071c15e8651853e0a7417689210ca2195446386f71181210e2088a3880b33b3c76d80591d9e14447d98fcd17fe45b45b288429f9b230c63e4b658b8614442ca877b14de17cc8a285d11186010c69d48439d9e170c2ca877b0a22210c6398b651341210e3d8878b0be645145d88b1922060af414f8843053a2064176865512413ece3b38fa7889a278202cc5c30a2216543bd8a6f0be645147d389e10132016422684070ece0ccc4dc8211181501662e185110b2a1dec53785f3228a278404c844d080e1d9c4dc8c0b18fe01644b64fa797fe1b247d385c30be6451428889e101321134203876706aa0ccc4dc822903da211c6394fa78b8614442ca877b14de21d43e385f3228a278404c844d080e1d9c4dc8c0b18e631fc4679129184926e63d887ff17622c6488182bd053e07b414e82ed13721a0a135c2350b8643fc897867f04d528ee2268a3a903b27ac40e83329f0f103c9114f818b8616e47db4f47808626f2759c63304d1129e253803c9b1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454c0cb8c909913322486f8ff0a1d737741fc804f2216013c8758413032e3162875c1c51fa937761fc8ddd08b636da6eec6f91dc12f764228bdd1bba30046f04bdd88b61be47f98bbb1fe121167ea8ddb08b61be21fcc04f21d604541fc90ef0fae273c14082290c6e1a8c8a98197192632440d88c8c87f304541fc8c931922323c2698bdc87f308d402783bb07f2211422683791dd143be08a804f190e0eec0cb80ff1fba2cac73450eb809e1a1e4ba8db70d0e3ba2874c8830b29439e2168400a1cb00041bc8acd07462c3a86fc3d910e910ee22d823d10890486020843b02412fae096808e94af000436d474f816a1d3a4ddc59308ae08ec52b89ba85f30be40f1474f97d607ec0c585df0e9e18549354767802e01344de45618b8e209201bc3c900121f6c01b83aa898f184407f43cf8012131c1e78767006f158456a8589006d43562088098a1a707c45e950d183e207625f8c87b25021b240c58bf0806f13ec2c08036a19f058c0f24bf197e22e9a029c78102da082c02950c9998e16f466550bb9a46302468d8d1714e2349284bc6150c011976665865d198d41864f68f0aa08729ec1c8503186aa21944ca49f383ee08b242ec9f310ba0eba814c5c70b8a4352813cd3f1fb140467a08ef1165e34b27fac7f309ae17a2194c5eb0bce0ca41104fcd9e8216dc79c4fbf8b6e425a23ec00f08fa17ba5eec6610a55272e5ee89cb0b82434a230c05113790f2e23083cb0c693eb60308f0a9f4f13c42868229089a212a7c3cb490b5923ee11d88fa97bb17144e547f9956a21245ee927488fb1fe423e86d29eff254c6e2472f8e361cbc4ce4adb82d62b6c0b64eb38b72170c8514e5b8c520e1225bc16b096e05b24c3c457130d37562e385c320b135a60c98f0c9a7f171c2e18fe4994b170c8464c7b8b72170c80a421787ca31ea012c217004931ee2e18a20988316e42e18f5293ff197c4ff4bff9ea619747a64bfb90da1e045efc2b115b11dc6180804d0aa620542e98770978b0d9c5ef4ba38e8e0b2215cc2b902d92da6114884a9473104451c4b679dda3c4c5168d2896cb171c2e1902896c71fdc20b837f0116482246dc44d03b51b0687c89550cc21a6c29586c10996236c927447d8af211f25b0c5c71955120631483330bce086c34b445d89021172478cad711e106be16d81ae8c2f185c1c644698b1211a25abc42914f51a8e21486a294bb010452e4b3f86ba2cfa3e4c2e70f912d4e1268c408c6f186c31b44f98af213e2419c5591065271e21485ec8a9b159c2a642c389922d5a03ac075138d076e2e281da828f051c1614375886a0dd257ccdcd1b8e19746e543f384760fca514d1e91a55287e22b8af8904b104441291d1145127ee50f8b2e827727ec09d4b5191323ba25a6cd69221a328a59ed1e3002d2cb60c99280947328e42ca4abd88222af2579c5bf01552bbe2df8ae388a62b0256fc23508a61e4a562ca59012e27da412c5c71049253e023811b129d2b0643a912f220212bc1cf4aada1da45142e84aab853e2aac38d4a6189a63c924b8c35512e20cca504cc5d1407443468d49e5801a2ce24dfc36b087a26fa4e9c933250230124e1cc2109ea36924dfc3d1067926e66d289bd1841264e14f920e903f1dc4087477588aa18a411985c7103e1ca43ba81d713860fba3f3c5cb0fcd25ee435892292f32d244f5494b87620c5247fcdc31b9628246e44897847a2cb2448c81f10e912262dc8f8680bb122402e425d88b608f412e4879847a16fc560453f81b214fc06e485b89723aba0a8c1fb02a20a1241bc5bb10f520c62f5880d87624892279c1f1032213cc57447cf889a02423d2c0611dd51c8e1dc888287db07dc583426587da2c0203bc07704c918c6318847e8d0f116c5e244e583e61392132c26503cd0fb65bf83ec8aaf16d443d4449880e038a0eac42b0a9e21640ea838c882708d42e09152875b012c59589e4860b16d43e741178452045a147c5c1046a2b0211fc009134507260f88aee829708fc182413f8d3204fa0a1c3bb12f1031602187008177171c2ca872b0be61e8c8a286d5033a0eec538801d12f24a0459e80ba8157172c93340878c6a2b542b0858908f9005e1d684130286021c02c8ecf002e052c43a90f922021ddc6da89d31d99005e00581c9002e225c1278049058e0a3c055894b00620304062838d243e0e3a1d6c41300b2021c0a185570d720eb41e487db0c6a15842248704875b016404381430d72155c7678ec5075a1a1a35cc00f158a24f21d6cecf137e3b4471c83ad07623b5c18a819d18ad1a1e7e18fbb019a375a2abc00f0392093c024866911fd104e02c80870caa155c02c81431d9e3b3434384131f023b6443a91010fce36d2209c251149a0d5442886b908251a1e76c89bf10ea44049338ed48aaf01640a181c9112e06cc024824f058e155a32ac00f0db5169e1148a610d41166e229889086e3001c62b414386e23b647678ca500b23b147648ecd0b2a21ec39587130fce3b6c6da86830016442476a8d1502861c0a2b7c341093318a42f443719db2021c02c800f1d9e329433484990ade166c7308e6511820ec472d83711879166e04384991d9e19a402c8ca5075a0ec476b859b0a2216548ad89e10f4a113425988370bdd166e64283711f5d15be0078b39221e11344f08e64893301640078ecf194a) (ReplayFast.packedGroup 6 0x3c4c247f38c521fca49fc5b7077b06741de859510f617cc15387130f4624fa882c5bd0b7e332a87dc42914f60dba87bc5b70b6a33726a5c4071a95169e2d381d6a1eb47a400b50f3896612b48ed8390926b067449a49bf809e26f2167c04106d610f44df83d50722046c16750f1997a32ec0f98bd294d7003c59c913b221e0f0c53547f9801e1fe493b4985930a005a877c9c1002d22667908f1d11323c7a692c1f103e634925bdc3b71e951ed63da8b7a8cc747fc33149dd8b8e2772875c5bb21bd43a60f985e09b23032c78c4bbf83e23642182cf391a423cdc1828f3a938f271c5df9150a1bf43742e0907e8f2307cc3c88836a14b134c69547f58fea233a843c99b0a8e005a80dcf411e2e1584696501988f63bb280bcf1b1e421a0c792500f993e198c82e500da172198c660500b981234ac4478d289fbf223c7894fdb8b8a0b4a247c3bb033a123a7c3c00b23d13db60558ee2939727bc4e54f69826a1462744cf0b1e2a3c5c3418f10919f06240c382290316233a5eccbd910e939c65098e6b9e123cac68f8c611bc706749404b7b939a2dec83d4de19f0e16ba6eed0a50b8a41525f2c19d0bf92dee4e685b7210d2a466238ea11d1229c475148338b7a3c5a348c4d30d211c5e2de85c11f1d1c2600784f1153a1f5c286824100ae02948f986ff17c91b3600389a28523003c38482910e2d11ae006846b0d9a20cc54848419fb235340fb9002900f156c28c46f58a9e210423f43a18742201c37a836e924f16f44934b698772220c44240ab81563baa1fccb69139d02ae5bd80ab07f2116c7628eef1de2273c269822901c1376e2de8ef087f336dc05583f900a2376c2268ddd139e08a4777884b1de137767b8910b18e2223c7b74ddb8bc62564203850b1dde134c4058eec9b9f12e457d4c9189a62462644ca9112b10fe677583f91dc12f76096881487f30fe45bd467d809a005a1fcc0ab07f201445958e3a87f32f74777894907260fe4055805109a63bc47628e3b1dba273c3eb80030e4219f44168db7013e047261fc9cf105a1f5a5eec0ab00a23b1471d8a9d1777273c00186dd02fe47ca5bec4ff14552dee77887af1dc92d46028835b06ce09a42ed48dd8ffa23741ac4ac585da07b45628c70962b316432bc3b921d102ae77586571dbe170458a80ab1ddd2c5658a8ee51dba08d477881151b6e116c4258eee962b3b947628b09809e1c0232bceeb1dbe195c2e08ee118b2265c77746579dd6195c76f49bba1fa1ddc4dd49f383da322232bc6571dde1704055499b8016478a32bc6571dc9239e22d823b01c121165fc868913350dce23783728f8b0acc8c846579d8a38ec0278b2b0cae151c3e28eeb1dde134c6db8bbb170240523e2c7c51fbd195e71d86570e42013c5958eeb1dbe345c76e89f31dd11c860a2874a8caf0f941c980230a6e195a351c2fd053919f622d823d01c1195e33e87211ed21c842a3865708520e341d886a30d0a4062351cddd1ec5195e7b686570f8a211426986a2918b116c93448459bc2404c22d823b11311f167ee8fe31bb6134c5c046578cae3dc45dd8dce8caf195c7f147218a8e013c5958ee71dbe1c84775474b8856281c2a747219b6e116c11d8b508cfb19f472946a3a02a239c5c0872b1bc62aec08a8c928cfb39dc738804f0e0227f461f46579fbe134c44289190e56376c55d8115190d04461dd81108047008c7714197860225b2011c0231dc9023e0cb88a680473b74011808e8347068c4b6402380463bc22aac9cf0fae095441686dd06ca0b248f940238046155432b8ee70cfa3b841db86a3170e134c77746a3a03a3dbc26989cf0452095458a86dd0d330af48f9467d904e39ac33e8e768caf171476f45558b8a16dc011855500a2195c3518379087618244e746578b6e17142aa8e731ed60c044e787d70f32095430b86dd085647cc25a882c8aab3f747348a051655006e39f801a887710a440387c50a3622f41c840238aaa14dc4a4843b0046195c2de8ff30a92408232bcfed0a9240622aad00b0b7a403a29bc537203617047f245378b8a16f47ef402380a21a8c36f80228877405c2de901e811f3b8c21d8ee51dba023c7778ee70b2a1cac2508ee0834710c441f82110a6e17b2047c08f034636dc254c11506c1068e04785f3228a16543958edf1dde134c342839f07621134587854f1b6e038c08a840721763bc47768afd1dd1023e32b85950e56456c0478fdb0d324032047c87b22da43e487e85950dd21cac5bd8b7d04662c1c8bb8ae916d609d4183832d059a40343a588c50d0a49a439084a90346155400c808e8caf1654395915b0cae3bbc34cc05109a61a1493483b1089a1a1e202850b161212c232bc87b22da3b7c5838ae916d6195c02780451ee21a141d88b0f14a9195e3d887e90b2a1cac04289751dde134c342926922ea0ec42268657071a1a6421086a488773b941fcc3f91ed20fe47b683f91ece0fe476e843b039e2114343811517b91a1e08a86871922377613e8dce992301140e78a5504592116209819718e110ee76e83f9087621140258c90908b21140288c91838a3d9221dc43b022a3d8c0288686887710ec63883bb032e03fc648844d1765324602583791ed510ee638843b1b9d0fe676e83f91dcd3226203835887f33bac771804f07f2377487589cf0452442c64483b70d0a)) (q (ReplayFast.packedGroup 6 0x36f404383a114d5021e09d84c7010e1fe415e913b1b86372c61189351b91021e007803707921f6c4d18086898f0f2c26380571b69131e0078dc71b8a37346e18dcb18463e9c0ce84c71b810f2e7a380368363157c0a0419b95462974111831b06420a7209dc13b0362066c78c429b88521fca0cdc5cd012a0f2c000819b05363c2479a80171e52175433582cf1e5919ae794851103e6390c798872d05da201452c91c30abe14622eac09518c23cd468f85d51e5a17a4721832b044329fc11083650f8917563e18f308537094446f81eb05f60a6c55189088337000404a81d512ea17547848f3518c2347c798819b1e59175612888df0b42187c113829b15450f2e2e680950baa0f2c0e78f35002e47a46308d1f1e523cc43e1809911423cb21e5c3cb1e11175691f8ecc8b9b10ec2ea80070cd6285400b8f351e123cac7948c61033a17cc04c9281228a101c68f8a650b9a390a335d0e51e123cac6308be51e59175621d85d5142a005c8f48f091e52347c94090f9031643f44fd45d593463b34027870112ea3cd450e8e6a887709444e7866b0002005c12881eb05f6168446f89cf0dea10ec11385d511ea24443ce466b84a2273c29680168a1b25ec526413b8362143433586550d2a20ec7838061001e04ec62f801723d23c8c68e87c301323c7c450c4070fe520ee0308f1a8d2b1954793466b8a1a06c434a883b0cd6018445048c78be643fc8a288c69143170c0078f0717e243d468e466b8cd6018444685c3001e3d2400b91e91a5600dc6f18c6c911b14442e18061001e21d48978bf1002e11348f488c10bde348c1d884cb111a34a2335c00f00c2005c8f485c3001e02642f9866b11820ec47868d1b00b6317241dc6950a1a06c40308f1b1f5a0184007801723d2171403085f3228a3cdc690803703e2299463146958a1a06c434a8061001e3c5c4f68bf1002e47a4696469580c23d02286c1b100c243ba1e5c8a5002d06c645081b10d2a284c1e58f3510764244849904f10f608ec5e986c9109625740f8850c90773cbc7848bd303e23b3468f87211c851a561e581b11e6a1a5478c46ab8602201234ac051012a25d479780510d2a1bd454e86ab1e663cc468f8c611e5a1a6c05a81fb0d12243c563883a87970f2c450c1b10d833cd479780cd1e5118960668f2e879706c41e58f188a1b35c4450908e87970f2c2868007247e262431286c11a6e07c47c14989800e48fc36086cd14a11b065bf8f088a1b0f2c509850d0c4a39c2286c87b0e2643c42868a511d9a1d2c548450d8e26299485a86c90e262bc4532905c8797014438086f5222a0f2c4a1887b0e263b343eb8f2b18c207b453243cb9982362485c90bf16de42f20d8c1b1079629ac28643cb83620f2c3608f071e4e3c6c4908f208d8313c44e586c116b61fe415e8f4518d224d47aa46c19396003c2f9887521f21e8c3f290fd0d82115c4f080171e2e47a411d90108d833d0479b86c11e79226602b80168a1b3c8479380cd1e35015e0078301009a162c4e781e913f2093402b802d058a47ca278cf571e7e03347af43cba22206c60d883a1079613c47928f070a1a07c4790823b1e4e347427cc8a110950f2e1d084f1079613e4286cbd31e4113e60f98f1e87971ed4007905720a6416482a887b126e1c4c0c589a31ac50e861e5800f14ae443c1e383a115aa13e451741b1931206c42868f271e423c9411d884b21a611343f68d1c8a1b262478384f18e123e5c0078f271f4e3c820d8c98909e23c947938f211e3a3c7c11d81b089e33c1c00784f10a1a08a422688989313262400789a3052243ec4e680371a4a21ec5e9871318d229947a24b7f97a63b524c4c29121f6003c4d18b7f0f6a346c01b8f0d1e1e17cc0fd898918b92dfe007850d0e122dfc71c51418b6e16d47ac49bb808226ea4e3d1510dbe271a53cc407082220a468b47f38fe629e2836cee50fce3bba7eed1c50f3931ee63d90090b6e400a4b1c9631fca16dc7ee50279a7e409c2e29008944341b44629070842f085c51085bd1c2944ee89d8df10b8a38ca89dc5c10b7a37da253c5b10926129a4ddc6e713752f462698f3e85a716ec00382d28aaf2f442ab4d6382b61e9c0f98d628a5b014429651398ae2371a5c5c1f1171525864b085bb0b8a3eda870c5bb0b8a438289bc43d226b29f41c84b2fa5022cbc0c582291246060a899c2f1230d352e39587e90f3d2296026852c8bd309245268aa2865718a419985e909ce135c19588a494e716fc5604667809e25d220dc00303371a246a581f321d2199c539419983e61e442fe8359108a0bbc178819b0332106c8c34909921200b2896c3d51621007e1dc801ea1d316ec874512b8b8a3372892cf3b118a3cfa3cfc4d324d21e7c91051238aee0d0a890c0b313ed234e22d88d30fa92afe21888588c6317ac199863088c706745388463157e1c32205c45b0476102c57841b5877606d253cca4d03111f0e2e28a79082e1a2437087c321d10496092851a8e9f104453c86670e9d1fde3fb926314f1447e25281268a5b094446b893d0b4214b40f550f1a1e2327a5b9c22314b921660228b728e6b187c4028a590a2e23a237ac0450856153c38089a30e6a216424d855b02021bd4128861e8e6b0114215854f0e02268c42c849b0ab61cd288cc1fb083a018a88ac05112e9444e2da90bea223) (q (ReplayFast.packedGroup 6 0x14c41d8888d1e3d0f6e79385c518be27f478e40e184a2273c765408980ba021c0708089035a3c841ed8f2481132a7453080891f3224647ca40898dba0c043eb89cf23e61cd414082c50112162c01640e1810e017474b8e9d1d36116c26980e11cae239c1148e870602187a1edc5cb118906b66ee85c10b7a416206dc2ed0f2102561f086df14f5022602883010fae273c41689050dfe0c9c8f98a6715010176043805d000e025406d81ad01120f6c45d8dbb0ed20af421d43db800e118c00b91e907b6025426987e70d0a21ec2ca85f31e160ec4364915b0f520e3c25984b11a4217d479e8f4121a219ec32344638b9a4182169c5c71e810a6e814829a811302240d682d3161e0ec4003923f0d0a3b62169c007247e3b240f2c5c51db502260d6800701120b4c45d887b0e261b2400b91e91bbe056c0c586a10452079221dcdcb09a623fa169c1ad01121f0400b800723d20b4c1edc3931e7e2ef456042d38fce21ec38986c91e162e2c2d341e583ae36ea044c095000e48fc36680891f6a35041698f8c8113134c4b085f3228a20f40ad818b030e0af404441ad812a001c49e88d704a20b1c0d682f503ca083c1ed83a50d7615ec59b879c81b70174043843b08c6036c2ea8e371c621ebc70c45d588c6036c6e085579b8e1a0c6e6446381b6272c91a87c288a31a146eb40db800e036c91f8db481b7001c91f80db161e0ec408886851e2a09f47dd41118e2e3e242e28fbc81b7001c91f86cd107a3b4c76485571da90176043843b0222036c23188bb091e19ac2ea8dcb226e1fac26985c910f61654364915b165e33ec55c8ab70f56144404c84510962017434247eb8d0a369c1d886f68bab175470c8c370176388a3b4c1870312062c11488c68cd7372c45d848f0cd61da43cfc59522b6134c34283b1111a38b43bfc5110f351da62698e130d0a0ec4446466b91761752247cdeb1bea37dc288859522b61e6a231c0870876044406d848f0b9a118c3f985310cd51cb63b487eb0f3d19ae3f385f30f463cf479b81b50cd5118e24780db08c61dfc79f801708aa3d447af8c6d1eb607cc3fb85111a561cb472782ed03362964402855f15011dfe3f384d30d0a0ec4343c88d1e71118e34386951992431423190cc8d0f1f9c79c8c6308c63cda2e6c5c7136114c62ca8d4b0f61123e06d90611e2a1f9c785429b994a41c20ccd07120d2123c83740db8be2036c29881d50536377c2e688a90b2e33946118ae11b9a37240cc8dc48b9b22a46fa8df31bee37bc2698359135a2d02298c39308361a1c298887b0e26106c2e685d503e6388c5328c368d0f17147128e371872123c71a45cd9c3a30c4715848f1c51106e6138df51bda123c6f940db8ff217340ea829b0d0e036c7a88ed9009e31b47af8f5b083634aa06dc4d30d0a21ec2ca83b10dc61cac8ad9269089a22343bf804f01b61014200850b0a2e108425880d1096629d23bfcd3b107a1dfc63e488d90f61c4c0f987910bfa057c176818b053e0a742d882bd13fd1a1e78a84d30d0a21ec2ca83b10dc61cac8ad9269089a22340278686911b31cc699883d0eff35941c645cd8ff20e4c2e685310b2a1cac3bf804f0ac61134236839b24d20ec45888e4e8eff21ec364877f1f5231f44fe8fb48eff17f44ae818b0452060c15e8ed11dae1e5c76c45cd8ff2165439585cd009e199c2b1844d24d241dc5d98ca88ac71014200877f0842158a3fcc7f9053618ce319883b8b8a16ec7a9429b83aa25d4000829a8ff30e4c3fc883b0a6310a41c8838d159a14c45ab483b8b76171487190d921c2123c66c47f98c66199c2e646339e2e16dc78745cd9f1a3e147c5848f18e5044621d80870222173431988f31c622b8c70c46338c6627743f9cf3f0d2b11545604633a10a41c422d8a728b9b1734479883a8b9b18cc4e585cc8d1f41bc5f9908a8c67134c263c4c713de3c2a097c68f025d173626991a909db234c79d44c7a35216543958a20822310ec04384c71b96044431985cd1e2a3d5c3ea845b10f61cac1cd86c907622bc45318d24822313b42e6887b0b2a1b2439581110d2a336c86e846321b51a5611d845b12ba0e6c86b83bb19ad044683b8ca920fe044484245cda1d6437c2da9084898f10ec04384d3098e173489d869512ea199c0008dd91ba21fd46e94695a276134c34283b11b8e373429587f907191736043843b22761752263c43b010e17342638633885225d4000838d07222d5c5438633030e06141638266898f17343da84d30b2a1a1439583b1118a298c2cb87b51e9a131c7aa8f11167631a40cc8d268b9b1a5433385cc89db439421489c7178a13b22e6c4d30b9a234c764469589a617344698b811e1d10ee04383930876021c34a87f31b963cfc22a8a731ead1fce04386950fe6085c41dc5950ef61a141d8838d080e44e46e047f98cbe28aa3f9c0870d2a1f164d787e70f87165439591248deb134c37a845517e629cc66e46f5998e2464665469580a225d434a8a9d00a23b645dd8e4e8d2b2a7402886951b6a2eec6cf469589a62a7402884c71232392c5dd8ed48cd731bc5f98c628bab1a1461183bb1b8517367aa8c69091e3d12263cdcd1eb22e047a943a1985632f465b80cd198104ee09d85c316c104ee66585c51941021e09d8dbf0276021c6de86550d7201846dd8dcd1b9622346e040878276) (ReplayFast.packedGroup 6 0x15e0628057010e370400b89c1035d015e04380c5042e01740078dc1002e015c8f48abd19d1015e00780571efd031609880cb00ba04bc0628aef0b8e115437c8f571e923d7c28887590ee61de43be914522361efc3ff86c902f223bc7ad86b518d905e67af8f491686073c2868f5b04823d42097c13101962bbc0628087025e3d5a098c0c51e66017404380c5019604c400785611452005a098c0c5010e04c4097c1791e29032e06280871e7d031602e819b018a134c06583e90fce171c78940cb818a134c02e8087019604bc7a085c50d0a20841d88f370a621a1a065c0c509a6021c0cd84ed098d03160cd805d010e03140d98a151e52005c79a8511039a00040038c611e62032c23d8ac911661c7c2038d1f1e5a3cac1998629043e179c34b88730a8a448a0e6d0d523d2347a0d9c05d010e066c0d981cd002e078c25c85c7001e08343088748841b003c8f4901a83c7003c2b091e91a5107360d98087039a003c7a091e91fb634820e6c087002d06ce0cd8f09010e066c0978017035f003c043805d1e2612e48308f170a2247a45648d1a825f021c0cd8f0a818b021c06280170d82021c0cd805d025e272c0078825035e47a469341af801e287c80d89bb21f104be04389cb1e763d0411d812e8337021c0bc819b010e1f120cdc1cf010e04c40bcc43b002d04c6062808709e103160988087018a291c36040c582620314784800700ba021c7888f0b0b7e1654421801723d2346a062c131010e1b040438899018a0174003895303350316043889900ba031404383048263021c09881791e223c2c0668f1682f3021c360808711320174007808702f2094c0cd86a918d20aac3a78d2683373d340668f5282f3003c0bc927710922ad412681b3005a2d4c14e81190566013471c4179858e3d0479d8f39126e1f340c581af02f245143d3815b05ea34840f6804303c504c6043805d02623c447858f0d18ba115c4f7912f095a246a098c08702621b0404388988263021c02e81311e6a0e8431290ad127e42aa098c05d010e0dec007847d099604c44248ab5039a1e340bfd1f3002d04c6129800f057a2ffc2ca897f0cba0ef479b412f801e08343fa408780ba021c2f8812f026205fc6e584d31b9212e42ec83b51b9a17145fc8595124a1ea4395915b0d6620641cf8ae108b905fe6dd843b1b6904c6097808700ba05fc0cd8ed9009e3d6c7af8ed90e0231b41dc86b50eae1d7487e87b723021c4c09884af0972171445a81cf0be22d0c7a48e4f04823d44314850d0bd2194414e82ed03b243440f68a5d201509062e281f312062574344815b02be0bbc178822b0bba43a4168848b230d04c625c873302620e620cdc4d3033612e444782410b8a1654492872b22b6101c93483cd1031090676d8b0918dd066e7ae85c50d0a0ee476b804f0e0231aa0bfc12f010e01740bf819b1e2a10ec76c419b911e066c120804f1d9109063808c5c833714b421d837082ff3c4c21d8ed6825f021c0308dbf010e0174097817f00c23cca0bfc24109720f6c2e281cf00c23b347218b0918c21c7c79583f502fe2a8c1628d1f157e066a162c1cf03e202d41629131070d0b1602a8407083a3cb4314832882ff2c242e28061058a05fc5268f2d03e61a245188d1f023621648c8840713250fd60278061134645ec68f81f1145a28d43ae82c7058a0e1c0168407023a15cc20043db80c23cd2198c29f038d09060308f30825f021c0308f0900c210ec7664087810e0174120812f1b96073c89d88752202134c47c84a115f2308c2c28dc2825f04bc7ab84d31daa3d642e28b4107722c24634412f88b6170447d86f90476170422d87d511a621ec5ec86e9099e1b24048809312ba2724198812e8483021c02e824107ea0f6c6f843f587ea44ec6fa8dd10d0a013c38083b9184d0fd60288dcd16d21c046114241810e01741208f1107b701443808f5718d2223c7aa424180ba021c22d824107b6013c1fa84d30956275c38083b919510fd648c8f1687b73e346488f8e8483116c1ed8a9d139e022411482410a2e050437f802d058a47cc36e8e4f109639421edc05107b6134c7e1870116d2320a1edc9191db50a6e14f91f28113273c40a80a512b1021e0438dbf1b9602246e381cf2276003c47e8a2d13463392044cdc7001e37347d38dba810f021c799808701123cbc11d8bd303e207cc79a8d1f09f23cb2044c0871e5e01741bd8f351b223c242de8925080e178c766844d07f1021e0438f57011208ec0078ed9009e2c248f48c6d1a5607c405a8af10e521b943e783f481133b643848f14810f01740448086841b132c106884a811302247aa8f590b8a12e40078ed5009e47a46938a2d0f1e1d7439883870762101c45584cb12d62062044c1cf001e170411d88fd17a61f544678a2d03e60a9c8ad82bd01121cc41d888ab09961fd440c8bff144634b2044c00f16ce3d7427c8f4e810f017404384b905360224153915b0e620e1c1d884071156132c40c850b11022c5c764429b9daa1c247884089910a3b6c3848f16810f003c04480871f4e3c4a044d0830e123ee2043d08b0e123f0202ec05d1b7a021c044805d002e0f6c21d846321320a6c34a44639e4e2fcc78d443b84a2273a1edc08700ba0224070d0171e4d022602e8dbd00ba021c04480e11d963c9458484d31e0e0f6c79385c50d0a)))) (q (q (ReplayFast.packedGroup 6 0x101c1c8838d23b229ec1d8861518b2379c773405980b23b8a00cc217024a3b9477680590032068c71d8ee100c214dc25c8595054e0e1c11cc4071d8a3b7c0cac82903da2c1a00ccef100b2068c0308537032a08e400c804f1d89006625c8595054e21ec37589bd0e920e1c2038401089a1e9411e86070122006462c42398a6e21d43e3809d1fda3f5452f822d11f61a340f682ed057a0a747f884e70d36425a0cac06110f61b2416082bf137a3ba43d887b909721acc3448dcf047249346a38ac3181a104c47d868d032a0a92160c09d1a923fac7ea8a5f06fd068e7fd8fff1fae3f9c11985c5097221ec3d890ff22da1e2c3dc82ed1ffa2dac15e829d053e1c9c92686530cf612c2092cee5042e016416081a3060a3bb403089490b2a0a9c71d80511dc212e44de89a3070e101c2f1888110b2126c2338124860b3fec7ff8fe71fee1a242db887b0f6245b43dc924d1ece0a7c4e791f30452445a160c21700b23b8c1608ddb0f490b06160809d00c22d4477680610b2a0a9c43a87c71dc212e41c384070bc6220422688730bce1854775823d0c050b0603089490582407c7f990151b9e3552160cee900c2252443d86e300a20b046a88fef083a26f47b78c8f08461f5a160c06112921ec43dc809d16a21a2411c868d057a0b046e7924d053634ba160cc3f1ec908e66a78dcf1fd9085e772821704720b0402289bd1c761d2c76242c185e2018429b82c085e301841b7842916ae476431b89c706ce1232160c87b0d923ba43d28edf1a2e08f41bf4239842e027401181d500b208e47fc82c10cce3d9a160cfd714a208b211ccfff1fae17140e68a51160d085e772821700c208e44a480511c761e9413289bd047a3b9c5868c58842f014402c809d03aa3d9c73689cf0fae2cac416824116a106be0d981ae83df185c5bc838e822711548974059822601640f782171dde258c2ca915b054e1cac2699269089a3b84776821f9032142c52791b0842f07bc04e839300b20f9401180ab0226085c7e88ff120423f8c11985c5025e013c7b8421781561cb48b68531042e087c1608fc50b8a3f4a160c4d301562e1c1d889eb03162ba476f421f9fc2171480f42179fe617147ea41f5960e359c87f41ef813a0e4c02c83e50046044c0f78eef09a607d47768217089a25642f1850b080e202a10bc4b9073e1d7c3b2911b0f160e1c4c6881883eb3fbc7f98feb029e1cac7b2821724d107be02880ab02f208a40d7844d0366062c77780ab0726027426992690e5a1d94375916d0f1605cc3118fc71032024c7b081e38a162f720d9c46d0c5221f44f58503128a10b44e887e2835f2564818819b8aba2652097c59522a6292444140598226027402c9027043e078c097859510f61cac153915b0d92134c3f3868524d23f247f48b7716ea40247ec9003076a0ecc22c86b110322f9c0f781f52362148c160412fa04e04ba02cc113013a066c63d85950ef601647f890070912404a02ccc7b0b2a456c0f184d30fce3fa48018e6f0972206457d80590a161aac6a6419b843e044c04e80ab0726078c269819b1fd2008c5c3888f0762322c2908579102e40c20cdc4d317e60fa47f9412f815614c40cd4113813a02ac09781131f8a3f4c7e78fd10b8a2fcc0d78fc903aa07346a281b31f950b164d68684822704bc04e80ab0726044c1f2802303aa07344b182c520263f8c1f68d52858b02ac0e6896309a61654342872b22b60ec4934844d071e12cc258850b080a0afe0278a0514aa2c1a106c70f14ea0342089c12f041a087c81381e309a61f9c5bb90091fb2400c119868921fe2f9c3428b071cde0bb417782f1057a0afc1d8884103ee07bc00b829d02260e341c78805023615fc3928862841b083410fd00716da4082106c0ab025e409c04e81af0a1a18a439686c9041a40247ec8233108e359c8bb420d81561dd45f98fe483c7078c80241af87261f9c011412f815602741c9820d07ca008c0ea81cd025e39dc1208f70825f02ac04e8393041a0f9401181cd03aa087c30b8407048206bc7b785950e5649a47b58f73089a04ba120c09d0aa9087e05581cd1cea087c73985b71cf1087e2ca872b24d239e47398e53042f11343eb89f30bc5083677292350b863bc20f1cbf3203d07362149134835f24b47b5417986aa214423681318d861ab2097c9590a16237204ec09d00ae36dc02b8eef025e04c402b8179002e10ec7728edf0b8e41b20cdc7e70d0a3fa41db900082f304bc098805702f23b8421d90271dc63b94778800f0a2247a468b8411203105e600b812f813a04c402b817903362c24097419b833606bc0278edf1dc23bc42e28b14835f3d8c7b28f730b8a265c638419b88763b120bcc05702620184771409d82f2015c777809d00ae066c02b8131013a04bc21d804f12ea07540d789631de23b7c7768ee91a2e06ce34481f70d0a26b426f41af80ae3b8a0cdcee31de22fcc772409d80ae3bbc02b81310caa1ae47738061204e066c00788751de22784460844d076217bc265809d1dd9066e0308ee482f3015c6db413180ae36dc02b80ab1dc604c402b8eeb1dca03347784131801e48fc097c0571d8903166208fcc810f2b2c786405d8c56182438a405780ba031402b80870197372c1be8dcc810f03140438dc080af03146df800f00ba021c0628dc100ae158400b91e919c9) (q (ReplayFast.packedGroup 6 0x3e48eb84bd002202b40db8e8881db0ad40b6816b031607b42e683a081a31a2c28f8aa701da034409c84770d4e15b20dbc3a308ee2c42094c12908522c3c0e6839114f62a1c0574129836e418410b8ba524261f8415a80af02da46440c5821b043204a417e832b8b9e0a720dbc5cd036d0b4e39784530e561dec1f789ad073506de0db8ba524261f8410b82b5015e05b48c8818b0a8207b410d821902520bf414e82bd06920d1c526832d02ea1c6487e82d3065637041dac5571b950cae8f6880701590b4e43b8f2e836f10cc3fd402b82de06dc01583e924260b4c02583da85a705bc0db802b07d2484c15a81d5079906de07e82b502d605bc3e0832b07d206dc88683d51b8a0cb482f82d320d50cae9199213056a464425b811b1da50b4e5f9907e81fb05bc07e832b05e20fb207ec32b076a0b4c3f0816f056a05ac3348adb077a0b6c17380d9053a03f41fc912707e90fe62e2906087eb05bc33482b502d62b6c17383bd05b60a7406c810105d205b45d583f51e1a3c2c334851118ba346c6dd8f131e2a02d4330883487eb0ad40b681ed02d605bc56d82db053a0bb490a42d38fc205bc15a82d3001a478c33483bc85a70ad41ea82d31e2d0f566e6832d1e2d0ed619583f4872b14444d0432ba3b2279415a8395070a17940b6422180da006406a8221075a15ac25480ab1fed088606a822100323b8c05582578f320c0400b41df84ae077a110c019057603520efc21706aa214423b8811225a136206ac01902de03540ef83e50ad6008a0efcef101aa0ed48138edf02de077c288802283bf05bc211802281ab01b4774801913ca3db4039c217226e1bdc1e883d707aa0cac11080d1049611dc1aa406d83be0fe4039816f00da035421dc51d115a10ac2a982b5087228940b58027154d10e62a982b5077b0ef40b540d58b9205bc03680d500570ad4015816a81ab1724039816f07d101ce0b7806f00da03542e49213009601cc1edc2b5232213a425b40d581aa172490983db00d90ef63e48ada80e706fc1eb8005164501b603688ad0aa60ad40b6816b041208043e4802d05f60a741a381eb009236d2037c8ad056a05b4100855302d608243e4802d05f60a741a381eb0092000459c806e80db01b42e4816f056a0fa40b581b7221a36d48f48027153d01b621c92130b9205bc15a9233015e05b48c8818b03da01cc25b8079042601b41c6839100060ec41e880110e1e04e421d82b502da07b42e487c107420ef428883b31e2510ee2e487c110ea43e446c9153220243f415e8229053a02b4176844d03b20e6c8334305856a0bf418243a191b20e8490a44398b9205bc1f685c90d7a0e521fcc01908720fe421d84a91ed910ee00c8ef11dc602ac5f180e3080e3bb476f8afd1a2d10e6772801908723bc4288843b01561e6417687fd1dd910ee1fc8ee28873172463d83f91de23b942888edf08471ec43c590f90eee43cc53484b087f300642b583b580320e660068b3c83bf021400c83b5073222b42e4816f0aa60ad40b6816b04122a9c0c592490f922b6c594802705f62894001829d03be0af41a581750c1a43b4129887487330ed41fc8085003217240b782b507d205ac1cc802b836e298c01589a2836f06dc15a816d084e089414e835b17450e6615a816b03160dbc2e487c1077a48d41cc90630a220eca1fcc3b5010a00640b783f90aa60ad40b582090f9219a456d43f9810a00641da85c907eb05bc1f6c66907d30ad40b6816b15b60a2416d82e706ba0d94112829d153e0c0a1dac085003217240b7839500de0dbc2e48085072a0ed41de808501aa172490983db856a2dc41e6c4b723210ef62e487c120e241cc82d906f09a62d041d882b5071a27cc0b64395a4262c048ec8395097a1084030866f07a50ed62e4808502de0f941ca83b500df22b406a92130aa60ad4104801123222a9c001806f231a0e321dac36f0b9202141f2839507320ed4844868f20c50ed628885b9056a02bc0c583b391b21ff41d0c2bd038d0e662dc908d0fce419a1cac0d524262c048ec8385097e127c22382b502da01e48c8437f82d605a414f81ed12250dc610082ff005903564c791f517de03521b7c2330b7626cc583432d82da05ac0f6818b175d0ca62e183948243160c0904305a4261b3a179cbe303a90b7629e809c859b02ac7fc405782aa015a160d08701390afe3ed8b4e803300646db42a58a22171443d87b113c21b243ff88da84eb0d541ab8b4510e23fd2135c4b9132108e622b826a8033027400c8edc824b146457641178082046c54f89bd05ba4642012d1e906d610f408d804100fa0094414405996fa269a00cc01900b23bc42e18e3b022e3b8455e8d16822f045c00c80591de20264203851107ca005c4148ee10422230c774411780320f9402c8ef10b86144471d81170472005c092809884732e3c7ea8ac91a8d049658381ed14f23b8208bc5c30471016600c81171a7e01647f2823317122e3443d8b0721fe454c8b6830704ea2dac19682cd05e5016600c81171a7e01640928e3b047308e404c4217887212fc1c841258132101c69f887b0d9216543bd85f3228a450c09291d90e0a3b7c7748b632175045e08b8ef083474764580838501ca127c387411780b2006433485c307ca21ec04c916d080e476400b8ee718b2045c4e741258cd2170c43a80990f66) (ReplayFast.packedGroup 6 0x21d4880839b08a63c2a036c02b01aa01b42e289cb0b8e44dc03986f71b1e22ec1eb84f3027501b6090802b01aa01b407f813f131e101c1ed90f90eee05145e385711a41051679d92351b8d04fe09f8c69178e304c3d78c1e827f064420992811a4d048e43d916d08264a045748cf4824300ac036836b07622d1c43d887521f21b248808777073a005c167812117a103fe0b7913700e61bdc1d8885f017718a413a406d805601b450a8e5b139501b601580d500da02ec1eb86f707b613d407f8bc71e5d03fe6c48d7d19da08e46c140bb8056035403680bb024603fc0c884131e5d048e03980c918c103fe6088bc7197903260c8928122a608cc67640bb9cb6476420385f310f645148b680bb0132318c5898d20817702ec66e8bc7183d02ee0c887dd1eb101b61b58b47226e0f1c01b81b7196e0a3c8574037804a005a015c03702aa01b4015403781923c3c01b80d50192048c05d90791ade064c3d391450c6617ca05dc5b70be6451468d8d690f4d00de05d80450006035401b80c9024603fc08a842b1162298a07fc16f1726298c00883b117c63c4407f8f0c8247032406a80bb024604fc4c784071e2e3c4c05b8d1a827f3c5c2db85f3228a31741428d1a82470114215800322ba298c1e8870f1536156c20040db9c0a2cb467640c9819202ec06a80db0246045431981c2824718cc06a80bb0192036c0918273199a2cb460b4123808a000c21580db10b23b4a06dc123022a16ec27280db0326370a091c5bb03e620dc389910301b6064c63240c9817603540648123022a05143198dc51a4a2c1a091c0c90c66319c0c884131e9a0bcc13940c981920f5c4c784070b7607cc2f987bf0bbe036c30a818b0b5d03262dd81f30be6451488180db031a063c63780c918d6315c1ac8721080e302407180d3978e31a2064c5bb10f61b240f985f3228a440c3d484e50b2e2a5461a8c25108a0d64489872109160a8c6028bc72266434205dc0bb1e1e02ec78580d5019202ec3e085f3228a00dc06980130246064c3d387a91e2e144409f9163140636ea09fc19320c61a241d9829f24964192091d05d20d241e4288914722c62d346f640d38f82048c069905b03323282069c13f0be645145c987a7164214441499163083628247898b2513fa034a09fd067211632ac047908c82472e4c2f9914520d241e4091907481771f0406a8037019202ec09f8f43165a2ff46e2910d0d1634ea09fc1f310f6139436480db032606340c7813f036a2e743c8822d046205620dace1102c31a2c767415983e605644f082ef0132113c20b8161221a1a2c69c41619c422bdc8c3884482b338943458fae827f42dc85590b91c0a120c8868d7e8177032401b80bb01a9036e2f988d9228a1e4415e833102b102ee3e080db0be61e8c79680bb2186331486581b5219902ee63380bb1e85036e0f985f310f645148b69103027e330c06d8160827f07cc2f9914522061ec43ff887b0d9245b45ce879110ee08a4176816119a2334c66788450d12278430a813f0d0105864048161041b0af445c40c9806e0354064820d0f820f6c2ca877b05423c2c4c78407062e488c6fb42a1a0ce0c5c82d420d8f823c3c78585f3228a3174789820d1e2d048e2888122852717cc8a2906720c6327c106c5110322048e4a683b28193032409183d7131e44f407284bd097e083424f85af238216aa091c0c901aa1f040918c6704e717cc8a28d252205048e0f988370e26440c63188370d9231bc0918417181104e66088cbf09063302064c7c1006e0354064910d131e101c09c8f390b2a1dec1ca8bed131504e62f987bf09ca43a409c8e170d12386a09cc5950ef60e5489f879122de3762064c0c902723ce40dbc5950ef621ec36480170243442401f811b02420bb40ec81ed105227dc20380971606268209cc1f310f61b244b382ed002e04864028a5923863da2064c121019204e47038e131c4e1ebc71641398466454c0c88cbb0dea335a064c5f3228a07cc27280c9220608d4615859b185904862f880c9002e04847038e130f3e38aa090c04110f61b241198b0722ee454c0f682ed031620a452e89f7100a21541ba855b0525032643d86c90be61ea48a2859703e613948818c3518722a54616884506b2244c5ce848b04e60a8c15082d4806f00dc030856b027203540908381036e2e4c3da85f322a645141d587a702b60324840860720f50eae6b5823d19d10e0601b8121047e1d2c7644121806e15ac03087b5027203540908381036f00241e48705137a0fdc1d541218ad608fc3a58ed309ca36d201bc13901aa048401b87c10be6451478681931a361e9c7874037824206dc01b83db8d16005a0dbc399036d0e061c083db12664a0467943db960e2ff45df43818be645140f984e52206274a090c38107aa005c894811b0242010478b81251e1602642bd8b8287030e041eac00921e90e0689481b781aa04e43e081b7038737145fe8f42836f03540f9883709ca1c4c8818c22827305bc58084bf097a47644f280f906ba0db41308385093e46841068465179645fa07cc4f5078e0e1433781c281db11948bf40d181da418409482b502d6062c0768f0902da086c26e87e1042e05bc8a9822901f20e043f882190272034474441399e160f546dd8bf31e2903e615a816b02da0ef456d8bab05b60b9c14e80d901ba))) (q (ReplayFast.packedGroup 6 0x2dc0158033115a05bc07e82530aa60ad40b58209154e062c21c802703c20caa07ec16f006601bc015864f087200ac0378033115a175c3f8802d0e7e0ad417d816b053a49241a5860c816f05bc019806f087600aa037c02b006605bc037403780222892019c03300560144595816f006e02dc08a89bd16a2035461f8edb1d9a03f407ac5950e563b646da88c51da903562158616816f00dc0158033144a0144595822101aa03d407f8edb0232101c05b41199102178c2378a9281ff273c61f809f0dfd03d621583730a9d0356028816f16a2075430b8407187e035405bc0b701ea03f62de85b71f6102de6408c7d016e302a06acc851bb23edc0a88d42806f00ac01980511656088401b811501fa0144595816f01aa3b6c07f85b71da503fe028887b14163b4207ec3010e6a090206ac051022a0f5c4c782f303de1084236815312b21574309825500e60704164873f05ea0462039c5b1092600f201bc03300c200ac512816f06c20042019c0730066088401580370e763cec4d78f411b82181c43a81931e6e13d412e8f28806f26bc01b8c6280e700ac06a873b006601cc2e180fd21f21d9c3bb85110b260ed46df40fd81fa1cec6e38b6d1e5d03f64de804d1da901ce01580d50e7600cc7ac85bf21f21b9c3bb876700e6383c2c989870a162f7455740738b7e01ca06ac0d500560124019822101fa170c07f80f50092449c3d78c6081ff00ac1108033009203f463485c30056012407a822081fb3d642df8c6f01eb03f443d40d58066088401580f501aa03fc61140d58056088401980f501aa033463440f59b9a03d466e85bf047a43e422b86e7225e024c0f1801681eb064444b8f58806700cc11080f5005603e47674117809a3b3a019c0331e6e03d607a80330056088408b81230e76170c43d916d025204844f084551b6904a62e192351b85048e2e1887b22da0354632812118ad045e019822100563d2c76d80f9809a273c1808229148607a207ac0f9006600ac11081171e6a170c43d916d1e56064c0908fa301ea3e82090c8b7139d045e39d83ca81ff170c01b40fd8e2645b42e840f9805603e407e8c6f0b8621ec8b68017009a273c2c5822904aa006c0bb82af0d3103f6019802b01f231bc04c89e1080e113400b838d009a273c180824510aa18f430540f9844200ac06ac0c9002d03461aa856710a102ee02185d0806700ac019822080e748d46e6403380660344039803301aa0e4c05d40dba15a16dc85940d5818a396c7944073806601cc068c3d70dee0312039c073072600cc05dc16f018a077c008898480e700cc2e1807301763cd2039c0330b8616e40b7913700e642f2064c04d139e0c0411481e903da1e52019c033006e3cf47a08c6307ae263c00b86f7080e01341808f390eb60d62019c0330f6200dc91a878b01921cec18b8dcc819331b43bf8c6e8177396c0d14033806e034401984f5017500ce0b7803701a203240198e5b18c100ce01b81a300663302068cc6309ea3ca2064c07318c202ee18b8f3480e72c0425e80f9002e0abc08b91f280db26b41ac403790f645b42f991450cfa1742019c87b22da17cc8a28317002e013418085d103d232ec0f68138805700dc01580fd02521f840b782b501a205b40b583ad0cce2c3c10d83bd00662a9a01bc0d5005601b401b807308520eb43338b0f05e20e4453d83b10c2a3e140c98f090b4a1eec78a872b244101ce01b90610056035403680371e1a064c2f991450f463c5c0ad81ed00e6101c04c8f0a80e720c41c6403780da00ac06a8217006e10a4587839114f601cc4e3861b06ce1a5a039c429072229ec178861516660eb403985c5159a10a410b83fd0a160f941c884b3161e0ec433389751e96064c2d287bb0f7a456c38984b112e642945824073875a199c6da8bfd1da100de03680d5006e02ec4e580730192064c596887b21f245b43bb88cd01fe36644a58d9a819305bc0648bc72502245c3458faa8193362c6cb8d93051e1ebc04c8c15248a35fa039c87b22da01cc5968bfd119a33d2039c0731c3e2f1c67840bb806e01b406a80bb0b9a21d487c91010eee032406d8b2d01fe0ec4088d2211a5503fe1c684071a5a0e5469040db81b60ec49108f4881b70e342038f4b072a3cda064c5f30f4603240c98b2d01b635f46c48d871b0a03d604c89ad0629036e44a882f09ee136c4068bc881930e6479540bb817617142e388bb218e07246c740bb80e621d488080bb01b60324203838d0762488467c8b2d1c4503260648b2d19de026467d40c99c22026471240bb8cd224cc9408ce480e72ff458381f11a4500de036802b006e213c25e843d06d601cc2518a7a806f00dc0154073a25244341f0406d805601b41d68667161e0bc40e683b100e63e0c0888f8910ea09742284073805601b4214898f039a2ccc1d680d500e6171489d85c119ba13cc6ce4073805601b42148b0f0762263c0e682f1075a199c59980d500e602ec13e84508177048c342819119b501ce4c780c918ed01b60369061005601b405d80731e162b8c788407380e6123c298923520e102ee03680bb1e223c2c07a84f5054103d687c877701aa03d435e8f0881eb03d428880990b26101c8ec8de881eb32ac43c8df6817700ac03680ff02de396c039906720b602ec28880f481ff00ac1b583c71e120dac1d891371e22) (q (ReplayFast.packedGroup 6 0x16548ad84b90a22278440c844d09961d241d883a8811f029c01f808f0b8e01e492f91291b45029e03c8e4500f2171c05380c1957a33f2053c08f037900fe047807904e200fc053885b1d3e3abc1b38595054e1d243b083b107723ab462481bf24be296c6d340a7811e09c4162803f80f206f401f8ea71d56144413581e11d4500fe03c816f014e3b0428888c31d7221b43c0821d01fa0ac41568ebd031e0e540e5802d16da00fc6d740a780f20ca4728403f807e0304002825f014d09c6047807904e23912162c0791d2509c603c85c7037a09c455e8d0e84e309c455e8d1284e312e42888ac90652341a0dec0791c81058615681ba814f029c0998938829f0ab40de816a811f04d403c808f1ca2171403c8e390922497c6cf408f811e01e4721408f826a023c09080791ca21f8403c8511072639242a1814f0f161dec8798b990961023e047813580f238fa047c08f026a058409a807906ce0ed209ac08f00f204d42e38e631cca134c28890f90b2a1ddc8ad90f3096104d644e85c700f21a2c6d98511227e0b146d8408f811e048603c8e44811f01e471c80791c9a0eac169889d00f205bc1388135184236cc6d8808f0f5604846d4413580f2394461d8e4f011e1eac723844d008e40c44ca8577026a157418e8480807300e40028372876b01e492f8da6875701e41d58e38876705b4213816a875701e4191839d07420eac08680471c8a01e444e8d9e864712dc191839887570a6417b816d24ae05aa1d0d1c30a310e7626180e507210e6633986750721092e88e8ac904950e5610a862c819f00b4067825f01590c0e01682190a5d0596181836506060ac40b243819bf2381448d8c2a86eb3aac753853910ce2fe201ccba500710dce0df91f524620f5c4c7913d17de2a82138c0791c9500e60df91f507ae17e4138803884c3497c03c8d9e824311341aa835702420db4130409588522b340e68b0f012a0e421b8c47106d2289c4ca855d10c90d9e2e285c71d610cc62e285c11d7d0c6e74785c31d1502c6058903085df013c1778404860b11c481842ef8a2e40c20b2c3670636059216ad19d2342178a167cedb0b863b3a01ac1690bf209c401a402b80560d844a1911321790b0e87b8cd90b7a335215cd1411e9a16f47a942b79baa2f6c82842a39e4e171478342a19e1a17147a5429393e220cc788428593623c2a13ecf990b6e3e4a13acfa50b6e3e72139cecf0b863212125c40f1b0108f65b68f2684433acc110422d92ae42842de90a284433efc84d420985f6300a0f2c2b50412154c45681b702b101e603c82b504120ad403c8553115a05b40b581b70402082c0c5802d05f60a7415e86bf018a23620acc159154d06de15b87c902d5054e2c484fd02a600f20dac4e7035b18ec2208583064a19da06cc58d0092021e0f5837103cd01e60db808700f215ac0138061056a06b406c8f0680f3021c15a81b7004e01e408a8f0701b217147934079810e009c78c81b7010e009c0da81a300f207942e290a7196a427c04790a883cb009c53081e510ea317c1ec8f1c83cb32cc569909c80f306dc043802703460ad405780790316104c79041b5804e05bc008923f1d9503661968dbc810f06dc043839300c203644f88f170b7a072207fc7171f1103660db8087036a03644df8ec881b315ac03080d91e2231747868b911619036615a80af0316454c46c82bd053a0c1476a823d1ba1021e0db80ff022a021c15a816f03ca0884319812902d62b6c3e482e705b6036414e810106d227c2110c2b500f227c20f2c1b5010d03fe04380ff2466079450682b5065a36fa0f2c2b503ca17140b5818b04421c6c5748dcc84431cac0f792211ebd07961968595054e37243b08dc281ff021c0db816f002248fc15a81e5065a36d2043c1b7010e3c2408a81e280f30454909816d23220c9c071847101fe01e468041e39e2631744478f14810f06dc0f192331e123c4c25c8f1509a6021a0f1c24b02de004491f8f8302de004491f82b5045a329c6f9822103c60ee43af812902d61b5430e8d6c8497092c9198f0910ea440478a84a11e19092e78485f310ea165488d910122b60884116804f0e4604fc6544239a4d208c6226821e845b3e344478c728443329c49490888393072478441ef96f63cd20f1d08b0b6e41f20e4c0611e2103fe07f8a26836f07240db82b50f021f040da41e18f0221b414f818b0a2217142f989e1113a1654393911b22b61cc440c841311b2194c26a41b7836e07840e482b50f023c2c2888f1304d63c3a0f0c1c9056a1e040db907321162f3484041df804e3c9a0c7c21d031e1e020e4c1c9056a05b40f6816b0316077c2e382b50741077e0e482b502d605b47a081ed03160ad42e283a0839306dc78581c39a36104478b85c30a2211ec78941b78346009c5ed81b5856a05b40f6816b03160e820d1c0271e0d06662888ac8831f18a42734159948a4642094c12913461fb404d86ee82a318a40df89790b5905164f58b4910f904fe2699259043d04e6109816882530b0c3f686ef0de220fa091d0b1215a373c6be412184322d54130411990a203fe909825f0496086415c40fd8b82035a06dc4bd078901be0378bd481af21ec05bc6c922da2672041c0d7094a020a037c43d0df900ce10c8de48057036c2dc85c32179009e019802b004e0ad4131402780de) (ReplayFast.packedGroup 6 0x341c4b28c4682a3009c2728ea2829b00bc00c814d03722ccc2148151131e06ee1198b0710ea454c0f8819104ba30620a8c1b9166600bc0a880188373009c0178b0703aa21320a6c14d039a05345998151804e2ff458381f11a110536013802f05e62134583405982a205340ea8027005e00642f9914500b210a44c781b903e2440c6104059804e00bc00c8bb7220630844c783d700b244f20dccb33004e338a0a8c027005e00640a682f3039a2edc2f9914502b6440c0c58c2107ae44f44d384ff0b6105366e18027005e00640c98b2d0bfa338c5998daa826703840998f1b1b7a1a5478c413382a203840138e510266009c5b68e448267009c6cf40e18266053478c80e1037206ec8868f210256104a0ddc04b10f61c4c0dd81f1178e440c8858cb0837721ec8b690f912aa35e46bd8d7709a61a1411a869b0a56104c46683b10c02197c0c5890d1ae506e60dc8be901c6101c7938f1f19ce3c8a0dcc0e3080e11c47938d1d1e4607c45968ecb06b23c741778f1e81c3038478d40b19a6a35d40588d7281c303840dc868b1d9506e67928f2718be1eac0c8844d13fa17f478e8f1f134a0d520a6c133005e3b82099c133029a06ec5998be3037206442fe92611e9906e688681b8837744340138e43004e06e40c885fd1c9e134c4fe8e451c92391c56f91371c9506e60138c3a829b009c0dc8e43022a06ec0a68bc7004e07f4627414d804e012c2388379029906ee01381150096301c688819109a617f4685842906f2038c2268d0d046a1e4a0dcc1b90d1606b20dcc02719fa009c017816f17824a020d6c02f002d05460138e42829b33f4724870b187504d60178e3a826700bc0138e3a8257064462f407f808a10ac53184a500fd04a6122856e81b31bec2db8ebe81af16dc7de40cf8b860532060c86d043a10f488f836a806b132401a40b7837205a41468de0815302a447489ce815315dc2af812b011d01e610585d702c247d40b682b109ce0c0c0d682fb04aa21a2017c079005e082c06780a586021a4a03cc02f00f2029471c864f01ad0296054802f00f2193c06080a5016e0364090ce650b6e397206cce611cba373c67f40b78ee21f5c4e7834d169647cc54085170111029601780c100f202a4052846b06c201447328c3d1cbe2da472c40a5805e03041b080510ba602a403c864f0ee21f5c05b89cf0ede036409982011696029438d90ed05aa47cc2f182a715520b7c20385ad10ea0e1c1c1802b076e25ba060c079005e193c054812101823e047674121805e193c0628121005d03060608ece8243455405b40f18b1203c206bc5d7060201343b885d3139e07a41a68b4b037600b2054c0a9019f01e471c40a9805e193c05480510ba61dc43eb89cf04020d340168b4b23e60b6c0b540a98152088443d916d00f200bc72b80b7860201343b881eb03d208a41a6817716961a62054c02f0c9e01e41ce80a902da00bc1d082b10732023c71c40a980f200bc103839d07420e6404781ed1cca33fc7308ecf09063972047c301009a043201fce8f0b6e3a3201ac1290dde21b43f69129140100be09a8079007e00d40308331005e44a41304035807e01e40178129011e00d48868260811f17142dd8eba806b00fc01780350252023c03c89cd01523a944a083750a26104a054c5f3223630ec1dc87311c99023e017803f00f22dc47204035807e00bc0948b71008a01e401a8eab1d3a315475d85bb0cad00d65b885c5037a01e492f8035128236942248924806b16540228723187500be01f8079011e00bc0308009247e0cc408a8079019d00be047803f00f200bc1988115016d00be017808f007e01e408a8e51039648c48fa814f02a20484282402f80f200d4017833101ae3afa017c079011e00fc0178db306de3aec3338e64806b01e4047803f0b8a00d443a90f924be43b487e8115133a36b201ac079011e00fc01785c504c100c621489c7072229dc277402f875a012c002836908e2478c44f8a93071e157c0548031005e00d2047c03f00f2023c03083310ad609820c7c0611c95059692b8427037d029e164829c811f023c03c8e50811f063c0538079011e131401f85c502de0cb40f081651b4a36bc6108db1111e368a0b2c16d043605ac1b480e308e22ea426e825f15b60f741ae874705d2142414e842d0a2e059212fc14f06ae00ca047c0a7007e01e40b5825f161e10a404785a92085097e2e281e182d6062c1d9832a837f0a741ad84b4816f01e443d925f016e36b2053c0a7031f171403c887510f643b4364899d1c95029e01f82ad0562171403c816f0532029c1ca802d031e06fc067d25f1b41029e0538079007e0a6415682b102de033c0f081ca819f0da407184710eda14d4225857b093e146c28383510c15029e03c803f05320ab4158816f012a029c06781e1824214140168169031e062c6d0823302e643b45fb8e5c819f025403c83991c72013c08683fb0ac5029e1588399055a012c2388563019e029a0e5c5c500f2497c6d28db11b5230046d141bf86d2038c238825f0a6a184c353851a831f013c91f881f02660042090c62f03721d4a067c003103e04341a883fb0022027c30940a786d2038c2388a9308423e6c2af81b9019d023e5878429159a0f841c88583239100fe09a8121014e00fc03c808f1c9a44a42e3807901fa497c6d940fd8b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1c5b59177154a07b40f882bd05da0a7405e823f18ce10c441f89e70f0a21ca05ecc09137e3452059c0b100c221ec38980b3017a064414791030bfa389c0f684311ba620a46d640bd847e308a059c0b100c202f40598ce5178e26fc6e940bd83220a3c9408cf4816730145e38c32816300bc058823301c22ff45838aa503da07c400b80b3008226f46318041137a31bc02089bd01fa026456e8c50816702cc05f80bd1a4102fe1e78d96817b3ecc07e8d948167307c60980fd183502c601780b107aa02cc611828f1c66385407e8e2e816721ec3898c230322440c8a981d11b9a0a946e040b181622af46e040b199f633bc07e8cf6811b007c03dc56b00f5011602c801f008a023400491e9134606b2046c08d22523c9c095887b0e26073c0b7915302b6297c11981d100c20a946fd408d8cd244a4013808d004e00bc443408d90f61c4c8a9841302b608cc0e8818f1b66369c1528dac808b016400f808d008a02c405981f1178e2cb45838dff1bfa38040308fb31bf502ce02280b119d62ff41e78d72811b007c02c808d008902c604684f5004e02c40f88b2d160e36a2058c08d09ea009c6848bfd19c5023608a807b892206b2022c04500f602340f881fd160e30a2046cc0f15ce33aa03dc04518be064403d9281051e35da03dc04518be0644940882f076211d40228c5f032200342f9887b0bfa1e8c8b68a3301610116013804500f6064414792811a1901ee0138c07178e313a022c07b011a009c02281912502454c1198ce2808b009c43d86c918420114603408d804e28f46258a3d004e06449408d0880f7009c5968cfc80cb10ac8ec4059803e0164017856b003101660178019003e44a402c802f1dc9016602c802f0032003451c8d1680b304d401780271dc1007e032801f00b201ec0468e4301662c1c27281ed1d9a138479640b382de02cc63081910bfa104c79780e917d23cb2059d10d1b7d023605980bd0322023458381f11a3d02f694084131b0502360468bc71f3e382465e804f221502ce2ca82a7039e00bc0598233160e2ff48a981ed03e229444298d7e816702cc0c892811a3d02ce2f890f90f6e21ec36487130b2a1b8404681f1165a4a04868815f03160bb414f829d016602f44918e07022a32ea05ece05022a32e2059c41d04fe4462046cced022a304203dc059003e019403d887b0e26023485884b91d9e3a7c49280410236101c04081ed160e440c701894f196d023603d887b0e26023486080991d4e3e84203882903da2c1c8818e0b129e32fa046c07b005e12e45e68925080e005c796808d18c2443472181951b7d0236492840710f61c4c5d8828f12362c6488182bd053e07b414e85ed10520bdc34b8ea1066e3a9203dc59510f60a9c3bd87130d9202340f88b2d25022f1c03d90d102be062c09190ab215e0bb414f89230539023643d86c922da16548ad82a71b0a36245678ad11afa361c25c809913c21cc4288840708121034125881909a2133439c87a10ed61e0c0468d83051e23341df408d889a17c44b8845f17fa35fa03dc08d082246c2032c01f00c700bc771404583e21ac200fc05900c6019405f887521da1654153807b003e02cc02281c51b6a2c1c2728ae903da062c7698ed1103a03d2059c87521da165415381cf06c636d45838ae903da07c441e818b1a72207412e8d3c803f01ec2f9804b2216007c62b407b8b2a456c153872b009e034c05e807b1b9604fc6e4407b823643e487e85950dd208cc583917703da0bb403d8a5901662faa074c011134502f60698595009e456c153872b038a195c44183b101d204440f89281160e062c05e8dc2822334ac69490a5047103a607481f125022f1c583818b186630bc61a89eb1b9e30c2074cc05182a08cc27281bb025e305a069c04f0be6442c06989a3003e21642038925097231aa069c04f221616548ad82a70cae03a40698c1f183631a460e823509a608c442540e986d2142c6368c6b0197134c40c40bf80b2018c71c804f0b2a1cac1bd8b97124a101c2008b9924b102f625385ae80cb00bc03183e500b205bc00c80ab0046012c1b4847101c6142c20380652216165405e87230fda268c6478c93191a0d6456287fc817b00bc0558019009643e432b87b7191e324c606837110563232032c0ab0032038c203837b104e2492031c0590266018c05e80bf0be645142ca80650f5243e487e915b18c644347a08bd11e7a370440c80e1136e45da05fcecf0be6451469081f1160e440c631868b1b8102f6722806380b204cc0a680630d2a032a032c1910772363458c40638be6018c886801f18d60f9c636401f8322007a031c08500c61654395802f002e011c885815107720442031c5f3228a16543bd86e103e24a04437841100c60194537910302be063422780bd0a4e0c3c07480be82a3307c1948c1a829b016472883291c9904ce0178ee500b200bc099901d06524082099c3e706fa407a070c233160e055c8a9405980b23c64070813300b236f4017801917fa053478e8151037221d40de825d1f2906f643a8b0704ba07b40f884e11aed06e60178019029a2ff478e81cf0c52143411981f482a300bc00c8dbd029a2ff478e82331cae054443a825d1c95054631482ef089a22420a6c4e51e3d0166099802f01c200640138059029a2ff40a88b3308523a844c781cd1d4a) (ReplayFast.packedGroup 6 0x3f2029c0d100a602ca068c0d100a600ec77c40d1807600bc0a680d100f200fc07381e903da07ac114801911363cda073c03f060200bc01d801681a300bc0658079007e039c07e80d1041e0c7c24c40d18e7e034207ec1e903d6083c39f40e7805e032c0738079007e0d940e080d110fa0b9416f80fd03ba0a72068c0d103d503fe0bb829f0d31039e63785c30076318a03cc079007619f401f4079805e039c02980790076045c01f40e780a600ec0ba8c9480a700ec01f82c101ce164410592510276143c12889d5127a2294434829500a5039e01f82c10076094c12880e701fe013413940ff807e00ec12982c101bb168406e8ad7069d037616085a104a207ac2ba86c5111100ee01f80dd0076193c160406b9e0a16dc77e403b8076316c06e803b007e443471e8ec700d605f406540dd807603fc62d814d025203fc01d803f164e032c06e8ec6825303fc01d8efd007603fc2db8f0481ff00fc02882c1027a04a409582c30b42094407f861f0af611b42ba8fdc825706a4292816b05ba0b641278a8e825304f402889d504162a6433286d102520d040d381b502cd04a610584790ced03fe02880ff0b42094430f8575026204d201dc02f025204ac0ab803b0b6e3922095c03f005e04a401d80cb029a16dc769817d1c9104a60c6802f0196053401f801b025204ac01780191e3a03e47654129807e00bc065818d0036053400c80510252200c76880dd831e04ac02880d30b160c044e788e90e7e207c07582af23e6037429f87cb02a504a601f802f019606340a6801b00c200bc00c8f2b00a22864153801b00c23cc425c8387080e178c4408ecd139e12ec35b401b80a205e400d81c1035d006e12a80510036083c0948664831f01844f187ed086208442368630831b00bc0658061029a05bc01b803e807b32b40138c46807731bc06d8e51005e032c01f837b031a055c76d87d7139e162c4da820504aa1cfc36e862701d647cc26084fd0f96162401d803c831b032c0a6803f1db605f602880d3139e0c0408d88e9020d055e0a680cb02ae00fc1208eda82af16dc065814d007e090476940cb82ae16f463482b9007e0b044d781570b7a053400c8ed502561f5c4e7808903da081428589bf04d21afc8f9829f02be3d5c388915b1e423cbc0658f5482af0b047828f59029a373406d89af18de00fc02889bd1e6a3b6c0448f5d1ebe142c26988c50f0e2062068c851068a034206bc0d71f6105460558ffe829b05340ab8151007e0d846344157807e055c3cc830102a209ca0bac5c31935055e09d81518e7600fa0a6c5bd007e01248858c6e8277441486485c319b904d60288a5282570eb488a40ff8a1e0272074c0ab148103861db819312be220c389916d0f76453c0ad865902ea168c2d282cb05520c341368335090a163a01fc0e9025600bc070803f190e045400c403f807e03a4789403f81c200fc074812b18ba12e407f82930276067c3198135054218a43288f150e261cb209dc29f026b0a4c71f8f150c6615242ec82a10762148454689e881ff04d450989bf01fd04d62f881c881c303a4830403f81d204ac07080e9007e04aa099cc9d004e310a01fcf07004e00fc1d686671d9103a641d85c5025604d409d813300c233040748c8519be05342a48ce0829b034c02780611982334c1778ce1060a11340d984d31872062c5af4135907604ac2e685c51db6045402789bd009e00bc00c85c5052637345088233026a0bbc0d98f5f089a062c31041359422036c0f782a11106286a095c12b026a31742dd8c668257048c09581458e3a0272095c12b0a8e048a09ac123026a0b0209fc1ab13d621f43658b4881e324ec3a880f10de504d609181350e3a04ca09ac1350256048c56b8035072e01840a28095027e17146698ce119be33042a48cb4812b018404a4135824606a409a413f9952328c64f8ca70a92327209acc5d0b8a31ba099c9d90b8244aa097cad904322a12095c1230276049638e82c082473bcc2e28f0482230b047e24105804e39a207ec49909ae0cca068c0d10d5a214207ac38507a618e41b684690cdd03b60138e5081d332d40138c5481c30c6c01382b681b7077c72840d388da013c28b8404819f107c141816880f3170c2dc8b6500f24122051c0a302d5033617a82fb003502fe2e18198817b171400f40b19dee018477f408d820a2c2c18a405b9dee016c28885c31dea02345da405b80b63bda046c5110b860f9477a847b080e2ee47638e3d0082046c894833d0b0615ec092405b80ca3bec2e185f3013238f43d1840700b60e3476e83b1056a3c0c0be924e80b73c1402d8ef71e0a14442e1859522b61e6c781405b8b86019477d85f301321b548a28ec7080e1c141c68c5b07620674532805b003a07b48908d1880cb13d452b83c718b6023477986bd1b7202c477c806100ca3bfc68c823b016a38f41c68b2b080e0ddc77e40b19e0a0f1c1c680b1080e1e243bb80ce8163144405883c7071e0e34259853b096238f426580db01d902c635e8db9011a3bcc77f8f050a220fcc781408d94ae449c1e3808d1df202c40598f051cb63c0477e86891d8e02941c681ed080e178445f80ce8167170c78240b1811a3be477f8db9019a3c12046c2651c7901664858402808b009c27a8c52803f0164022801f011a21ec8b686c9016202cc11980e109ca)) (q (ReplayFast.packedGroup 6 0x1740b68e0d03da01b418a405d856a369201fc0110056381c04e806b035238147068dc90f621a243dc9237249500ae6e4809d00ba00fc06e80311b8200fc01580dd028a371c6e187af028630e206ec09d035603660578d9e80bb027438e805d1b79035e008859480e30a1c6f0405d802200ac2ca82a7120e1cc2015c09d1b7e00fc0158291001e27140d389ab04320b1c6df800f013a27140b188f0805702740d5802b109202745d3834704ce08540b4403f80ba01c401f8da480e3035c04e80710356062c01f871d1842370c00883bb10ea036488086150e8a0e6a06dc01111a249b206bc09d00e2069c12d80d7043205b206bc09d00e2096c5ef407180e2027443680d7030e060c2c8824902d206840b540d7813a01c42fc81690e8e0854016407184b601c201fc09d01aa096c01f8071858e060a01fc09d01ae058c12d803f0c1a0d141a5829c807f02740d5871d11c6035c2f2809d2326058c10e835b0e3a00fc8c88159023e01c41a2854d0d4e22bc42a4071813a096c1ad80d702c6464c10e871d02b2464401f85e500ba01c430980db0806205c8c5853e81b70d6c07d810106a5035e06b809c81b3004446a4071813a035412d8071071a0e3c219870f0d4e18342f280d7856a05b206ad193043204bc0b44071813a017438e821706b61a5c06a8071086629b206ac25b02d60a5c0c14071813a464c8c681ab07c212f4038405d8022027402e89df0316372403383b1019203166e583151b85017604e80c900ba1e04062829724ed017604e80c9001e018438e805d24ee2544472871508e6035c06a844309b61b4a06bc2c70431035602e809d01921c74472871508e617b406a88ab0bda05b426d87850fa5035602e88e5013a032438e83e30b020c940b6405d813a032438e80d501ae01742f540d780c2035c304844481af266431a40d584b6027456b82188193003c33c40c590da08743c0871d04b62b643c284e7086e12ec38a40c1802221d2059c11b0fbe2a7c28084c10aee14541a1408387e201841e38b0f01e901e600881c480d71bb404e403b81821e04436836b087a0874041884e806f2b5c0d48007142e494415a80f0805706ac598401d87020046008801d07ca00ac16089ed135e03542c88263052a24f2008c01d0b860044782401d8166007401d80370022048a01dc547013900de01b801d0582004478285bd1dfd00de0598061003a00ec00982c106c200da00ec02b00d601e400e80111c7901ae01580b3006a004401d8013018a0ad40b5816d0316086c064806b15ae2b64068c15901970b1c35140c981921714015803b00c200447828a111eba3d7c09f88a705410326015803b002602540308a1105463f7c78a40c59ca2171471f401d95ae0072059c0b3018a00440158e8106ce2b5c18d801d803a04f410440c5850a01e4059c01105823be203cc03b0026079203bc16b02da086c56c403f800205ac0b68189034e096c10c401d827a035443484870b0d00460088077003a170c2e28f0b00f20b3a00ec07700223d0406c89ec802300ec03b81910056004c008805112fa1b6401f872301b616f40648f2106c2063c6de8d1d016a00741d883bb1e3a03144f482e90165032601d801100a201dc4be803f0e46036c2de872b0056009c1bc84291c9611341cd83b107760e2c53e8e46807f004403b807901ae3b32008c0d700ee00ac00880dd0b8a00fc15380d114263aac7078be901c6009c6c48407212a07c406580c90452289a068c0dd007e171403b803b1ca20384391804f0096034201fc03b00ee064401f40e181ba171472880270545037606b8b21002201dc01585c9052628446dd8e3f0be2012c01382a301c20dc4786401181ae05bc01d8013010a004450880dd1642268c01d80771c7e009c15183b9164a064468d80b5163e2f3c00e8335045e1b5c36a870d0eaa1d7c8818b1911960e0c4a388f903f20b2c2718529083211643a040dd82de00ec00980d7010a004403b85c509e6268c69640d780c20a4c06e807700c2035a06ec0770b7a036603c8eda81af01e476a4077805e036403b80611bb600bc77540778076004c017801901b201dc1b080d681b3035c017801901b2095c07440d9805e006415d80d7805e3b7c2e28ef081ab094443440d18b8a00ec0c883b91bb208cc5748aab154903360ce8f7a819700ec009900f0b8a4032064c79500750316028802b036603140cd8958818b00ac31489eb0b5a06cc28190e680ef05442de82cc80d7276c2e085c52099014e03b82c0805700ac06282b90c66014c0354077827a01442e98ad707fd014e160805101b900ae06480c500560184319805300f209d2015c0cb005e0314064863302de0334116802b16a2034461f863302de03145a8803b00a2014c4be82a7002647a442c840700ee0e1c4fb84b3040624c43ef829f05c62a94016822905fe187a068c6fb01b23ada015c0c50c6600ec009802a819b0314064803b0c66004c066802b8ede00aa066c02f018a18cc0b78b51187e031406a86328197035c2de85b51f6d032601d80c50c660144029897d0e4601e4090802704f901e6064803a80a700bc06286330076004c4a48361003100fe388871b2206074c0b9403b807e00ec062403f807e01e458d80cb0166014c06885c3029a006401d8e51002e0abc07c91f31e960b6c49140b3819a) (q (ReplayFast.packedGroup 6 0xb040294023804606ac6f08a4b00d648e2011c0230d96292c2a540a98aa602a206ec34d103d014e7638113023a3b7458e81091b7203740298ef90242105c0a441218aa63a12084c0531df2042406e411d82260474010864f1ccd04760898d450aa6340a056c0ad1d05044e0aa80dd00a63be47828511022636e400b81098212050a08dce7d00423562084c0dd00a63be42298bf51dfd03ae71e80211a3103760298ef90163016c780408f811e356a04bc4b9012d02b66ae80211ef502268868d6080a7014c0444023834e008a044c0eb1d8e02b478084b91e0a187c11480891e06045c20385e3089a212c05840899e0202b41c9808910c2142c40c878b01f502b677a80dd1c7a02b4075c3011d8d02b61f280510052199430f8281014e089c01080ea814f0d6c1b28321014d021e056808681b303648c540ad809a02b2039c35d00e5040e0178ef881e7021400c40eba2ba10ac45e805881c33bf477f88931df502a6054877081bb38f42a98ec681b3463427d88aa80fb099c544807c81870f844d340bf86da0d941128670816715a42b285ee815b081c17c40a185823b7204fd0fd01e9026e0178ef4812f02fc81d408f80423de2040cf79004239fa02dc05b1e0901f60d2816880e70d6c1a486ae804b000408740238d9616b2010c11b00420c04047819d14b2157c30f89a3013e23a2010c0250336010401180290342008414f80410046038408d87ed0862268c03e8829013607b407880188043008c08d8041153e01cc21889a300fa008442c4073833600940d88ef88053009c5958ef88047066c011807306b60d9415982f7014d008e0d0804100461f7c54f80d9016614042bb8583085e045450384248047008c00880e11346046c020829f010200a404b91b300fa07b420380fd01ae1c4c153815f171e0e1c7ea4081855e0a7c011801101c2268c00c829914b203f43898f0702be07b441480eb080e24c425981168047008c52c80810082046c084851501b200a652c82fd0082046c084811d055e00b40d78b59018612545cd80ac8047268c08d804100461f7c54f85010166130404b842f00f9008e0cd829f1e0200a449884b3004620a420380f90f52045c541864c804700a449884b303363c04159829f004a03840f68223014206bc144828d0a2a157c20384c1093a13fc2d98121004644a400c40298336038415982af053e268c012811b008200a407581ed044602841af8289051a040c06e9129022a0bac2d980f1004503ae08d804113ee065404b891f23160d7c4bb40d98fbe203c54f40a19346010408d810901b2028420240d9900a0bdc039808180820a640594073804a066c070811b0082009c77c842b03690096070811b00820f940dc8a9f00e606740d091e9033e0bdc17e802d01d60364040850b0212025c0128b728103038403983e5033a47a40cf82f70102088c0dd882881030f948f4819f05da066c0d981a1033a046c020843d010207b40948ef281b301048d9919f00f901ce1b681b9023601cc345919080e70f940dc91e9033e0bb43ef81af034210d4387843d0712066c0d98a9f033a101c1b6835f0a02046c0208db9037a142c08483510aa215a48c880f3057e065401080731de607b435280d9104506f60d781bb880e04020dcc3e50532067c8f44121a41e40bc81a8689024106d604081af044506ce1f281b0835f046c02081ae8363009c0d041af80fa0a2c41441a1823601048f4819f05320bf43ef8a9f0a0213042bb85830a6614ec13d8bad00f9067e08d8041100a29642af85190b0214cc29a893100fa008419d419d82360104180808f14b2157c28c85330a6a24c43ef882905c60acc101802d167e273a0cdc0e11f0e02720ccc4b9022d065602089f70042000a0c7c155058229c477a80651df5055e06087e501ae456c32d81570c8619fc258401f856a12dc38340118022007a046c0110119044e0088112831b004456941898022198a0c3c01114710616008869482fb004491a41798022195a0bac011123505ce00883e682af00443a14153802243420a8c011108905360088abc828b004463c414380222b0209fc01115f504f6008874882770044393413580221e5a098c011176104be008928082570044537412980224852091c011062904860088900823f004426f411780222492086c011225d0406008913e81fb004443d40fb80221ec207cc0110be503d600890f881e300444c140e980221812073c01103b1038e00881d6814712cc1c783b1053e190c05140e18082046c15a816b153e05b4173821305fa2d7414e40dd821a06c408340d981b240dc22b903881b3116c22a903c818b00445a040718022454a036c01110fd01ae2c4866f0a95017656b874d0309007604e801d0352036200ec01100ba007404e8c231b9601ac0b581ab13fa370a035c2b51b3d017604e8ad70e3a372402e829f056a0ac4035806d184636f46e58b9504f2370a036c00f03562f5c038921a80d70274007806713be1b6c1d8818b00d5017604e805d13be062c03383b1001e1b6c6e4806b8022031202ec01100ba02740158dc915ae01ac16382131b7a33946e78dc480d7027400788f080bb05b404e403f878227d4455401d9c1e027401f806b1bf201746e484b91562007202ec05d013901ae008802b013a372470387b10f720dfc0c581ab1c0a) (ReplayFast.packedGroup 6 0xac409f403181120154047802117c200c2047c081009602247488ea1128205d472c88eb188d022604080bd1c860c2c00e802102b6222c7cf4081805e0202025c01f005e012c0448ef92056023c73f4089803e3ca40d5808910da3cb4721840f004206647d0408980960154018406f9d9e008474f404b805e0204011c1ab0bf201bc56b8023036a04e2018cf9103423a4200fc02f1dee2b5c07f8ecd07ca0224025801f0062390c15a811380420f3200fc0ff003e3c641f28089114604f200fc0ff096636441f28089009600c48ae801f1c8503fe0178ef701d306ac0578e42817b012c78440898096022407480bd0022417407f81151bd103fe025802f1fae064c83386070096072205ec0e90096416c05e90b281d3049477b408980c603a477b406380960044784404b8096014c0178063002e0084721406380c63b32025c04b1a3e3b34044806380c6044c029406380c6014a044c14d1e5101764e781ed045203fc0af404b823a014a01cc03d0072316c3458ec6807300e4002800b23c631da01cc04b007200146314039800a31b401c800515e6002c8f18c8118fe25a409a403980ba001402e811f221a00f402980890d1600e47bd4089809600f477c811f00ba44340958133011240cc20881991e0104ce7808173205a48cc73e412b9ab640ac04bc0971e01047e02e804b07b5017601e805d0582316a02ec03d18b6012c005805d0cf232e202ec05d18ca06ac0578703189d0176636805d198606ac0578c4880bb1a0c63740058582058400281a90362186449d812b00ba060201ec04b0266052401e811f0e7632ba08fc049004e442c624403d8292012c08f8133007a06b402483010f3206ec34181bd004e010a0dec3010f321cec65841bba2162bcc66e403d809604cc39d803d0293012c08f8149221a06ec0de8c47004231da0ded10d005e005c010837d18a906ee0178017004231220a4c04b023e05246318133037630442088099198106ee01784d3002e0c043cc837d123a33720a4c04b0e7604ce00881331e1600441bd817e82670044099801102de1a2c0a4411f805e012c1ed8011010a32a4024811e8097012c08a8c6c8097012c0de40e98dda0b02025c1bb009600440df80e92216327a074c04b0952442c6608cbd0d3603d44aa81c3089a03a411489cf18ed070e2f184070383066465f41bf8376012c269910b01ae1cac153915b073e113410f8c6a8377012c0de8011037e009c88581bb188506fe025910b18bd06f608a854718b506ee254804280fb05bc0298a9705822b64133807d06da04e20dcc0531de506de16081ab02d617e456b8297036506d616381b385822bd404ec25b013906c616082b5142d036600782c115ae0ad406c419d833a3be20d7cd310f023df20d0c0211ae1067e22682ee811f3c0404b808e833b1444782419b80423dd2075c0eb1d8d0396160857b01ca1b1a0cac0271e0501ae15a806a82ff057471f802103863c1a0aec149005b39541608ad7056a285c0b5816d23220694193802d02b201ac185800f003a3b3c0c28f8282b70b0438e8ad7056a2ac40b5816d23220c9c4ad8ad902b20e441c6825b00d60c2c01d84bd24320e8c3074149835a3dd204ec5fb013a2b6448a802c828b441c8174143801628fa051c0a30c8d015e02b8db88113022464c409584322b640b44031812a00c209fcad9027104c61f0857b092e2b92095c24704b200b2011c0230bed04860f880e2823f372c8858c6c823b390c0138f1882271f5c036c9cf03da08a407c806d228a0af414d815e820f11fc64440bb80a2014c48282f50bb60a7411480a9857a01b2022c05114c610ac2a7915d055622c423782428087010c7228e391c961f5c4e783011c9e3944140822900a603ec3f4878b01ea4604028816f109611342f189591002142c0838981069a09a42b58e4317323934348863f0961010e02280530152392c0178e3b008602ec3d783e501da3a447508317007903b607c914500a600bc0c8813102ba0af414f817e808b392c029802f1c7602a405d851101ea1ddc2c980c121da03e48a28043072603b40228da31b52295c2e889c2808b014c06090ed01f61fa407c914501ea460402485d1008a1a6c497898105da1eb40f6815f053e19048ee829c808b3a6c0228eb481db02ec28880f50eee164c6e480bb008600344608e47078e3a6205dc04300a603b474e4043818244040218ec324ce3aac05d8c5500120aac0c38d128177030487680f9228a014c0a680bb1a25010e02980c121da03e48a280f50eee14442c9812b008636c46888049221a1744629404381ea1ddc288812b0b2603e488d91810d06249c17681130086341c6848fb3180d010e02189b912da44346238c4d081e28ec1f5411380a603d48c0892705da03e48a28131041a2c62084c0f9228a07ec20e813f02be191408f40f780a603e455680c08153014c0178e3b032601c411480f9228a056c0f68a9902ba0a7c0a282bd02fd021e18c857c80d70b1c4784053810e01ac3278e3900a603dc035804d0ba602a2043c06b0c9e021a06cc0d90e6d021e02980870d3a01aa043c1090002014c035800706b60d741268113010e0562089c1090002014c12681e700d6058c084800100a609340f5833f03050426001804d00d6014c4e281b7115a1a7438e859902b2093419f90ce80d7)))) (q (q (ReplayFast.packedGroup 6 0x6c02480fd0e26014c01780190fae01140f687ef00cd01260068eca808b014c4e7822904aa1b7405491f2803700b40288053005e005400c800d008631145058e951cae006c61f403d805a014c00a8027007a010c0248e390176014402980270602034c4e7804511d2207a024c053004e391201ec3e5005a014c0178015003203f4389916d002e01740524015807200b4024801f00a600bc00a84a901ee02aa00ac039005a014c00f802f002a02ac3cc83010359005602480f6801b00b400a800d00a600bc01e80190072014c0178019009226f201ec05900a600bc01e801680b30034029802f00be0064230801f007a014440180651dae3b4425c8199080e178c02c88810aee16042c188bd02e2041c06f801b053e09dc7694065801a014c017805f003200f471c405f80a2442a018c06100850036006805f18ae01940188021032e312462a8339189900c6018800d00be315c0328c6280cf0134029816f23e61cf405288c9139d0196180804d00a600bc00c816f0fae018430f81ed050203c4134829f0e7a47ca02fc053005e003400c80d722b60a9c395803d1906007c029802f09a649a42268017043e320201ec05300da0292006c053001a1dbc01e400d80a6003401e4031829a3022006cc63006200340c38c08806344a401e8052802b00b4029802f00ca00640188301139e08a407e916d02ee0af414e8015055e38ea018c03100bd019601880ec80bf06b40294037809a03da018c0530062007c01780510ede03dc00c4031877204f41dc84ab018900b60188037003e078c016403180623b7c0178ef3000e001436691e902b900de01b8065001e48fc764403780ce017c032802d06f6001406c803680cf019400791e913460572032c05f005e06e202fc031022201ec00c4037805a0dec02f402d9e0e00dc033801f00ca00bc01680851b7201e40c28ef880f30194017808500f236e2042ce3f00ce007c0428185003902160428b711e1502160329193000a0ad40b683cd0436018e0688076805b018c2a3899b00590196018806480cf00c4032802f1de6019c4ef83b103163c4c0918f148103277c0d381a5001e23dc0438b850d9d01ce00780b300e6050201bcf0d006200dc0409023005e3f52040c03700c501e601880f3005e3c040428f750cce3c1481280fb0f720dfc73d806f856a00840b683b3014e495a031c03100c60196082811080c700bc7794057858206ac2fc816915ae008c05b8224806f0b040d580af1c7d00c60aa82c1001238fc013803102fe3c2a018c155058238fc01b80631d92013c02b910b0061015e03180570102018c764804f02f23172031c155058200240d18e3e80bf05fc7454037806e3b2202bc15505820024764805f0972013c0aa82c10012329c0bc805680bf03ec3c58117080e3b2402784030a1612c407c911b00be015e02b801e80bf232c2698ca880af018402b8bc300e1015e0c88c5c80630dec764804f0182440407e871301f226f400f803102be0a7c68d87d9080e100478a844d24d100c60048f071d92013c060910101f2446c07e916d1a3636ec0fd8f0f00f200c4786818b10363c54788819f24d100c60f68d1b1b763c340fd8f0f103a3c544628f10801301940048ef500622184018801f0182440407c911b01f61e2c1cf844d043e3c02004c0091dfa015c5958e3c80af013c763403181d606e40188ef903e205540ce805701f203f409491450d920bb440980e3053e08a414e8017004a4954086402586a20e941d3855d0049015e018819d00be018c0188ef9021a015c006806f173e2e840f880f9025204bc8a2832f04de052c409406f889a00c477c85ff01f6215c3c587ff1e023c141d7868109961914258405f8062067477c8063021a08ec5d0822b046e07c404580f9025204bc0809143228a105402f881306120b440a34063813e0482018c06103e215ac6dc80fd0d922bc477f4009801206e42e4803103e601bc00f8f0501f204a48a282ed028a40cc780829f09a6018c14e406f80de3be400481b900623ddc7808f0515fe046a037c009037200c40f9805300c203d487e80e30ad6297a004c00900cb3be403780b0801306e4037801f03e600c4030808f1b72019400480f501fa43f43898af1031e325a032c06f003e01940478db900de007c03081b903e6172404b80f521fa2bc464b8705080e038204bc1b90bfa48fc066408f80de02062b5801e80df3c041c980eb01fa1c4c07a90fd0372054c40982ed053e3c1414e88611e06018e15e8156806f008471f40318062014c01b8d57033639ea01bcf0503e617f40188f0101f21ea40c580d7054e12e434481510e62191c30a859d0762197c2d980ac80630424780401f803e018c1608ef6803f007c0188d1e803f007c794806f006e00c420880050382390c01b841100de0ad40c48199156242da037c037003e00bc04b8ef8806f00bc01b8ef680d30bb4094403780d23c640748f35006e00740188005017a248404c8407071a0e4427e83e1094604c4797403793363b32002c005006d01a600f8f28809724ec03492508063007c0378031009600c401082b50f023e72025c08100963a8c7508ea91d4e1e0401d8661053e04ec748403b861600ea044c055058e0d7c1ad830b04b6060c92482e1123e01d417e88550c1901d649c8a8b00ea0e4202acad70d3e) (q (ReplayFast.packedGroup 5 0x30ec1dc8b970279004e00c801700061c7400580c91876002c009402d801a07b40b180690539009600a81a706da0d743658af510fa099a00dc01b1c71004e7238b9702e9002e005800f81aa0d6c8c981b1056a1e04031400b802a003456b81b1056a05b41e680f503da084c87e82c7038e039a001c019002e000c720801515ae06c415a81131d95001e56b80070352001402587008007006400b8003004a004c00685f7043a07b4005802b001e007c68e80b5081606dc79040138032005c001800f003e298400b8019000600940098f21001a005c00c8003004a002c015800f003e172411d845b133e2bac2cf87630dce43f40488af1017202d418381ff235a1f440c689c8802739048c9802d0436087400982b500c500b60b682b5001a05b4007801307ba007c013825b14c2137414c802d11da24ac0e889a8805b00b400f400b8016390403580d4805b0eec74a4025802e006438e80170032000c657803515ae311406a82b506b6018a007c00f0e3a0094657923f18e9009638e802501b23a4a012c56b0056018401a871d001e2b5c01280d9007e3a6474e8e951d36341474b885d0cc21a6c05a8937018e20e2001c0170032000c016919301aa0d6c0d882b50f020562016c0031cad009e56b807705620252012cad70356486c51f8de1058e0a1c10c82b102cd000e00d82b50005006e06580768007000c0028ad70562025416382fd0002062c0d582e109ce18547918f1d01b63c92000c9c50306000406e400387ca21b40d2821d0ce217dc928802100822fec262866d058e0bf4185800310aa003c0bd8ab309ba03bc1ef83530a12049c09b843e8033006404d80168033005c00c802f1e09006600b8019020600bc00d8025003e009c76380d722b6005c017804f027a045c1dc83b7080e100c28582b50962134c51b4027802e00bc91d4025805e03d487e80610ad636e415a800d005e3bfc5078af08037005c0178e3c803300bc71e802f0a220264461841100320ad40d74019801a005407a91810eee43f44f0844d01321044288802f0042006400f84911b72164c6af81db05da0ad414e816b004a21ac309401981321044017837d1ac1005e05080118022003200ac1cf001b00b4029802f002a0aec00c8017001a3b2c02689bd006e317a00bc02d00a6009c02180150cd200b400a8053004e005c4e783c300360f1c1c2860922fe0b5c2bc89a68037014c00b8027139e08a4029802f02de13ac038401780a600bc0138031002d0056006803d003e006c00a8dbd001a08f200dc01b001a00f478d401b801a00f400d8ecb0042390200dc02d00a600bc00a8019007a014407b80bb01fa) (ReplayFast.packedGroup 4 0xe4c01c8047056a21840ca816b02da3c140c6806f04363bec0028029029e00cc34182fd1dfe215408c4007820600161d686668003000416082b500250006160800f232a007c000830b024a00ec00280d701fa1ba43648055003a008c1ad835f02fa002c009801902d2247c03f80750742022417e810f000e3cec096845b0125006600681ed05c223840714013800a0b040b5802d02d9003e00080411c71002e2bd85790185001e006801f02fa08ec79d40018582001c160800b000205b415882c102d206940c58671001e001406084ef0f6630ec72384331356185431d85a5013a0eec93b801e8003003c160800105c2006a000c2c1043600141608e39004e0bf4000400f801a001416081ab028617dc5eb80250bf20c4c01581ed003e06cc1d883111c95002e00a80050582002c0d585f7166a2bd2005ce39000a002c93b800e80170054160899b017e0c8c00280cf053a0ac404e91cf00fa05a41a68b3f02f60064085804f01ca0e82002c2c100260c2c4cd8005001638e2009c0150582004c38e82c700aa009c0058073064638e400cc2c1232a0204027810b074215642ad85ee8027049400a82c1058e009c0058057001f007c06b872b1876391c5cc8aba801700541609193056a0b1c00780550799000e00b80190006004c00f800b0e3a))) (q (ReplayFast.packedGroup 2 0x2e006802f000236e457881ed02da05a403f829f0316002c81f808d208d002e006802f00021a240fb925d0c963572003c003000a00bc0008f0100b6040a002c003002e001401780011c79001601780011d8e00bc00080051b720054010802f0002065415a816b02da3c140b28bf3000d001600a802f0002) (q (ReplayFast.packedGroup 1 0xe1608155000300440508005003e000c003800100c2020c0178f010ad63c1417880f5018203ec87e87b30f72002c820904b208a198434480a30c91) (ReplayFast.packedGroup 0 0x4400180090001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37480 : (runProg 6 (evenMask 217) (s37480,get4 s37480 0) p37480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have good : Claims4 f s37480 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3872,Z7540,(R u65 Z24 65)⟩,⟨Z1122,Z5781,Z1122,Z1122⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6708 u122 122) u125 125),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2809 u51 51),(R Z7136 u125 125),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z298 u66 66),Z5313,(R Z7681 u125 125),(R Z298 u66 66)⟩,⟨(R u96 Z1229 96),Z5870,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),(R (R Z6790 u13 13) u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3126 u57 57),(R Z7219 u10 10),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z654,Z5487,Z654,Z654⟩,⟨(R u89 Z1509 89),(R Z6164 u123 123),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2281 112),(R Z6903 u10 10),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,(R (R (R Z7329 u11 11) u75 75) u122 122),Z3454,Z3454⟩⟩,⟨⟨(R Z983 u81 81),Z5651,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6384,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2477 112),Z7004,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3677,(R Z7424 u13 13),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z172,Z4848,(R (R Z7566 u123 123) u125 125),Z172⟩,⟨Z1142,Z5811,Z1142,Z1142⟩,⟨Z1951,(R Z6731 u10 10),Z1951,Z1951⟩,⟨Z2862,(R Z7160 u122 122),Z2862,Z2862⟩⟩,⟨⟨Z344,Z5371,Z7759,Z344⟩,⟨Z1322,Z5976,Z1322,Z1322⟩,⟨(R u112 Z2071 112),Z6821,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3232,(R Z7259 u10 10),Z3232,Z3232⟩⟩,⟨⟨Z706,Z5538,Z706,Z706⟩,⟨(R u96 Z1556 96),(R (R Z6245 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z6924 u11 11) u75 75),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3512,(R (R Z7358 u11 11) u75 75),Z3512,Z3512⟩⟩,⟨⟨Z1014,Z5702,Z1014,Z1014⟩,⟨Z1796,Z6435,Z1796,Z1796⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7038 u10 10) u13 13),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3760,(R (R Z7458 u13 13) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5001,Z7619,(R u65 Z225 65)⟩,⟨Z1175,Z5834,Z1175,Z1175⟩,⟨Z1971,(R Z6751 u10 10),Z1971,Z1971⟩,⟨Z2959,(R (R (R Z7178 u10 10) u11 11) u75 75),Z2959,Z2959⟩⟩,⟨⟨Z380,Z5403,(R (R Z7795 u122 122) u125 125),Z380⟩,⟨Z1378,(R Z6044 u13 13),Z1378,Z1378⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6855 u125 125),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3318,(R (R (R Z7291 u10 10) u122 122) u125 125),Z3318,Z3318⟩⟩,⟨⟨(R Z775 u75 75),Z5561,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1600 96),(R (R (R Z6284 u11 11) u75 75) u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R (R Z6944 u13 13) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3589,(R (R (R Z7376 u11 11) u75 75) u125 125),Z3589,Z3589⟩⟩,⟨⟨Z1035,Z5730,Z1035,Z1035⟩,⟨Z1844,Z6548,Z1844,Z1844⟩,⟨(R u49 Z2694 49),(R (R Z7060 u11 11) u75 75),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3813,(R (R (R Z7487 u13 13) u122 122) u125 125),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5167,Z7656,(R (R Z269 u2 2) u5 5)⟩,⟨Z1195,Z5852,Z1195,Z1195⟩,⟨Z2004,(R (R Z6770 u11 11) u75 75),Z2004,Z2004⟩,⟨Z3054,(R (R (R Z7199 u10 10) u13 13) u122 122),Z3054,Z3054⟩⟩,⟨⟨Z565,Z5452,(R (R Z7847 u122 122) u125 125),Z565⟩,⟨(R u96 Z1450 96),(R (R Z6105 u11 11) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R Z6883 u123 123) u125 125),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,⟨Z3378,(R (R Z7310 u11 11) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5581,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1646 96),(R (R Z6341 u13 13) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R Z6969 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3644,(R Z7398 u13 13),Z3644,Z3644⟩⟩,⟨⟨Z1076,Z5758,Z1076,Z1076⟩,⟨Z1869,(R Z6620 u122 122),Z1869,Z1869⟩,⟨(R Z2759 u50 50),(R Z7093 u123 123),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3848,(R Z7509 u122 122),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3878,(R Z7545 u125 125),(R u65 Z118 65)⟩,⟨Z1127,Z5785,Z1127,Z1127⟩,⟨Z1925,(R (R Z6715 u11 11) u75 75),Z1925,Z1925⟩,⟨Z2823,Z7141,Z2823,Z2823⟩⟩,⟨⟨Z309,Z5336,(R (R Z7685 u122 122) u123 123),Z309⟩,⟨(R u96 Z1238 96),Z5906,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z6796,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3163,(R Z7229 u10 10),Z3163,Z3163⟩⟩,⟨⟨(R Z666 u73 73),Z5504,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1522 32),(R Z6200 u10 10),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z6911 u10 10),Z2292,Z2292⟩,⟨Z3467,(R (R Z7334 u11 11) u75 75),Z3467,Z3467⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5669,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1749,(R Z6397 u125 125),Z1749,Z1749⟩,⟨(R u112 Z2481 112),(R Z7008 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3701,(R Z7430 u13 13),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z176,Z4865,(R Z7577 u125 125),Z176⟩,⟨Z1148,Z5815,Z1148,Z1148⟩,⟨Z1956,Z6738,Z1956,Z1956⟩,⟨Z2867,(R Z7164 u122 122),Z2867,Z2867⟩⟩,⟨⟨Z348,Z5376,(R (R Z7768 u123 123) u125 125),Z348⟩,⟨(R (R Z1330 u10 10) u25 25),Z5996,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u41 Z2084 41),(R Z6827 u123 123),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7263 u10 10) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z721,Z5544,Z721,Z721⟩,⟨(R u96 Z1560 96),(R (R Z6254 u11 11) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6929 u11 11) u75 75) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3519,(R (R Z7362 u11 11) u75 75),Z3519,Z3519⟩⟩,⟨⟨Z1018,Z5711,Z1018,Z1018⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6448 u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2673,(R Z7047 u10 10),Z2673,Z2673⟩,⟨Z3764,(R Z7474 u13 13),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5055,(R Z7626 u125 125),(R u65 Z232 65)⟩,⟨Z1181,Z5840,Z1181,Z1181⟩,⟨Z1975,(R Z6756 u10 10),Z1975,Z1975⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7183 u10 10) u11 11) u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z401,Z5410,Z7808,Z401⟩,⟨(R (R Z1411 u75 75) u123 123),Z6056,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R Z2188 u122 122),(R Z6861 u123 123),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3328,(R (R (R Z7295 u11 11) u13 13) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5565,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),(R (R (R Z6292 u11 11) u75 75) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6949,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3616,(R (R (R Z7386 u11 11) u75 75) u123 123),Z3616,Z3616⟩⟩,⟨⟨Z1039,Z5740,Z1039,Z1039⟩,⟨Z1848,(R Z6564 u123 123),Z1848,Z1848⟩,⟨Z2734,(R (R (R Z7065 u11 11) u75 75) u122 122),Z2734,Z2734⟩,⟨Z3821,Z7493,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z276,Z5192,Z7661,Z276⟩,⟨Z1199,Z5856,Z1199,Z1199⟩,⟨Z2015,(R (R Z6775 u11 11) u75 75),Z2015,Z2015⟩,⟨Z3078,(R Z7203 u10 10),Z3078,Z3078⟩⟩,⟨⟨(R Z591 u10 10),Z5462,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1457 96),Z6116,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z6889,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3388,(R (R Z7315 u11 11) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5585,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1650 96),(R (R Z6347 u13 13) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z6976,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3651,(R Z7405 u13 13),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5764,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1879,Z6660,Z1879,Z1879⟩,⟨(R (R Z2782 u114 114) u117 117),Z7109,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3855,Z7523,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4767,Z7557,(R Z139 u75 75)⟩,⟨Z1131,Z5792,Z1131,Z1131⟩,⟨Z1931,Z6722,Z1931,Z1931⟩,⟨(R Z2838 u115 115),Z7146,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5355,Z7737,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),(R Z5942 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R Z6804 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3180,(R Z7248 u10 10),Z3180,Z3180⟩⟩,⟨⟨Z671,Z5514,Z671,Z671⟩,⟨(R u32 Z1532 32),(R (R Z6224 u10 10) u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u41 Z2312 41),(R (R Z6915 u10 10) u123 123),(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3495,(R (R Z7339 u11 11) u75 75),Z3495,Z3495⟩⟩,⟨⟨Z992,Z5681,Z992,Z992⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6402,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2485 112),Z7022,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,(R Z7444 u13 13),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z186,Z4884,Z7593,Z186⟩,⟨Z1159,Z5825,Z1159,Z1159⟩,⟨Z1960,Z6743,Z1960,Z1960⟩,⟨Z2878,(R Z7168 u123 123),Z2878,Z2878⟩⟩,⟨⟨Z352,Z5389,(R Z7773 u122 122),Z352⟩,⟨(R u89 Z1338 89),Z6016,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R u41 (R Z2104 u33 33) 41) u57 57),Z6844,(R (R u41 (R Z2104 u33 33) 41) u57 57),(R (R u41 (R Z2104 u33 33) 41) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7271 u10 10) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z748 u13 13),Z5550,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1575 32),(R (R Z6264 u11 11) u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z6933 u13 13),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3525,(R (R (R Z7367 u11 11) u75 75) u122 122),Z3525,Z3525⟩⟩,⟨⟨Z1023,Z5716,Z1023,Z1023⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7051 u10 10) u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3771,(R Z7479 u13 13),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5101,Z7644,(R u65 Z239 65)⟩,⟨Z1187,Z5844,Z1187,Z1187⟩,⟨Z1988,(R (R Z6761 u10 10) u122 122),Z1988,Z1988⟩,⟨Z3006,(R (R (R (R Z7187 u10 10) u11 11) u75 75) u125 125),Z3006,Z3006⟩⟩,⟨⟨Z497,Z5415,(R Z7813 u123 123),Z497⟩,⟨(R u32 Z1424 32),Z6067,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u41 Z2201 41),(R Z6871 u122 122),(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3337,(R (R (R Z7301 u11 11) u13 13) u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5570,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),(R Z6313 u13 13),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),(R Z6956 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3620,(R (R (R Z7390 u11 11) u75 75) u123 123),Z3620,Z3620⟩⟩,⟨⟨Z1044,Z5744,Z1044,Z1044⟩,⟨Z1856,Z6584,Z1856,Z1856⟩,⟨Z2744,(R Z7070 u13 13),Z2744,Z2744⟩,⟨Z3827,(R Z7499 u123 123),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z283,Z5274,(R Z7665 u123 123),Z283⟩,⟨(R u32 Z1209 32),Z5861,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,(R Z6779 u13 13),Z2019,Z2019⟩,⟨(R Z3103 u123 123),(R Z7209 u10 10),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z614 u75 75),Z5473,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1481,Z6132,Z1481,Z1481⟩,⟨(R u48 Z2259 48),Z6895,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3395,(R (R (R Z7319 u11 11) u75 75) u125 125),Z3395,Z3395⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5616,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z6364,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6992,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3660,(R (R Z7409 u13 13) u123 123),Z3660,Z3660⟩⟩,⟨⟨Z1101,Z5770,Z1101,Z1101⟩,⟨(R (R Z1896 u5 5) u33 33),Z6676,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2787,Z7114,Z2787,Z2787⟩,⟨Z3861,(R Z7529 u123 123),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4812,(R Z7562 u123 123),Z160⟩,⟨Z1138,Z5805,Z1138,Z1138⟩,⟨Z1937,Z6727,Z1937,Z1937⟩,⟨Z2843,(R Z7150 u123 123),Z2843,Z2843⟩⟩,⟨⟨Z332,Z5363,(R Z7746 u123 123),Z332⟩,⟨(R u121 (R u89 Z1287 89) 121),(R Z5964 u10 10),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R u112 Z2064 112),(R Z6816 u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3211,(R (R Z7254 u10 10) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R Z697 u10 10),Z5529,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1546 96),(R (R (R Z6236 u11 11) u13 13) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R Z6919 u11 11) u75 75),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3501,(R (R Z7353 u11 11) u75 75),Z3501,Z3501⟩⟩,⟨⟨Z1001,Z5690,Z1001,Z1001⟩,⟨(R (R Z1787 u3 3) u33 33),Z6420,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2645,(R Z7031 u122 122),Z2645,Z2645⟩,⟨Z3733,(R (R Z7452 u13 13) u125 125),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4902,Z7601,(R Z190 u66 66)⟩,⟨Z1163,Z5830,Z1163,Z1163⟩,⟨Z1967,(R Z6747 u125 125),Z1967,Z1967⟩,⟨Z2890,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z2890,Z2890⟩⟩,⟨⟨Z359,Z5396,(R Z7786 u125 125),Z359⟩,⟨Z1350,Z6031,Z1350,Z1350⟩,⟨(R u41 Z2144 41),Z6850,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7284 u10 10) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z770,Z5557,Z770,Z770⟩,⟨(R u32 Z1579 32),(R (R Z6276 u11 11) u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z6940 u13 13),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3564,(R (R Z7372 u11 11) u75 75),Z3564,Z3564⟩⟩,⟨⟨Z1028,Z5724,Z1028,Z1028⟩,⟨Z1822,(R Z6488 u123 123),Z1822,Z1822⟩,⟨(R u49 Z2687 49),(R (R Z7055 u11 11) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3794,(R (R Z7483 u13 13) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z262,Z5154,(R Z7651 u125 125),Z262⟩,⟨Z1191,Z5848,Z1191,Z1191⟩,⟨Z1995,(R (R Z6765 u11 11) u75 75),Z1995,Z1995⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7193 u10 10) u13 13),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5423,(R Z7836 u125 125),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z6088,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6877 u125 125),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3357,(R (R (R (R Z7305 u11 11) u13 13) u75 75) u123 123),Z3357,Z3357⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5576,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),(R Z6328 u13 13),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z6961,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3637,(R (R (R Z7394 u11 11) u75 75) u125 125),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5750,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1865,(R Z6600 u125 125),Z1865,Z1865⟩,⟨Z2754,(R (R Z7081 u13 13) u125 125),Z2754,Z2754⟩,⟨Z3831,Z7504,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z293,Z5293,(R Z7677 u125 125),Z293⟩,⟨(R u32 Z1216 32),Z5865,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,(R Z6785 u13 13),Z2024,Z2024⟩,⟨Z3114,(R (R Z7214 u10 10) u125 125),Z3114,Z3114⟩⟩,⟨⟨Z647,Z5479,Z647,Z647⟩,⟨Z1500,Z6148,Z1500,Z1500⟩,⟨(R u112 Z2274 112),(R Z6899 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3434,(R (R Z7324 u11 11) u75 75),Z3434,Z3434⟩⟩,⟨⟨Z967,Z5641,Z967,Z967⟩,⟨(R u96 Z1658 96),Z6372,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6999 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3666,(R Z7414 u13 13),Z3666,Z3666⟩⟩,⟨⟨Z1112,Z5775,Z1112,Z1112⟩,⟨Z1906,(R Z6692 u122 122),Z1906,Z1906⟩,⟨Z2796,Z7128,Z2796,Z2796⟩,⟨Z3867,Z7535,Z3867,Z3867⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3874,Z7541,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1124,Z5782,Z1124,Z1124⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6712 u123 123) u125 125),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2810 u51 51),Z7137,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z299 u66 66),Z5330,(R Z7682 u122 122),(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z5871,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),(R (R Z6791 u13 13) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3130 u57 57),(R Z7221 u10 10),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z660,Z5489,Z660,Z660⟩,⟨(R Z1516 u125 125),(R Z6168 u125 125),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2285 112),(R Z6904 u10 10),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3455,(R (R (R Z7330 u11 11) u75 75) u123 123),Z3455,Z3455⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5652,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6388,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7005,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3684,(R Z7425 u13 13),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z173,Z4850,Z7568,Z173⟩,⟨Z1143,Z5812,Z1143,Z1143⟩,⟨Z1953,(R (R Z6732 u11 11) u75 75),Z1953,Z1953⟩,⟨Z2864,(R Z7161 u123 123),Z2864,Z2864⟩⟩,⟨⟨Z345,Z5372,(R Z7762 u125 125),Z345⟩,⟨Z1325,Z5980,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z6823,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3235,(R Z7260 u10 10),Z3235,Z3235⟩⟩,⟨⟨Z714,Z5540,Z714,Z714⟩,⟨(R u96 Z1557 96),(R (R Z6246 u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R Z6926 u11 11) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3514,(R (R (R Z7359 u11 11) u75 75) u122 122),Z3514,Z3514⟩⟩,⟨⟨Z1015,Z5704,Z1015,Z1015⟩,⟨Z1798,Z6436,Z1798,Z1798⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7043 u10 10),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3761,(R (R Z7459 u13 13) u123 123),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5028,(R Z7621 u123 123),(R u65 Z226 65)⟩,⟨Z1177,Z5836,Z1177,Z1177⟩,⟨Z1972,(R Z6752 u10 10),Z1972,Z1972⟩,⟨Z2962,(R (R (R Z7179 u10 10) u11 11) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z382,Z5404,Z7803,Z382⟩,⟨(R (R Z1383 u11 11) u25 25),Z6045,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R (R Z2185 u105 105) u122 122),Z6857,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3320,(R (R (R Z7292 u10 10) u123 123) u125 125),Z3320,Z3320⟩⟩,⟨⟨Z777,Z5562,Z777,Z777⟩,⟨(R u96 Z1601 96),(R (R (R Z6285 u11 11) u75 75) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R (R Z6945 u13 13) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3613,(R (R Z7383 u11 11) u75 75),Z3613,Z3613⟩⟩,⟨⟨Z1036,Z5731,Z1036,Z1036⟩,⟨Z1845,Z6552,Z1845,Z1845⟩,⟨(R u49 Z2698 49),(R (R Z7062 u11 11) u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3816,(R (R (R Z7488 u13 13) u123 123) u125 125),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5181,(R Z7657 u122 122),(R (R Z270 u2 2) u5 5)⟩,⟨Z1196,Z5853,Z1196,Z1196⟩,⟨Z2006,(R (R Z6771 u11 11) u75 75),Z2006,Z2006⟩,⟨Z3066,(R (R (R Z7200 u10 10) u13 13) u123 123),Z3066,Z3066⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z5453,(R (R Z7848 u123 123) u125 125),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1451 96),(R (R Z6106 u11 11) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),(R Z6884 u10 10),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3380,(R (R Z7311 u11 11) u75 75),Z3380,Z3380⟩⟩,⟨⟨Z920,Z5582,Z920,Z920⟩,⟨(R u96 Z1647 96),(R (R Z6343 u13 13) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z6972,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3645,(R Z7399 u13 13),Z3645,Z3645⟩⟩,⟨⟨(R Z1089 u81 81),Z5759,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1870,(R Z6624 u123 123),Z1870,Z1870⟩,⟨Z2774,(R Z7094 u125 125),Z2774,Z2774⟩,⟨Z3849,(R Z7510 u123 123),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3881,Z7553,(R u65 Z126 65)⟩,⟨Z1128,Z5786,Z1128,Z1128⟩,⟨Z1927,(R Z6716 u13 13),Z1927,Z1927⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7142 u122 122),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z310,Z5337,(R (R Z7686 u122 122) u125 125),Z310⟩,⟨(R u96 Z1241 96),Z5930,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z6798,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3175,(R Z7230 u10 10),Z3175,Z3175⟩⟩,⟨⟨(R Z667 u73 73),Z5505,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1523 32),(R Z6212 u10 10),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6912 u10 10),Z2295,Z2295⟩,⟨Z3488,(R (R Z7335 u11 11) u75 75),Z3488,Z3488⟩⟩,⟨⟨Z989,Z5671,Z989,Z989⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6398 u125 125),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),Z7010,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3703,(R (R Z7431 u13 13) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z177,Z4867,Z7588,Z177⟩,⟨Z1151,Z5816,Z1151,Z1151⟩,⟨Z1957,Z6739,Z1957,Z1957⟩,⟨Z2869,(R Z7165 u123 123),Z2869,Z2869⟩⟩,⟨⟨Z349,Z5378,Z7770,Z349⟩,⟨(R Z1333 u10 10),Z6000,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u41 (R u9 Z2087 9) 41),(R Z6828 u125 125),(R u41 (R u9 Z2087 9) 41),(R u41 (R u9 Z2087 9) 41)⟩,⟨(R (R Z3259 u123 123) u125 125),(R (R Z7264 u10 10) u125 125),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z723,Z5545,Z723,Z723⟩,⟨(R u96 Z1561 96),(R (R Z6258 u11 11) u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6930 u11 11) u75 75) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3521,(R (R Z7364 u11 11) u75 75),Z3521,Z3521⟩⟩,⟨⟨Z1019,Z5712,Z1019,Z1019⟩,⟨(R (R Z1814 u97 97) u115 115),Z6456,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7048 u10 10),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3765,(R Z7475 u13 13),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5056,(R Z7628 u123 123),(R u65 Z233 65)⟩,⟨Z1184,Z5841,Z1184,Z1184⟩,⟨Z1976,(R Z6758 u10 10),Z1976,Z1976⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7184 u10 10) u11 11) u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z5411,(R Z7809 u122 122),Z403⟩,⟨(R u32 Z1414 32),Z6062,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R Z6862 u125 125),Z2189,Z2189⟩,⟨Z3331,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5567,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6296 u13 13),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z6950,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3617,(R (R (R Z7387 u11 11) u75 75) u125 125),Z3617,Z3617⟩⟩,⟨⟨Z1040,Z5741,Z1040,Z1040⟩,⟨Z1850,(R Z6568 u125 125),Z1850,Z1850⟩,⟨Z2736,(R (R (R Z7066 u11 11) u75 75) u123 123),Z2736,Z2736⟩,⟨Z3823,Z7496,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z277,Z5193,Z7662,Z277⟩,⟨Z1200,Z5857,Z1200,Z1200⟩,⟨Z2016,(R (R (R Z6776 u11 11) u75 75) u122 122),Z2016,Z2016⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7205 u10 10),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z605,Z5464,Z605,Z605⟩,⟨(R u96 Z1458 96),Z6120,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z6891,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3390,(R (R Z7316 u11 11) u75 75),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5586,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1651 96),(R (R Z6348 u13 13) u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),Z6978,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3654,(R Z7406 u13 13),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5765,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1892 u33 33),(R Z6664 u122 122),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7110,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3857,Z7526,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4769,(R Z7559 u123 123),Z141⟩,⟨Z1133,Z5794,Z1133,Z1133⟩,⟨Z1932,Z6723,Z1932,Z1932⟩,⟨(R (R Z2839 u115 115) u117 117),Z7147,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5359,(R Z7739 u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),(R Z5946 u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R Z6805 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3184,(R Z7249 u10 10),Z3184,Z3184⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5519,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1533 32),(R (R Z6228 u10 10) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2319 u13 13),(R (R Z6916 u10 10) u125 125),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3496,(R (R (R Z7340 u11 11) u75 75) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z993,Z5683,Z993,Z993⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z7023,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3710,(R Z7448 u13 13),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z187,Z4888,(R Z7595 u123 123),Z187⟩,⟨Z1160,Z5826,Z1160,Z1160⟩,⟨Z1962,Z6744,Z1962,Z1962⟩,⟨Z2879,(R Z7169 u125 125),Z2879,Z2879⟩⟩,⟨⟨Z353,Z5391,(R Z7775 u125 125),Z353⟩,⟨(R u89 Z1339 89),(R Z6020 u122 122),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2136,(R Z6846 u123 123),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7280 u10 10) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z764,Z5551,Z764,Z764⟩,⟨(R u32 Z1576 32),(R (R Z6270 u11 11) u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z6934 u13 13),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3528,(R (R (R Z7368 u11 11) u75 75) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z1024,Z5720,Z1024,Z1024⟩,⟨Z1819,Z6476,Z1819,Z1819⟩,⟨(R Z2680 u114 114),(R (R Z7052 u10 10) u125 125),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3773,(R (R Z7480 u13 13) u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z244,Z5107,Z7647,Z244⟩,⟨Z1188,Z5845,Z1188,Z1188⟩,⟨Z1989,(R (R Z6762 u10 10) u123 123),Z1989,Z1989⟩,⟨Z3009,(R (R Z7188 u10 10) u13 13),Z3009,Z3009⟩⟩,⟨⟨Z498,Z5416,(R Z7814 u125 125),Z498⟩,⟨(R u32 Z1426 32),Z6068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u41 Z2203 41),(R Z6873 u125 125),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3339,(R (R (R Z7302 u11 11) u13 13) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5571,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1624,(R Z6315 u13 13),Z1624,Z1624⟩,⟨(R u48 Z2409 48),(R Z6957 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3632,(R (R (R Z7391 u11 11) u75 75) u125 125),Z3632,Z3632⟩⟩,⟨⟨Z1046,Z5747,Z1046,Z1046⟩,⟨Z1857,Z6588,Z1857,Z1857⟩,⟨Z2748,(R Z7078 u13 13),Z2748,Z2748⟩,⟨Z3828,(R Z7500 u125 125),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z287,Z5283,(R Z7666 u125 125),Z287⟩,⟨(R u32 Z1210 32),Z5862,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2020,(R Z6781 u13 13),Z2020,Z2020⟩,⟨Z3107,(R Z7210 u10 10),Z3107,Z3107⟩⟩,⟨⟨(R Z616 u75 75),Z5476,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1489 u13 13) u25 25),Z6136,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u48 Z2261 48),Z6896,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R (R Z7320 u11 11) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5624,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z6368,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6995,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3661,(R (R Z7410 u13 13) u125 125),Z3661,Z3661⟩⟩,⟨⟨Z1102,Z5772,Z1102,Z1102⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6680 u122 122),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2790,(R Z7115 u122 122),Z2790,Z2790⟩,⟨Z3862,(R Z7530 u125 125),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4818,(R Z7563 u125 125),Z161⟩,⟨Z1139,Z5807,Z1139,Z1139⟩,⟨Z1940,(R Z6728 u122 122),Z1940,Z1940⟩,⟨Z2844,(R Z7151 u125 125),Z2844,Z2844⟩⟩,⟨⟨Z333,Z5368,(R Z7747 u125 125),Z333⟩,⟨(R u121 (R u89 Z1293 89) 121),(R (R Z5966 u11 11) u75 75),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u112 Z2065 112),(R Z6817 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3222,(R (R Z7255 u10 10) u123 123),Z3222,Z3222⟩⟩,⟨⟨Z702,Z5531,Z702,Z702⟩,⟨(R u96 Z1547 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R Z6920 u11 11) u75 75),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3505,(R (R Z7354 u11 11) u75 75),Z3505,Z3505⟩⟩,⟨⟨Z1003,Z5692,Z1003,Z1003⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6428,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7032 u123 123),Z2646,Z2646⟩,⟨Z3756,(R Z7453 u13 13),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4903,(R Z7604 u125 125),(R Z191 u66 66)⟩,⟨Z1164,Z5831,Z1164,Z1164⟩,⟨Z1968,(R (R (R Z6748 u10 10) u11 11) u75 75),Z1968,Z1968⟩,⟨Z2891,(R (R (R Z7174 u10 10) u11 11) u75 75),Z2891,Z2891⟩⟩,⟨⟨Z377,Z5399,Z7787,Z377⟩,⟨(R Z1359 u122 122),Z6032,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2162 u10 10),Z6851,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7286 u10 10) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z772 u75 75),Z5558,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1580 32),(R (R Z6277 u11 11) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z6941 u13 13),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3566,(R (R Z7373 u11 11) u75 75),Z3566,Z3566⟩⟩,⟨⟨Z1029,Z5726,Z1029,Z1029⟩,⟨Z1828,(R Z6492 u125 125),Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R (R Z7056 u11 11) u75 75),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3799,(R (R Z7484 u13 13) u123 123),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z263,Z5156,Z7652,Z263⟩,⟨Z1192,Z5849,Z1192,Z1192⟩,⟨Z1996,(R (R Z6766 u11 11) u75 75),Z1996,Z1996⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7196 u10 10) u13 13),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5427,(R Z7838 u123 123),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),(R Z6092 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z6879 u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨Z3359,(R (R (R (R Z7306 u11 11) u13 13) u75 75) u125 125),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5577,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),(R Z6332 u13 13),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6962,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3639,(R (R (R (R Z7395 u11 11) u75 75) u122 122) u123 123),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5751,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1866,Z6608,Z1866,Z1866⟩,⟨(R Z2755 u50 50),Z7083,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3832,Z7506,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5309,Z7678,(R Z294 u66 66)⟩,⟨(R u32 Z1218 32),Z5866,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R Z6787 u13 13),Z2025,Z2025⟩,⟨Z3115,(R Z7215 u10 10),Z3115,Z3115⟩⟩,⟨⟨Z648,Z5480,Z648,Z648⟩,⟨(R u89 Z1503 89),Z6152,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),(R Z6900 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3436,(R (R Z7326 u11 11) u75 75),Z3436,Z3436⟩⟩,⟨⟨Z968,Z5645,Z968,Z968⟩,⟨Z1712,Z6377,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z7000 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3668,(R Z7417 u13 13),Z3668,Z3668⟩⟩,⟨⟨Z1114,Z5776,Z1114,Z1114⟩,⟨Z1912,(R Z6696 u123 123),Z1912,Z1912⟩,⟨Z2797,Z7129,Z2797,Z2797⟩,⟨Z3868,(R Z7536 u122 122),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7543 u122 122),(R u65 Z115 65)⟩,⟨Z1125,Z5783,Z1125,Z1125⟩,⟨(R (R Z1923 u97 97) u117 117),Z6713,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2813 u51 51),Z7139,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z300,Z5332,(R Z7683 u123 123),Z300⟩,⟨(R u96 Z1235 96),Z5872,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),(R (R Z6792 u13 13) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3131 u57 57),(R Z7222 u10 10),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z664,Z5499,Z664,Z664⟩,⟨(R u32 Z1520 32),(R (R (R Z6170 u10 10) u11 11) u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R Z6907 u10 10),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3456,(R (R (R Z7331 u11 11) u75 75) u125 125),Z3456,Z3456⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5662,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6392 u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7006 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3697,(R Z7428 u13 13),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z174,Z4857,Z7573,Z174⟩,⟨Z1145,Z5813,Z1145,Z1145⟩,⟨Z1954,(R Z6733 u13 13),Z1954,Z1954⟩,⟨Z2865,(R Z7162 u125 125),Z2865,Z2865⟩⟩,⟨⟨Z346,Z5373,(R Z7765 u125 125),Z346⟩,⟨(R (R Z1328 u10 10) u25 25),Z5984,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2074 112),Z6825,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3236,(R Z7261 u10 10),Z3236,Z3236⟩⟩,⟨⟨Z715,Z5541,Z715,Z715⟩,⟨(R u96 Z1558 96),(R (R Z6247 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z6927 u11 11) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3515,(R (R (R Z7360 u11 11) u75 75) u123 123),Z3515,Z3515⟩⟩,⟨⟨Z1016,Z5706,Z1016,Z1016⟩,⟨Z1800,(R Z6440 u122 122),Z1800,Z1800⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7044 u10 10),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3762,(R (R Z7460 u13 13) u125 125),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5035,Z7623,(R u65 Z227 65)⟩,⟨Z1178,Z5837,Z1178,Z1178⟩,⟨Z1973,(R Z6754 u10 10),Z1973,Z1973⟩,⟨Z2965,(R (R (R Z7180 u10 10) u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z386,Z5405,(R Z7806 u123 123),Z386⟩,⟨(R u89 Z1388 89),Z6048,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6858,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3322,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5563,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),(R (R (R Z6288 u11 11) u75 75) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),Z6946,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3614,(R (R Z7384 u11 11) u75 75),Z3614,Z3614⟩⟩,⟨⟨Z1037,Z5733,Z1037,Z1037⟩,⟨Z1846,Z6556,Z1846,Z1846⟩,⟨(R u49 Z2699 49),(R (R Z7063 u11 11) u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3817,Z7489,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5189,(R Z7658 u123 123),(R (R Z272 u2 2) u5 5)⟩,⟨Z1197,Z5854,Z1197,Z1197⟩,⟨Z2009,(R (R Z6773 u11 11) u75 75),Z2009,Z2009⟩,⟨Z3067,(R (R (R Z7201 u10 10) u13 13) u125 125),Z3067,Z3067⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5455,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1452 96),(R (R Z6108 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),(R (R Z6885 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3384,(R (R Z7312 u11 11) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5583,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),(R (R Z6344 u13 13) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),Z6973,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3647,(R Z7401 u13 13),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5760,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1871,(R Z6628 u125 125),Z1871,Z1871⟩,⟨Z2776,Z7097,Z2776,Z2776⟩,⟨Z3852,(R Z7511 u125 125),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3884,(R Z7555 u123 123),(R u65 Z127 65)⟩,⟨Z1129,Z5787,Z1129,Z1129⟩,⟨Z1929,Z6717,Z1929,Z1929⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7143 u123 123),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z320,Z5339,(R (R Z7687 u123 123) u125 125),Z320⟩,⟨(R u96 Z1242 96),Z5934,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z6801,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3176,(R Z7233 u10 10),Z3176,Z3176⟩⟩,⟨⟨(R Z669 u73 73),Z5507,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1530 32),(R Z6216 u10 10),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u41 Z2300 41),(R Z6913 u10 10),(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨Z3489,(R (R Z7337 u11 11) u75 75),Z3489,Z3489⟩⟩,⟨⟨Z990,Z5678,Z990,Z990⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6399 u125 125),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2483 112),Z7011,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3704,(R (R Z7432 u13 13) u123 123),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z184,Z4875,Z7591,Z184⟩,⟨Z1152,Z5823,Z1152,Z1152⟩,⟨Z1958,Z6740,Z1958,Z1958⟩,⟨Z2870,(R Z7166 u125 125),Z2870,Z2870⟩⟩,⟨⟨Z350,Z5381,Z7771,Z350⟩,⟨(R u89 Z1335 89),Z6008,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u41 (R u9 Z2090 9) 41),Z6839,(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7266 u10 10),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z724,Z5547,Z724,Z724⟩,⟨(R u32 Z1573 32),(R (R Z6260 u11 11) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6931 u11 11) u75 75) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3522,(R (R Z7365 u11 11) u75 75),Z3522,Z3522⟩⟩,⟨⟨Z1021,Z5713,Z1021,Z1021⟩,⟨(R (R Z1815 u97 97) u115 115),Z6460,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7049 u10 10),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3767,(R (R Z7477 u13 13) u123 123),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5064,(R Z7629 u125 125),(R u65 Z237 65)⟩,⟨Z1185,Z5842,Z1185,Z1185⟩,⟨Z1977,(R Z6759 u10 10),Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R (R Z7185 u10 10) u11 11) u75 75) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z5413,(R Z7810 u123 123),Z404⟩,⟨(R u32 Z1418 32),Z6064,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u41 Z2192 41),Z6869,(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3333,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5568,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6304 u13 13),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z6951,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3618,(R (R Z7388 u11 11) u75 75),Z3618,Z3618⟩⟩,⟨⟨Z1041,Z5742,Z1041,Z1041⟩,⟨Z1852,Z6572,Z1852,Z1852⟩,⟨Z2742,(R (R (R Z7067 u11 11) u75 75) u125 125),Z2742,Z2742⟩,⟨Z3825,Z7497,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z281,Z5202,Z7663,Z281⟩,⟨(R u32 Z1203 32),Z5858,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2017,(R (R (R Z6777 u11 11) u75 75) u123 123),Z2017,Z2017⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7206 u10 10),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z606,Z5467,Z606,Z606⟩,⟨Z1466,Z6124,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6892,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3393,(R (R (R Z7317 u11 11) u75 75) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5597,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z6352,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2453,(R Z6979 u122 122),Z2453,Z2453⟩,⟨Z3656,(R Z7407 u13 13),Z3656,Z3656⟩⟩,⟨⟨Z1095,Z5767,Z1095,Z1095⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6668 u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7112,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3859,Z7527,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4784,(R Z7560 u125 125),Z158⟩,⟨Z1134,Z5797,Z1134,Z1134⟩,⟨Z1933,Z6725,Z1933,Z1933⟩,⟨Z2840,Z7148,Z2840,Z2840⟩⟩,⟨⟨Z329,Z5360,(R Z7740 u125 125),Z329⟩,⟨(R u89 Z1281 89),Z5957,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2058 112),Z6810,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7251 u10 10),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5520,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1534 32),(R (R Z6232 u10 10) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,(R (R (R Z6917 u11 11) u13 13) u75 75),Z2330,Z2330⟩,⟨Z3498,(R (R (R Z7341 u11 11) u75 75) u123 123),Z3498,Z3498⟩⟩,⟨⟨Z995,Z5684,Z995,Z995⟩,⟨Z1770,Z6412,Z1770,Z1770⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7024 u122 122),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3716,(R Z7449 u13 13),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4895,(R Z7596 u125 125),(R Z188 u66 66)⟩,⟨Z1161,Z5827,Z1161,Z1161⟩,⟨Z1963,(R Z6745 u122 122),Z1963,Z1963⟩,⟨Z2887,(R (R Z7171 u122 122) u125 125),Z2887,Z2887⟩⟩,⟨⟨Z354,Z5393,Z7783,Z354⟩,⟨(R u89 Z1341 89),(R Z6028 u125 125),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u41 Z2141 41),(R Z6847 u125 125),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7281 u10 10) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z765,Z5553,Z765,Z765⟩,⟨(R u32 Z1577 32),(R (R Z6272 u11 11) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z6936 u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3533,(R (R (R Z7369 u11 11) u75 75) u125 125),Z3533,Z3533⟩⟩,⟨⟨Z1025,Z5721,Z1025,Z1025⟩,⟨Z1820,Z6480,Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3774,(R (R Z7481 u13 13) u123 123),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z247,Z5137,Z7648,Z247⟩,⟨Z1189,Z5846,Z1189,Z1189⟩,⟨Z1990,(R (R Z6763 u10 10) u125 125),Z1990,Z1990⟩,⟨Z3018,(R (R Z7190 u10 10) u13 13),Z3018,Z3018⟩⟩,⟨⟨Z501,Z5417,(R (R Z7817 u123 123) u125 125),Z501⟩,⟨(R u32 Z1431 32),Z6080,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2214 u11 11),Z6874,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3351,(R (R (R Z7303 u11 11) u13 13) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z883,Z5573,Z883,Z883⟩,⟨(R u32 Z1634 32),(R Z6316 u13 13),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),(R Z6958 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3633,(R (R (R Z7392 u11 11) u75 75) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R Z1064 u17 17),Z5748,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1858,(R Z6592 u122 122),Z1858,Z1858⟩,⟨Z2749,(R (R Z7079 u13 13) u122 122),Z2749,Z2749⟩,⟨Z3829,Z7502,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z288,Z5284,(R Z7675 u122 122),Z288⟩,⟨(R u32 Z1212 32),Z5863,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,(R Z6783 u13 13),Z2022,Z2022⟩,⟨Z3108,(R (R Z7212 u10 10) u122 122),Z3108,Z3108⟩⟩,⟨⟨Z617,Z5477,Z617,Z617⟩,⟨(R u89 Z1497 89),Z6140,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),Z6897,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3432,(R (R Z7322 u11 11) u75 75),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5628,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z6369,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6996,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3663,(R Z7411 u13 13),Z3663,Z3663⟩⟩,⟨⟨Z1104,Z5773,Z1104,Z1104⟩,⟨Z1899,(R Z6684 u123 123),Z1899,Z1899⟩,⟨Z2791,(R Z7116 u123 123),Z2791,Z2791⟩,⟨Z3863,Z7531,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4825,(R (R Z7564 u122 122) u123 123),(R (R Z164 u2 2) u3 3)⟩,⟨Z1140,Z5809,Z1140,Z1140⟩,⟨Z1943,(R Z6729 u123 123),Z1943,Z1943⟩,⟨Z2847,Z7158,Z2847,Z2847⟩⟩,⟨⟨Z342,Z5369,(R Z7757 u123 123),Z342⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z5968 u11 11) u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6819,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3225,(R (R Z7256 u10 10) u125 125),Z3225,Z3225⟩⟩,⟨⟨Z703,Z5534,Z703,Z703⟩,⟨(R u96 Z1548 96),(R (R Z6242 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2345 u125 125),(R (R Z6922 u11 11) u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3506,(R (R Z7356 u11 11) u75 75),Z3506,Z3506⟩⟩,⟨⟨Z1005,Z5697,Z1005,Z1005⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6432,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2647,(R Z7033 u125 125),Z2647,Z2647⟩,⟨Z3758,(R Z7456 u13 13),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4913,Z7608,(R Z193 u66 66)⟩,⟨Z1167,Z5832,Z1167,Z1167⟩,⟨Z1969,(R (R Z6749 u10 10) u13 13),Z1969,Z1969⟩,⟨Z2892,(R (R (R Z7175 u10 10) u11 11) u75 75),Z2892,Z2892⟩⟩,⟨⟨Z378,Z5400,(R Z7790 u125 125),Z378⟩,⟨Z1360,(R Z6036 u10 10),Z1360,Z1360⟩,⟨Z2177,Z6852,Z2177,Z2177⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7287 u10 10) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z773 u75 75),Z5559,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1581 32),(R (R Z6280 u11 11) u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6942 u13 13),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3568,(R (R (R Z7374 u11 11) u75 75) u122 122),Z3568,Z3568⟩⟩,⟨⟨Z1030,Z5727,Z1030,Z1030⟩,⟨Z1834,Z6536,Z1834,Z1834⟩,⟨(R u49 Z2692 49),(R (R Z7058 u11 11) u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3800,(R (R Z7485 u13 13) u125 125),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z267,Z5164,Z7654,Z267⟩,⟨Z1193,Z5850,Z1193,Z1193⟩,⟨Z2001,(R (R Z6767 u11 11) u75 75),Z2001,Z2001⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7197 u10 10) u13 13),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5429,(R Z7844 u123 123),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),(R Z6096 u123 123),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z6880 u125 125),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨Z3372,(R (R Z7307 u11 11) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5579,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),(R Z6336 u13 13),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6965,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3641,(R (R (R (R Z7396 u11 11) u75 75) u122 122) u125 125),Z3641,Z3641⟩⟩,⟨⟨Z1070,Z5753,Z1070,Z1070⟩,⟨Z1867,Z6612,Z1867,Z1867⟩,⟨(R Z2756 u50 50),Z7085,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3842,Z7507,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5311,(R Z7679 u122 122),(R Z295 u66 66)⟩,⟨(R u32 Z1219 32),Z5867,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,(R Z6788 u13 13),Z2027,Z2027⟩,⟨Z3120,(R Z7217 u10 10),Z3120,Z3120⟩⟩,⟨⟨Z652,Z5484,Z652,Z652⟩,⟨(R u89 Z1504 89),Z6156,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z6901 u10 10) u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3437,(R (R Z7327 u11 11) u75 75),Z3437,Z3437⟩⟩,⟨⟨Z970,Z5648,Z970,Z970⟩,⟨Z1723,Z6379,Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z7001,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3670,(R Z7418 u13 13),Z3670,Z3670⟩⟩,⟨⟨Z1119,Z5777,Z1119,Z1119⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6700 u125 125),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2801,Z7131,Z2801,Z2801⟩,⟨Z3869,(R Z7537 u123 123),Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3876,(R Z7544 u123 123),(R u65 Z117 65)⟩,⟨Z1126,Z5784,Z1126,Z1126⟩,⟨Z1924,(R Z6714 u10 10),Z1924,Z1924⟩,⟨Z2821,Z7140,Z2821,Z2821⟩⟩,⟨⟨Z308,Z5334,(R Z7684 u125 125),Z308⟩,⟨(R u96 Z1236 96),(R (R Z5891 u11 11) u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z6794,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3158,(R Z7228 u10 10),Z3158,Z3158⟩⟩,⟨⟨(R Z665 u73 73),Z5501,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1521 32),(R (R (R Z6172 u10 10) u11 11) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z6908 u10 10),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3460,(R (R Z7333 u11 11) u75 75),Z3460,Z3460⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5668,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6396 u123 123),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z7007 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3699,(R Z7429 u13 13),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z175,Z4860,Z7574,Z175⟩,⟨Z1147,Z5814,Z1147,Z1147⟩,⟨Z1955,Z6736,Z1955,Z1955⟩,⟨Z2866,Z7163,Z2866,Z2866⟩⟩,⟨⟨Z347,Z5374,(R (R Z7767 u122 122) u125 125),Z347⟩,⟨(R Z1329 u25 25),Z5992,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),(R Z6826 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3257,(R (R Z7262 u10 10) u122 122),Z3257,Z3257⟩⟩,⟨⟨Z720,Z5543,Z720,Z720⟩,⟨(R u96 Z1559 96),(R (R Z6248 u11 11) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R (R Z6928 u11 11) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3517,(R (R (R Z7361 u11 11) u75 75) u125 125),Z3517,Z3517⟩⟩,⟨⟨Z1017,Z5707,Z1017,Z1017⟩,⟨Z1809,(R Z6444 u123 123),Z1809,Z1809⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7045 u10 10),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3763,(R (R Z7467 u13 13) u125 125),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5053,(R Z7625 u123 123),(R u65 Z231 65)⟩,⟨Z1180,Z5839,Z1180,Z1180⟩,⟨Z1974,(R Z6755 u10 10),Z1974,Z1974⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7182 u10 10) u11 11) u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z400,Z5409,(R Z7807 u125 125),Z400⟩,⟨(R u89 Z1397 89),Z6052,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2187 u105 105) u122 122),Z6859,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3326,(R (R (R Z7294 u11 11) u13 13) u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5564,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),(R (R (R Z6290 u11 11) u75 75) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6947,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3615,(R (R (R Z7385 u11 11) u75 75) u122 122),Z3615,Z3615⟩⟩,⟨⟨Z1038,Z5738,Z1038,Z1038⟩,⟨Z1847,(R Z6560 u122 122),Z1847,Z1847⟩,⟨(R u49 Z2700 49),(R (R Z7064 u11 11) u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3820,Z7491,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z275,Z5191,(R Z7659 u125 125),Z275⟩,⟨Z1198,Z5855,Z1198,Z1198⟩,⟨Z2014,(R (R Z6774 u11 11) u75 75),Z2014,Z2014⟩,⟨Z3077,(R Z7202 u10 10),Z3077,Z3077⟩⟩,⟨⟨(R Z590 u11 11),Z5459,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1456 96),(R Z6112 u13 13),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z6887,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3385,(R (R Z7314 u11 11) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5584,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),(R (R Z6345 u13 13) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),Z6974,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3649,(R Z7402 u13 13),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5762,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1873,Z6656,Z1873,Z1873⟩,⟨(R (R Z2781 u114 114) u117 117),Z7108,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3854,Z7522,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3885,(R Z7556 u125 125),(R u65 Z130 65)⟩,⟨Z1130,Z5788,Z1130,Z1130⟩,⟨Z1930,Z6721,Z1930,Z1930⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7144 u125 125),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5353,Z7736,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z5938,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R Z6803 u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3179,(R (R Z7237 u10 10) u125 125),Z3179,Z3179⟩⟩,⟨⟨(R Z670 u73 73),Z5508,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1531 32),(R Z6220 u10 10),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2303,(R (R Z6914 u10 10) u122 122),Z2303,Z2303⟩,⟨Z3491,(R (R Z7338 u11 11) u75 75),Z3491,Z3491⟩⟩,⟨⟨Z991,Z5679,Z991,Z991⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6400 u125 125),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R Z7015 u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3706,(R (R Z7433 u13 13) u125 125),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z185,Z4882,Z7592,Z185⟩,⟨Z1154,Z5824,Z1154,Z1154⟩,⟨Z1959,Z6742,Z1959,Z1959⟩,⟨Z2873,(R Z7167 u122 122),Z2873,Z2873⟩⟩,⟨⟨Z351,Z5388,Z7772,Z351⟩,⟨(R u89 Z1336 89),Z6012,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u41 (R u9 Z2096 9) 41),Z6840,(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,⟨Z3264,(R (R Z7269 u10 10) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5548,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1574 32),(R (R Z6262 u11 11) u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R Z6932 u13 13),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3524,(R (R Z7366 u11 11) u75 75),Z3524,Z3524⟩⟩,⟨⟨Z1022,Z5715,Z1022,Z1022⟩,⟨(R (R Z1817 u97 97) u115 115),Z6464,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7050 u10 10) u122 122),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3769,(R (R Z7478 u13 13) u125 125),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5088,Z7643,(R u65 Z238 65)⟩,⟨Z1186,Z5843,Z1186,Z1186⟩,⟨Z1978,(R Z6760 u10 10),Z1978,Z1978⟩,⟨Z3005,(R (R (R (R Z7186 u10 10) u11 11) u75 75) u123 123),Z3005,Z3005⟩⟩,⟨⟨Z405,Z5414,(R Z7811 u125 125),Z405⟩,⟨(R u32 Z1420 32),Z6065,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u41 Z2200 41),Z6870,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3335,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5569,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),(R Z6312 u13 13),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z6955,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3619,(R (R (R Z7389 u11 11) u75 75) u122 122),Z3619,Z3619⟩⟩,⟨⟨Z1042,Z5743,Z1042,Z1042⟩,⟨Z1854,Z6580,Z1854,Z1854⟩,⟨Z2743,(R Z7068 u13 13),Z2743,Z2743⟩,⟨Z3826,(R Z7498 u122 122),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z282,Z5255,(R Z7664 u122 122),Z282⟩,⟨(R u32 Z1206 32),Z5860,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,(R (R (R Z6778 u11 11) u75 75) u125 125),Z2018,Z2018⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7207 u10 10),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R Z612 u75 75),Z5470,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1475,Z6130,Z1475,Z1475⟩,⟨(R u48 Z2255 48),Z6893,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3394,(R (R (R Z7318 u11 11) u75 75) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z936,Z5608,Z936,Z936⟩,⟨(R u96 Z1653 96),Z6356,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6981 u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3658,(R (R Z7408 u13 13) u122 122),Z3658,Z3658⟩⟩,⟨⟨Z1099,Z5768,Z1099,Z1099⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6672 u125 125),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2786 u114 114),Z7113,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3860,(R Z7528 u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4793,(R Z7561 u122 122),Z159⟩,⟨Z1137,Z5801,Z1137,Z1137⟩,⟨Z1934,Z6726,Z1934,Z1934⟩,⟨Z2841,(R Z7149 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z331,Z5362,Z7743,Z331⟩,⟨(R u121 (R u89 Z1284 89) 121),Z5960,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R u112 Z2061 112),Z6814,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7253 u10 10),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R Z695 u13 13),Z5526,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1535 32),(R (R (R Z6234 u11 11) u13 13) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,(R (R Z6918 u11 11) u75 75),Z2336,Z2336⟩,⟨Z3500,(R (R (R Z7342 u11 11) u75 75) u125 125),Z3500,Z3500⟩⟩,⟨⟨Z999,Z5686,Z999,Z999⟩,⟨(R (R Z1786 u33 33) u51 51),Z6416,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2628,(R Z7026 u125 125),Z2628,Z2628⟩,⟨Z3721,(R (R Z7451 u13 13) u123 123),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4900,Z7597,(R Z189 u66 66)⟩,⟨Z1162,Z5828,Z1162,Z1162⟩,⟨Z1966,(R Z6746 u123 123),Z1966,Z1966⟩,⟨Z2888,(R (R Z7172 u123 123) u125 125),Z2888,Z2888⟩⟩,⟨⟨Z357,Z5394,(R Z7784 u122 122),Z357⟩,⟨Z1347,Z6029,Z1347,Z1347⟩,⟨(R u41 Z2142 41),Z6848,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7283 u10 10),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z766,Z5554,Z766,Z766⟩,⟨(R u32 Z1578 32),(R (R Z6274 u11 11) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z6937 u13 13),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3536,(R (R Z7371 u11 11) u75 75),Z3536,Z3536⟩⟩,⟨⟨Z1027,Z5723,Z1027,Z1027⟩,⟨Z1821,(R Z6484 u122 122),Z1821,Z1821⟩,⟨(R u49 Z2686 49),(R (R Z7054 u11 11) u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3793,(R (R Z7482 u13 13) u125 125),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z261,Z5139,(R Z7650 u123 123),Z261⟩,⟨Z1190,Z5847,Z1190,Z1190⟩,⟨Z1993,(R (R (R Z6764 u11 11) u13 13) u75 75),Z1993,Z1993⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7192 u10 10) u13 13),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z504,Z5422,(R Z7835 u123 123),Z504⟩,⟨(R u32 Z1432 32),Z6084,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6876 u123 123),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3352,(R (R (R (R Z7304 u11 11) u13 13) u75 75) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z894,Z5574,Z894,Z894⟩,⟨(R u32 Z1636 32),(R Z6320 u13 13),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6959,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3635,(R (R (R Z7393 u11 11) u75 75) u123 123),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5749,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1860,(R Z6596 u123 123),Z1860,Z1860⟩,⟨Z2750,(R (R Z7080 u13 13) u123 123),Z2750,Z2750⟩,⟨Z3830,Z7503,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z289,Z5291,(R Z7676 u123 123),Z289⟩,⟨(R u32 Z1215 32),Z5864,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,(R Z6784 u13 13),Z2023,Z2023⟩,⟨Z3109,(R (R Z7213 u10 10) u123 123),Z3109,Z3109⟩⟩,⟨⟨Z646,Z5478,Z646,Z646⟩,⟨(R u89 Z1498 89),Z6145,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),(R Z6898 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3433,(R (R Z7323 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5631,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z6371,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6997,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3665,(R Z7413 u13 13),Z3665,Z3665⟩⟩,⟨⟨Z1105,Z5774,Z1105,Z1105⟩,⟨Z1901,(R Z6688 u125 125),Z1901,Z1901⟩,⟨Z2795,(R Z7117 u125 125),Z2795,Z2795⟩,⟨Z3866,Z7534,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4846,(R (R Z7565 u122 122) u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z1141,Z5810,Z1141,Z1141⟩,⟨Z1950,(R Z6730 u125 125),Z1950,Z1950⟩,⟨Z2861,Z7159,Z2861,Z2861⟩⟩,⟨⟨Z343,Z5370,(R Z7758 u125 125),Z343⟩,⟨Z1307,(R Z5972 u13 13),Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6820,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3226,(R Z7257 u10 10),Z3226,Z3226⟩⟩,⟨⟨Z704,Z5537,Z704,Z704⟩,⟨(R u96 Z1549 96),(R (R Z6244 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z6923 u11 11) u75 75),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3509,(R (R Z7357 u11 11) u75 75),Z3509,Z3509⟩⟩,⟨⟨Z1010,Z5701,Z1010,Z1010⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6433,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R (R (R Z7037 u10 10) u11 11) u75 75),Z2648,Z2648⟩,⟨Z3759,(R Z7457 u13 13),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4971,Z7618,(R u65 Z221 65)⟩,⟨Z1173,Z5833,Z1173,Z1173⟩,⟨Z1970,(R Z6750 u10 10),Z1970,Z1970⟩,⟨Z2958,(R (R (R Z7176 u10 10) u11 11) u75 75),Z2958,Z2958⟩⟩,⟨⟨Z379,Z5401,(R Z7793 u125 125),Z379⟩,⟨Z1369,(R (R Z6038 u11 11) u75 75),Z1369,Z1369⟩,⟨Z2180,(R Z6853 u122 122),Z2180,Z2180⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7289 u10 10) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z5560,Z774,Z774⟩,⟨(R u96 Z1599 96),(R (R (R Z6282 u11 11) u75 75) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R (R Z6943 u13 13) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3572,(R (R (R Z7375 u11 11) u75 75) u123 123),Z3572,Z3572⟩⟩,⟨⟨Z1031,Z5728,Z1031,Z1031⟩,⟨Z1843,Z6540,Z1843,Z1843⟩,⟨(R u49 Z2693 49),(R (R Z7059 u11 11) u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3810,(R (R (R Z7486 u13 13) u122 122) u123 123),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5166,Z7655,(R (R Z268 u2 2) u5 5)⟩,⟨Z1194,Z5851,Z1194,Z1194⟩,⟨Z2002,(R (R Z6769 u11 11) u75 75),Z2002,Z2002⟩,⟨Z3052,(R (R Z7198 u10 10) u13 13),Z3052,Z3052⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5430,(R Z7845 u125 125),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),(R Z6100 u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z6882 u122 122) u125 125),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3375,(R (R Z7308 u11 11) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5580,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),(R (R Z6340 u13 13) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),Z6967,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3642,(R (R (R (R Z7397 u11 11) u75 75) u123 123) u125 125),Z3642,Z3642⟩⟩,⟨⟨Z1071,Z5757,Z1071,Z1071⟩,⟨Z1868,Z6616,Z1868,Z1868⟩,⟨(R Z2757 u50 50),Z7090,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3847,Z7508,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5312,(R Z7680 u123 123),(R Z296 u66 66)⟩,⟨(R u32 Z1221 32),Z5869,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,(R Z6789 u13 13),Z2028,Z2028⟩,⟨Z3121,(R Z7218 u10 10),Z3121,Z3121⟩⟩,⟨⟨Z653,Z5486,Z653,Z653⟩,⟨Z1506,(R Z6160 u122 122),Z1506,Z1506⟩,⟨(R u112 Z2280 112),(R (R Z6902 u10 10) u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,(R (R Z7328 u11 11) u75 75),Z3452,Z3452⟩⟩,⟨⟨Z979,Z5649,Z979,Z979⟩,⟨(R (R Z1733 u33 33) u50 50),Z6380,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7003,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3675,(R (R Z7421 u13 13) u123 123),Z3675,Z3675⟩⟩,⟨⟨Z1121,Z5778,Z1121,Z1121⟩,⟨(R Z1919 u97 97),(R (R Z6704 u122 122) u123 123),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2807,Z7133,Z2807,Z2807⟩,⟨Z3870,(R Z7538 u125 125),Z3870,Z3870⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37480 ok37480)
