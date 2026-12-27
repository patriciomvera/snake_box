import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s10397 : Store4 := (node (node (node (node (node (lf 141838208024580) (lf 65426780905495) (lf 7379508360984463310872) (lf 141838208024580)) (node (lf 1279072873654419468) (lf 16577847527) (lf 7896161325630509187124) (lf 1279072873654419468)) (node (lf 133053390700723) (lf 69827377979483) (lf 1720402) (lf 133053390700723)) (node (lf 47834058006599) (lf 3547567) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 11342651529) (lf 14564368537) (lf 9298113859841822457880) (lf 11342651529)) (node (lf 15503532199) (lf 16174915757) (lf 9298113888429124780108) (lf 15503532199)) (node (lf 65424633258007) (lf 140204578889919) (lf 130851816718356) (lf 65424633258007)) (node (lf 14027432139) (lf 3391829) (lf 14027432139) (lf 14027432139))) (node (node (lf 3422740499) (lf 8389369941) (lf 9297978754052024352796) (lf 3422740499)) (node (lf 33538124898317) (lf 16175194289) (lf 111059801817096) (lf 33538124898317)) (node (lf 16845873339) (lf 3547567) (lf 137452242026566) (lf 16845873339)) (node (lf 14027448525) (lf 3342715) (lf 14027448525) (lf 14027448525))) (node (node (lf 10256777044238889312274) (lf 17114587355) (lf 7379517383576880857140) (lf 10256777044238889312274)) (node (lf 3288719377) (lf 138555110080692) (lf 111060741341206) (lf 3288719377)) (node (lf 12819325111) (lf 3195179) (lf 12819325111) (lf 12819325111)) (node (lf 133055538446547) (lf 7895918111459421437968) (lf 133055538446547) (lf 133055538446547)))) (node (node (node (lf 1237129) (lf 135804116164759) (lf 9371756720948718764056) (lf 1237129)) (node (lf 10537312397) (lf 16577781927) (lf 9298122882434240004148) (lf 10537312397)) (node (lf 12148170901) (lf 140204578660539) (lf 111063962566726) (lf 12148170901)) (node (lf 1035945575865450695) (lf 3293511) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 1155085) (lf 67626072694859) (lf 9371909843336049639448) (lf 1155085)) (node (lf 11879653543) (lf 138554170245292) (lf 9298122900026426048596) (lf 11879653543)) (node (lf 3825655861) (lf 1148555360443547838) (lf 111060741341206) (lf 3825655861)) (node (lf 14832738445) (lf 3539287) (lf 14832738445) (lf 14832738445))) (node (node (lf 29139004497941) (lf 8389369885) (lf 7822338307344378200092) (lf 29139004497941)) (node (lf 11879686285) (lf 1990867) (lf 111060070252556) (lf 11879686285)) (node (lf 8389107771) (lf 3326231) (lf 137452510462026) (lf 8389107771)) (node (lf 16174948557) (lf 3441021) (lf 16174948557) (lf 16174948557))) (node (node (lf 48929945329673) (lf 14966972575) (lf 9371765743541136310324) (lf 48929945329673)) (node (lf 11879686289) (lf 2023543) (lf 108863060230186) (lf 11879686289)) (node (lf 12819292319) (lf 3326251) (lf 12819292319) (lf 12819292319)) (node (lf 1531274456747122708) (lf 6641530511643681980440) (lf 1531274456747122708) (lf 1531274456747122708)))) (node (node (node (lf 1630359) (lf 5973401625) (lf 7822320290746845429784) (lf 1630359)) (node (lf 1409192) (lf 1925323) (lf 9298077847537477845046) (lf 1409192)) (node (lf 12685058197) (lf 1711436586065559612) (lf 130855977467986) (lf 12685058197)) (node (lf 1486237360290619402) (lf 3293515) (lf 1486237360290619402) (lf 1486237360290619402))) (node (node (lf 112161730035853) (lf 14967070923) (lf 6862999529118679597084) (lf 112161730035853)) (node (lf 828759099802173576) (lf 140203907735759) (lf 9372081014206750490710) (lf 828759099802173576)) (node (lf 12416639145) (lf 3227907) (lf 7748524306153106620438) (lf 12416639145)) (node (lf 12322920488879407095882) (lf 3490145) (lf 12322920488879407095882) (lf 12322920488879407095882))) (node (node (lf 98966516727957) (lf 14832804045) (lf 9371900838335818137628) (lf 98966516727957)) (node (lf 1548461) (lf 16846315731) (lf 108861046964236) (lf 1548461)) (node (lf 12685107381) (lf 3391773) (lf 137455463252086) (lf 12685107381)) (node (lf 50033618231379) (lf 3383707) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 972878684850667656) (lf 1827033) (lf 9298059832039456702516) (lf 972878684850667656)) (node (lf 16174686353) (lf 9372063017957968363734) (lf 1458226) (lf 16174686353)) (node (lf 9371806279240076607646) (lf 3309875) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14295916693) (lf 7822122132363240767512) (lf 14295916693) (lf 14295916693)))) (node (node (node (lf 9740061028098951421956) (lf 16711885015) (lf 8043699234030272217112) (lf 9740061028098951421956)) (node (lf 30239724216359) (lf 16846250187) (lf 9298113878533520130106) (lf 30239724216359)) (node (lf 31339772796967) (lf 69827243729007) (lf 82473304375316) (lf 31339772796967)) (node (lf 128657491869899) (lf 3195219) (lf 128657491869899) (lf 128657491869899))) (node (node (lf 114361021636744) (lf 16846119115) (lf 7896017197248293535772) (lf 114361021636744)) (node (lf 1342104577880973322) (lf 9372026984762366017710) (lf 1114120) (lf 1342104577880973322)) (node (lf 16711622825) (lf 3326211) (lf 111062620389426) (lf 16711622825)) (node (lf 131406606491851) (lf 3449251) (lf 131406606491851) (lf 131406606491851))) (node (node (lf 30238650343447) (lf 6376054863) (lf 7822230222052832739358) (lf 30238650343447)) (node (lf 61026049810471) (lf 16980582581) (lf 137448349712396) (lf 61026049810471)) (node (lf 1564735) (lf 3211559) (lf 1564735) (lf 1564735)) (node (lf 120410953392339) (lf 7526956208386795044880) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 14631026844) (lf 1925351) (lf 8043699249423435006004) (lf 14631026844)) (node (lf 1378133375436873746) (lf 9372063017957162926262) (lf 130853829984306) (lf 1378133375436873746)) (node (lf 1564857) (lf 3350935) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 6641539518842936737816) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 872488965) (lf 103367511432038939215151126) (lf 7527082313574408159256) (lf 872488965)) (node (lf 1279072875734867988) (lf 16040911047) (lf 9298113875234985246772) (lf 1279072875734867988)) (node (lf 1482805) (lf 69827377979451) (lf 1949806) (lf 1482805)) (node (lf 179225630408775) (lf 3162439) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 2885787659) (lf 16711885001) (lf 9371900836136794882072) (lf 2885787659)) (node (lf 1035927981531660455) (lf 138554573144268) (lf 9298122895628379537484) (lf 1035927981531660455)) (node (lf 105015642841255) (lf 140204578824383) (lf 135249863294996) (lf 105015642841255)) (node (lf 14832738507) (lf 3424597) (lf 14832738507) (lf 14832738507))) (node (node (lf 5570224147) (lf 6241820701) (lf 7822257242551085383708) (lf 5570224147)) (node (lf 11611234445) (lf 132507124760752) (lf 93467883945996) (lf 11611234445)) (node (lf 16845889723) (lf 3178761) (lf 115462277578826) (lf 16845889723)) (node (lf 16174948559) (lf 3375485) (lf 16174948559) (lf 16174948559))) (node (node (lf 14429659287) (lf 14967038159) (lf 7527091336166825705524) (lf 14429659287)) (node (lf 11879702697) (lf 136355683926196) (lf 115458787917846) (lf 11879702697)) (node (lf 12819325103) (lf 3244331) (lf 12819325103) (lf 12819325103)) (node (lf 1744981) (lf 7379508356586416799760) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1368201) (lf 8191327264458147414166) (lf 7527091320773662916632) (lf 1368201)) (node (lf 990895282651824268) (lf 15503777959) (lf 9371909858729212428340) (lf 990895282651824268)) (node (lf 1482931) (lf 9372081034555501134042) (lf 115462009143366) (lf 1482931)) (node (lf 4899528713) (lf 3342663) (lf 4899528713) (lf 4899528713))) (node (node (lf 42333143965709) (lf 14832853203) (lf 9371927857734559154200) (lf 42333143965709)) (node (lf 12416524455) (lf 138554572898476) (lf 9371909876321398472788) (lf 12416524455)) (node (lf 3825655833) (lf 1148553160883421374) (lf 115458787917846) (lf 3825655833)) (node (lf 990906280989769868) (lf 3318163) (lf 990906280989769868) (lf 990906280989769868))) (node (node (lf 46731190542357) (lf 14832853205) (lf 9298077833243826683932) (lf 46731190542357)) (node (lf 1450157) (lf 1990835) (lf 81373255860236) (lf 1450157)) (node (lf 4094074909) (lf 3408153) (lf 130855977467986) (lf 4094074909)) (node (lf 14027432081) (lf 3506557) (lf 14027432081) (lf 14027432081))) (node (node (lf 10330573028832560988180) (lf 17114587295) (lf 7822320306140008218676) (lf 10330573028832560988180)) (node (lf 16174686381) (lf 69826975031351) (lf 111062083518506) (lf 16174686381)) (node (lf 17114325175) (lf 3195187) (lf 17114325175) (lf 17114325175)) (node (lf 14564368595) (lf 6715317487938654404632) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 1630375) (lf 5973385289) (lf 9298059816646293913624) (lf 1630375)) (node (lf 1474728) (lf 1925291) (lf 7822320309438543102010) (lf 1474728)) (node (lf 1548469) (lf 208915598639164) (lf 135254024044626) (lf 1548469)) (node (lf 120410416455883) (lf 3391821) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 1187857) (lf 138003407855819) (lf 7379508363183486566428) (lf 1187857)) (node (lf 1342104577880981547) (lf 132507191861423) (lf 9372081016405773746266) (lf 1342104577880981547)) (node (lf 12416622761) (lf 3260675) (lf 108863060230186) (lf 12416622761)) (node (lf 114912858300615) (lf 3285391) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 116560313385109) (lf 14832803997) (lf 9298122869240100470812) (lf 116560313385109)) (node (lf 1417357) (lf 16846315699) (lf 111060070252556) (lf 1417357)) (node (lf 12685107373) (lf 3440925) (lf 9224281872839343685702) (lf 12685107373)) (node (lf 1522263958689046546) (lf 3408255) (lf 1522263958689046546) (lf 1522263958689046546))) (node (node (lf 14698143901) (lf 1810649) (lf 9371846808334429126708) (lf 14698143901)) (node (lf 32439284441139) (lf 9372063017957968363702) (lf 108863597101106) (lf 32439284441139)) (node (lf 499769) (lf 3326259) (lf 499769) (lf 499769)) (node (lf 14564368533) (lf 7895909108658213191704) (lf 14564368533) (lf 14564368533)))) (node (node (node (lf 9740205152083120300036) (lf 14564384921) (lf 9298077831044803428376) (lf 9740205152083120300036)) (node (lf 161631296618535) (lf 16980467917) (lf 9371900854828492554298) (lf 161631296618535)) (node (lf 34638307680295) (lf 14093884496544365527102) (lf 97866467393556) (lf 34638307680295)) (node (lf 1679437) (lf 3277139) (lf 1679437) (lf 1679437))) (node (node (lf 1543675923) (lf 9224371956933029675210) (lf 9297969746852769595420) (lf 1543675923)) (node (lf 128654538801323) (lf 8855513644349823500462) (lf 108860778528776) (lf 128654538801323)) (node (lf 16711622809) (lf 3350935) (lf 115460666966066) (lf 16711622809)) (node (lf 999913480378728646) (lf 3187075) (lf 999913480378728646) (lf 999913480378728646))) (node (node (lf 47830836387863) (lf 8523604055) (lf 7896017198347805163550) (lf 47830836387863)) (node (lf 131403519221927) (lf 16711852213) (lf 1212436) (lf 131403519221927)) (node (lf 8523341883) (lf 3260711) (lf 8523341883) (lf 8523341883)) (node (lf 119861130461395) (lf 7895891089861657165840) (lf 119861130461395) (lf 119861130461395))) (node (node (lf 119859250970780) (lf 1990887) (lf 9298077846437966217268) (lf 119859250970780)) (node (lf 102266796671155) (lf 9372058511608756486326) (lf 135251876560946) (lf 102266796671155)) (node (lf 1564849) (lf 3375425) (lf 1564849) (lf 1564849)) (node (lf 65427317907539) (lf 7895918115857467949080) (lf 65427317907539) (lf 65427317907539))))) (node (node (node (node (lf 1409359877) (lf 119311441748167) (lf 7896017195049270280216) (lf 1409359877)) (node (lf 1279072875734867980) (lf 16040911015) (lf 9371900851529957670964) (lf 1279072875734867980)) (node (lf 33538661834773) (lf 1702428837122097210) (lf 2015350) (lf 33538661834773)) (node (lf 179226167279687) (lf 3211591) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 5033271307) (lf 16711884953) (lf 8043744270026546003992) (lf 5033271307)) (node (lf 1384489) (lf 138554573144236) (lf 9298140910026889052236) (lf 1384489)) (node (lf 100617327796375) (lf 140204310388927) (lf 137448886583316) (lf 100617327796375)) (node (lf 13758980237) (lf 3539285) (lf 13758980237) (lf 13758980237))) (node (node (lf 5570453523) (lf 8389369933) (lf 7822320292945868685340) (lf 5570453523)) (node (lf 1417387) (lf 2023667) (lf 1146892) (lf 1417387)) (node (lf 16845856947) (lf 3211529) (lf 130855440597066) (lf 16845856947)) (node (lf 14027448465) (lf 3391869) (lf 14027448465) (lf 14027448465))) (node (node (lf 963870386419859607) (lf 17114587351) (lf 7822239241346715402292) (lf 963870386419859607)) (node (lf 16174686383) (lf 138554707181748) (lf 1359910) (lf 16174686383)) (node (lf 12819325087) (lf 3260715) (lf 12819325087) (lf 12819325087)) (node (lf 1531274456747122770) (lf 9298059812248247402512) (lf 1531274456747122770) (lf 1531274456747122770)))) (node (node (node (lf 1630345) (lf 1777753) (lf 7822239225953552613400) (lf 1630345)) (node (lf 122058542669974) (lf 1958123) (lf 9371927873127721943092) (lf 122058542669974)) (node (lf 12416622741) (lf 9372081034555501134010) (lf 137452242026566) (lf 12416622741)) (node (lf 1663051) (lf 3195211) (lf 1663051) (lf 1663051))) (node (node (lf 112160656195725) (lf 14832853195) (lf 7895918118056491204636) (lf 112160656195725)) (node (lf 11879653513) (lf 1957999) (lf 9372081013107238862932) (lf 11879653513)) (node (lf 3825639449) (lf 3162371) (lf 130851950936086) (lf 3825639449)) (node (lf 1695823) (lf 3375457) (lf 1695823) (lf 1695823))) (node (node (lf 46732801155093) (lf 14832853197) (lf 7896161312436369653788) (lf 46732801155093)) (node (lf 11879686285) (lf 16846348531) (lf 91268860657676) (lf 11879686285)) (node (lf 8389107765) (lf 3424537) (lf 135254024044626) (lf 8389107765)) (node (lf 14027399313) (lf 3539325) (lf 14027399313) (lf 14027399313))) (node (node (lf 10330573028832560988168) (lf 778321) (lf 7896107282434980642868) (lf 10330573028832560988168)) (node (lf 11879653521) (lf 1684415537855774774) (lf 115460130095146) (lf 11879653521)) (node (lf 17114325167) (lf 3227955) (lf 17114325167) (lf 17114325167)) (node (lf 119311307530389) (lf 7379400274593406222360) (lf 119311307530389) (lf 119311307530389)))) (node (node (node (lf 1122313) (lf 5973385241) (lf 7822338305145354944536) (lf 1122313)) (node (lf 1474732) (lf 16846282987) (lf 7822338323837052616762) (lf 1474732)) (node (lf 1482901) (lf 2072827) (lf 137453047332946) (lf 1482901)) (node (lf 128656686547147) (lf 3539277) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 44531361882121) (lf 14698569931) (lf 7527082315773431414812) (lf 44531361882121)) (node (lf 1342097980676988938) (lf 140203773452495) (lf 5460866824533992112136) (lf 1342097980676988938)) (node (lf 16711622837) (lf 3293443) (lf 111062083518506) (lf 16711622837)) (node (lf 122609439695047) (lf 3211639) (lf 122609439695047) (lf 122609439695047))) (node (node (lf 116560313417877) (lf 6376087639) (lf 9372080982320913285148) (lf 116560313417877)) (node (lf 1433647) (lf 16309182643) (lf 130851279847436) (lf 1433647)) (node (lf 12685058221) (lf 3490077) (lf 9224317901636362715206) (lf 12685058221)) (node (lf 1522266157712302098) (lf 3441023) (lf 1522266157712302098) (lf 1522266157712302098))) (node (node (lf 14698373277) (lf 1777873) (lf 7822338320538517733428) (lf 14698373277)) (node (lf 1378131176279400466) (lf 9372063017957968232630) (lf 111062620389426) (lf 1378131176279400466)) (node (lf 1441185969646010416) (lf 3391797) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 14832803989) (lf 9297861658262689251352) (lf 14832803989) (lf 14832803989)))) (node (node (node (lf 9740205152083657170948) (lf 14564368585) (lf 9371864807339775852568) (lf 9740205152083657170948)) (node (lf 161631833489447) (lf 16980517069) (lf 9298113886230101524552) (lf 161631833489447)) (node (lf 30239992635415) (lf 14093884494345342271550) (lf 111060607123476) (lf 30239992635415)) (node (lf 1495245659191222346) (lf 3293523) (lf 1495245659191222346) (lf 1495245659191222346))) (node (node (lf 3422724115) (lf 6241869909) (lf 9371756723147742019612) (lf 3422724115)) (node (lf 128655344107691) (lf 9372022478413690945710) (lf 111059801817096) (lf 128655344107691)) (node (lf 1531963) (lf 3449251) (lf 130855172161606) (lf 1531963)) (node (lf 5436448841) (lf 3219847) (lf 5436448841) (lf 5436448841))) (node (node (lf 47832447000599) (lf 8523603999) (lf 7896107270340352737310) (lf 47832447000599)) (node (lf 131404458746023) (lf 16980287669) (lf 111060607123476) (lf 131404458746023)) (node (lf 4228309039) (lf 3309863) (lf 4228309039) (lf 4228309039)) (node (lf 133055269994707) (lf 9371630615761105649680) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 14631256220) (lf 1990891) (lf 9371864822732938641460) (lf 14631256220)) (node (lf 133053122248883) (lf 16712130745) (lf 1622086) (lf 133053122248883)) (node (lf 104466222612656) (lf 3408193) (lf 104466222612656) (lf 104466222612656)) (node (lf 65426781003847) (lf 7527055291976643887128) (lf 65426781003847) (lf 65426781003847))))) (node (node (node (node (lf 1409392645) (lf 135804116164807) (lf 9297969744653746339864) (lf 1409392645)) (node (lf 10478164998020038557708) (lf 16577781959) (lf 8043744285419708792884) (lf 10478164998020038557708)) (node (lf 1387141674337476628) (lf 1702429936633724986) (lf 2048122) (lf 1387141674337476628)) (node (lf 179226167328839) (lf 3260743) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 5033517067) (lf 1794139) (lf 9298122867041077215256) (lf 5033517067)) (node (lf 2751782921) (lf 131957100478636) (lf 9372081008709192351820) (lf 2751782921)) (node (lf 135802505322663) (lf 1148555360443678942) (lf 7748524305053594992660) (lf 135802505322663)) (node (lf 14027432077) (lf 3424599) (lf 14027432077) (lf 14027432077))) (node (node (lf 1220629) (lf 6241755165) (lf 9298059818845317169180) (lf 1220629)) (node (lf 11611234445) (lf 2056435) (lf 108861046964236) (lf 11611234445)) (node (lf 4094124085) (lf 3326217) (lf 135253487173706) (lf 4094124085)) (node (lf 14027432137) (lf 3416479) (lf 14027432137) (lf 14027432137))) (node (node (lf 13745439023113) (lf 17114587343) (lf 7896026217641687826484) (lf 13745439023113)) (node (lf 11879686313) (lf 138555109834932) (lf 1392682) (lf 11879686313)) (node (lf 17114325179) (lf 3309867) (lf 17114325179) (lf 17114325179)) (node (lf 12544200349672429731860) (lf 9298113855443775946768) (lf 12544200349672429731860) (lf 12544200349672429731860)))) (node (node (node (lf 1368215) (lf 5973401685) (lf 7822257240352062128152) (lf 1368215)) (node (lf 12148121769) (lf 2056427) (lf 9372080995515052818484) (lf 12148121769)) (node (lf 1515701) (lf 9298289549712696230074) (lf 137452510462026) (lf 1515701)) (node (lf 1486237360156401674) (lf 3244363) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 112161729937549) (lf 14967070931) (lf 6715425576528734748700) (lf 112161729937549)) (node (lf 12416524425) (lf 140203907735783) (lf 9298140915524447191126) (lf 12416524425)) (node (lf 12416639157) (lf 3195139) (lf 135249997512726) (lf 12416639157)) (node (lf 61028197556295) (lf 3408225) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 46732801187861) (lf 14832853149) (lf 9298113862040845713436) (lf 46732801187861)) (node (lf 12684992653) (lf 16577880275) (lf 93467883945996) (lf 12684992653)) (node (lf 8389107741) (lf 3522841) (lf 137454926381166) (lf 8389107741)) (node (lf 16174948497) (lf 3359103) (lf 16174948497) (lf 16174948497))) (node (node (lf 10330573028832560971784) (lf 1585318752055656528) (lf 8043681235024925491252) (lf 10330573028832560971784)) (node (lf 16174686377) (lf 140204444672231) (lf 130853293113386) (lf 16174686377)) (node (lf 17114325151) (lf 3277107) (lf 17114325151) (lf 17114325151)) (node (lf 14832804051) (lf 7526974227183351070744) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 40133852274697) (lf 14564384981) (lf 7896125281440327368728) (lf 40133852274697)) (node (lf 1368103) (lf 16040943819) (lf 7896161328929044070458) (lf 1368103)) (node (lf 1499191) (lf 2089087) (lf 137455463252086) (lf 1499191)) (node (lf 128657491853515) (lf 3539279) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 114361021636748) (lf 16846119123) (lf 7822230220953321111580) (lf 114361021636748)) (node (lf 1342104577746755594) (lf 9372026984762366017742) (lf 76974940848136) (lf 1342104577746755594)) (node (lf 12416524441) (lf 3318163) (lf 115460130095146) (lf 12416524441)) (node (lf 131405532717255) (lf 3252619) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 954862087519273109) (lf 8523604059) (lf 6715425577628246376478) (lf 954862087519273109)) (node (lf 26941189349415) (lf 16712098005) (lf 135249326424076) (lf 26941189349415)) (node (lf 12684992669) (lf 3522845) (lf 12684992669) (lf 12684992669)) (node (lf 1522266157846519826) (lf 3539327) (lf 1522266157846519826) (lf 1522266157846519826))) (node (node (lf 12483543196) (lf 122060556402896) (lf 7896125296833490157620) (lf 12483543196)) (node (lf 1378133375302656018) (lf 9150697582724241866934) (lf 115460666966066) (lf 1378133375302656018)) (node (lf 1564861) (lf 3424565) (lf 1564861) (lf 1564861)) (node (lf 990910679573217428) (lf 9371648634557661675544) (lf 990910679573217428) (lf 990910679573217428)))) (node (node (node (lf 11342585993) (lf 16711885013) (lf 7896161310237346398232) (lf 11342585993)) (node (lf 12282306727) (lf 16980517037) (lf 9372081006510169096264) (lf 12282306727)) (node (lf 65424633258023) (lf 140204578889967) (lf 115458653700116) (lf 65424633258023)) (node (lf 12249052440094493458444) (lf 3342675) (lf 12249052440094493458444) (lf 12249052440094493458444))) (node (node (lf 5570207763) (lf 6241820749) (lf 7822239228152575868956) (lf 5570207763)) (node (lf 1417261) (lf 16175194321) (lf 81372987424776) (lf 1417261)) (node (lf 67623924949035) (lf 3514795) (lf 135253218738246) (lf 67623924949035)) (node (lf 5436448785) (lf 3277179) (lf 5436448785) (lf 5436448785))) (node (node (lf 47832447049751) (lf 14967070935) (lf 7896125284738862252062) (lf 47832447049751)) (node (lf 3288719405) (lf 138555110080724) (lf 1228822) (lf 3288719405)) (node (lf 8523341879) (lf 3326247) (lf 8523341879) (lf 8523341879)) (node (lf 133055538430163) (lf 7379400270195359711248) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 14631256222) (lf 16242262246) (lf 7822347327737772490804) (lf 14631256222)) (node (lf 133053390684339) (lf 136905708208312) (lf 1654858) (lf 133053390684339)) (node (lf 1630279) (lf 3522881) (lf 1630279) (lf 1630279)) (node (lf 47834326425623) (lf 6715425574329711493144) (lf 47834326425623) (lf 47834326425623))))))
set_option maxRecDepth 524288 in
private def p10397 : Prog := (q (q (ReplayFast.packedGroup 6 0xe2c1cf8162826f096c09b42b3800a119a14cc005056503a614c80e88b0f06dc0cc434f812a0d3c0484221858e0a3c110430b862a0c2a2b7c0c50711132608e858686db0c542b7436b858e13220ccc299033103ce06c80708167040c0798093014a0272038c071020603dc1b5836d06b20d8c059809a80e3024c04a80a5017e01c404d45a7852e169a2dac34106250d86069838881db03b401c41b3852206ca13cc27b062a0b44186827902f60d822d4c10b0b250a4e05f856a815f0b8405782928b0f164c2d7834f820602941a74583862a16a416844c9862a0b92149c21f05fd08b61498354836b008c26441b3836606d413b81a3045a065a0c8c02703210f5e0a283d6875f160c2c340b581b202d41d7809a8b530c2c2cfc1670655167608e83a68353069c0d444d9848e16a2233c18b00ce029c00e4457814e026a1d5c1ad07550fe626c80070a490f360a283cc869f0d3c04e4199847206621ccc39903a50bb609082ec843707fc1cc821a830b07fc0c24309842e07da0d4c1a904ed0aae15580f1005d07060cc81c10b3d017e18f830a80b7119c22b805b07fd016602f845b00b2101202fc05f00ba0fe2119c03d01ed086e021830883af092c1288196830f086c0294163830e165c0eb40e9846616740748198826307e417d40bd82c602f2097c131025d0df6013837c8103091c0404599825a166205dc0c50175167614c859c85f70b3417d435184920d42135c16f04d504ce0b381328b670b5407f45b18402061217cc12d05f116be06980908b5b092418945ab858a16822d4c1bf005609bc1a2819e8b4f0a041aa45a1850216421dec2cf040e07821d1c3a3040507060cb81c103310b4614782c7062a0c3a135c26b065102ee14980ba8553058404a82a9012503a60e082d101d20b441de85a103bd169614b81988af70a042bd459381a602522b6c077049e022a097c12f012513e606880cf819605f2064c0c9019e05f227ac2890ad90c260ff81d2834b0694069802e82a313e427981af09e904ce13083090651038e0b58328817b030c2c985a501c6025205dc0bd0176024404a813302a2169a071c15101c5169e0b180e381c605f2099c09502660242057c0af012516960618593026602522d1c09102aa024a1a4c22903ad0ace033801c80c30d2403042a98262054a134c26904d60af20a9c0e702a605f2072c1c305660394161427984f20aa415281c905850d261a4838a8b43085c2cfc26304ed16761198196866b047402083350139166e10c82fe8b330124108806a810300ac04040e9849a09440ef4031806200b407480388b2f089c0d6819881670ebc0594595814a024a2c9c0c30121162e05f858a8b0702942c14591851a09fa063c293018e02ea2c7c34104dd0d1e1a3838a8b1b0a440d281948b17008c05a4385870a060a2c3c0450b0d15ae2b580b68b1308dc1de40f98242010407c43af817e0eba2c3c11f01e9161601e851e8b07040c049458183fa06122bfc133016115862b2833286df02dc1b780f6878f089c0fc83bd85a207821dcc01109bd0ed60c58184875f029404843a7866e0dc407a414182820e9a02ac10f00a90e9e0a1817c824b0894029411182220252080c12502010e0605b80f706f702fc081809486f30ed4197413782be0dea010c13700410d5e1c0835686730de419c437386f20dca1a4c37906910d1e1bc834687470ee41d3439387720e8a1a2c3c707250cb61de834484df0ebc1374001865a000219cc33900010cbe197800086b705341ad437f81f20dbc05b417582ea0e041bf436f8ac20dba2bec2c904fd15ee167827e8af30a4c06380bc86670ccc0004331866200022b1c0a701390efe11a819887670ecc1df43c58ac6064219ac001066a0d721ddc187070b00041c283bd065d0ed61de8578875707e40c3437d875602da1b0c261065501c61b080b28043008403840f1839e03c401c4351829e0c42094c28d0579037e0a680df02520d441adc24106250cfe124814f067d0d56162827e86a30d041be42b785060ada19ec33d074607a21a6c3b906990cfe18983cb067e0d5404142ed85da0dac1de83b4869f0d6c2b280f486970d441e3834a86830f1c1e2414586820d3a080c2d3028a04021cdc00303ae0d0e000839b07660cca12ac3bb0685057611481d4825305740948174810f095404343a184de0e840f443ad84de0c742b983ac87a301d40b843cf879e0f441e14579870a061217cc37d02e90bd617a827b05f115de09f80f884ab09bc1a883c7075d079e11e8255041e074413781e707430ebc1e383a087630cfc1d8826e8aeb09c40dd437b82520bac0ba831d06f615ce1e883ce86eb0f1c1ba457184460bfa2b7c28f05510d4e083835306ef0ee41bb456d859a09fa110c28b04fd043608680558156024a028c051044201522b0c3b306c9088611080708abf096c18e42fb863e0a0417d43ab8abe15821c4c11501290da61d5838886770cec1b4456b86ce0cde0008335866e0cd21c6c38d03050d7e19d835e876f075c1ccc187070a0ef41cc438f876e0e3a2b4c11f01f10e761d5839c8acf0ecc1cd456587660dba2b1c001071e0edc1984561804e063a2abc0270aad157e1b3839187560e421c6c55b071915761b380b88ab70ef41c24363876e0d8a1b0c36106b30ef41ac4559835e061a2abc1af0321) (q (ReplayFast.packedGroup 6 0x108c210841107e2107c20a840f0606096c0de8350805303bc150824305860ab401c81470096128424e84ad089e12a40de825b0092021c014802b006e0f9a025c14706260f0c2b9804b0956113418180490a49012e025845102b60c0c12d831a8097012419f40398486110c24d8495092e1264249814b04b60c4c0de83410421005e02782e50272054c0ac816502ce0b1417f82730b360ab401c804b00d6090c1f980170846104420f83d70829013e09c82d7043e168417f404b890611d422c846b090a091412e830a807304e42df815302ce0ba417f859b04e6087c03582430072012c00b8481090a0bac232404b8846107c175840c807310fc22682eb08a1005e096814b0092016200ac0ef05420b0c146813905b2078c172836b058a0b2409d82ff0b3609cc138801500d6015c121803902a6059c0b285bf002e012c036814b009e04b402cc3530105012e032805900ba012c28c405d880a102417583fe802f0f841ec82eb002d00e601c805d03c6090c027814b03d214cc1d2406d809e0d2c10a8427074207ec28f405d83c6090c02e8403080e100420285ad037a0f241e583b1072607ec0f2405d83c6015c025805d067e123c13580e300ca016428c405d8096092423d84710912096c109403983c6090c1f0803901c60f6412d805d086a10ec21983e9086206f40a485b50421017602e804d00da112c109844680db0134096835b029a0f241bb810680bb078c12183ef07da0fd40de858f06b500e61f0801705d60f64018c2b104d6065411d807a802f0fac2208317085d005609c801502b213e200ac13905b2078c17282c505fe09c4139859b02760b241b5805d0b7e03bc15081e305860a34156806f0476065415884f9047606340f1817702d201b40f180570486148c00a8039006201f41ec8017063a0f4c1a0834500ea01341ad83f480eb10d40ce8432802b078c121801500ea01f6027804b04d901d60f1824307b20f8412d8137063a0f541a683e5037a10d402683ee80df01bc0b4817d02ae01f2037c07b00d7014c0ab806a80bb04e416c80ef03c60b9416282ff04e209cc2cd813b059209ec1b582a105860a3402e8329056209ac0b38177032a08ec03d806d80a601ae2c9808a80bb09c413980ef0542078c161828d055a017411d818d032a0394036805700de148c12183df01c201ac025807480d708fc0df802b033e0e541ab80850102013c0354075847e0f740a283da80df007c078406d82ae01d4039817102f901761568247002a08f4036806f00ba079c0af824080bb05cc02e825706b60f3c18e4173848205cc0e8848a848310a40e8c1d10a9901be11e806d048201bc2158317091901be02e835b07860f242b9834d063a01bc1804241847a079c259423d847a090411f84a48603096c212405d80ba09b61f1840480bb0c0413681bd063a11b4230846f07aa074402e83a2860304dc1d68257090d079e0f3831d07aa0d34180806f075a06f42384301884e085409b41e784ae096c257415f891e127c0f384b080db01b423e841d02e6129a036c06d08f6128c20d849102be01ba036c06d08f210640b9c06f079a0d6a036c25706020c741e983d506820d34188835b02e611dc201846300ba01b21f9c449089a11441eb844487cb0fb4037843287c7100c20083d70811091e14680b1002613e406e8129032e15d20a2c25b026e13640de814506960f92070c0e1048d05160de814487bf0f641ef83e18872114c18b83f287bf096c09b831d07a60d041ef824706b610d21efc1bd037e0f7a1ecc3f7087a0c5c22a419d837a0672035c43b08e201ac244414588e60f8c0df813680d706f40ce8137072a1024234814500d50d2e027833e826f096c1d640e1829e092420e841708160ff41ec840301c204da124c04b067d091e23d841b0946112c248805d0695090e12382490482090c2254249848e112412484a0848f08fc1228247089d085620d81bd0825005e12d825d07f6116c22f83e1085a117400b84b480df08540374213837a08fc10942d985b20a7c04a406b809601aa1ebc25b061706f41d6415f87ae057c2af41e7837a01340f342e3858e0a3c18542a781a6069c1b6427d84fa0b8a0e9c1fd03a5072e0e582a682f705ec25f8003099505ee0038005096d048e0bd8123016115d613a8574825709d413981aa80d704ac02e806a869701240a585990696020a295c11f0ac5023602280410a5501e603c808d00f9071604481c4810b09240a7808482db05b419445bf82c2054a2dec261047512d60158049096916ee09c817c8b730b240f881dc8b5b053c2d643518492163c1a8421384260e82299c35701050cf62a0813f0a6502360b2808c862f0d6c0268241060f0cf41e4406f825a01ba176c0b101ce0e2207cc2ed01f102e618380b9062e0354094406f809a01ba137c39703610846108826e8b3b0a3c27a4561852e06522aec3370ab9006e2ce801a81ef158407b45b7850a16422cec32d065d017e166805e8b2b01042ce446785fe166c10f81dc85ab02b40484209841216220f7c1ef03bd016e06c809a80b3016402d42cb81de0242085c1d708cd03f616a80fc81ff0b2c08580fd055203fa0efc2c903bd071601681c50061119e10b81c080bf0a5402f422583160e12092c12505c504ee112813b05fd0e2e08a8092866b040c2ca833482c7) (ReplayFast.packedGroup 6 0xd4038826f06720e7c09f807101ee0ea4026815d0405015619b835d06720f0402a805900c60cf42a084570ac608a407b80570ad501c619b8371027e15dc038855c8113000c0118339073e00e428f851d0a4a0d240788181007501c607b811b0232035c082817480c700e408e833700aa0164073854080b304b42a94055825a1552029c12b0249012e01e833706e204fc119804786f615aa020c291011100ee011832f065a0cdc1b8813f0aee03dc2ae856b0236046406b80990182041c00e837505f100e601c80e109e20d842b78039009602042738507027e010402384de8043011c0f8811507160b2401d802100a501060208054808f07c408a85b900c6014a01cc0bb01fe00e428040438086140a01cc04709ce13c40258045012e141c09f807100b2010c14b85a709fa00e4282404781fe0e240698501029e03542738389017e011c2788229004e04fc02280b706de0df41b38365073a0ecc08f8349060a08fc107814d060e0c4a0a7c04b0a0d03562a18535071202fc02584d30a72152406a8023027e011402a80090a51035626985390a921304011813f008a000c2b540d183c6047a065c05509bd02be01380c306d20e4406a409583fa13ea040c4e700461312025c09701020b3414783890716045418a80cb01a20b8417e80950642012a040c2c70716045418a804905c202bc0404137828604da08fc04503a900e60228039010902d619d835f004602d2077c0ef016103d608f8569016603d2035c28100d60bd20a5c2290aad04de09b84ea829304fc0794019800a00620a2c2270289051e29d803f0a3500960558024828b0b441b6813d052501d61638239033205142ce8074828b0a1414b827e810f14040438504811308d4164808903bd050e01381b4804b1674012411d807a0114293410b8082011429840f9843e0bc206fc1af01e100b6100802c8113042c0f0407985220d52030c18b06f1015e06f830480ab04740a1403986e60d7c1d7802a805b0c6407c4011802208d401682c903c100b6008820500ad00962c4823700c1004627f80ff001a0154012808b02760b3c10381dd03da0ef40088089045e01e40a281c5005a073401c4145859e081c0ee81ed0351050e1bf80bf069d015600884df001a01520a0c4c500f7001c26d4055804a0154272813b00f613c209dc4c5000612e202ac02501160a2c02a4133823e0d3a012c01109be03fc01240c386ba0d9c05a4025828213c4099813b004a04d408e84c501860d3a0a0c04109e104ee09984f102730cd42ca4137804a009c2614135804e139a02ac2c90afa07c402a811508ce09f205cc1ad017104ce00984e4825b0dc41b3813f0701031e12580c6817b099c05e407984ee08ac0ed825300f1019e11581ee8033019c00c412584a207da091c1fd03fe14ba075c0eb030904262b6807e80c30b4403082e28207000c112409b8502026a07ec1e303a503c611483c481ab06bc2ac83c70321026e1ac855b063e0a5404e809b022e035417d83ab057903ae1a3829881cf009c1a1815c81cb000c19c40e3823e0e9c19b810306ba024c052802a81c3042407e82a90b6503660e18014818f0764184406d84be01b205ec2b1064d02ae14280aa80eb0b8c133807480af015c14881b30329015e14881a30342015c0e040ab85921642021c0430176139a021c1b70b1a010a045c4db000a12e2021c1b70b4a06dc1418297017a004c126800d008606240e38231011609dc2d5822301560b04150829d05ce15fc048404383f2089c06384c50046010a066c4cd014e12da021c00d077212e4021839a8157161c0db8283052e0aec15b80ab02d9031e2808297036e0efa05ec1b70ac102ae0db82610b4902a605480ab02f9025607385ba8117075c10e8276810f0114042c1fd02c501de135807700fe093c2de4083814e016a02cc05909c900ee0f98124806300ec018408182720bb203ac28f00e901f60bc812280f701042644075858e160a037c2f704ca0bca036c21904ed01ae1318265057901960e781ca80b30164281405d842e061a02cc0d909cd01261b5804900ba0b1c18a82df026a055402c406184ca167a02ec315051e0a8c1b582c705be04d402e82ff00c206640324061862a01741b582c705be04d417f828f05460184187819300cb0124069812a80c30184163831505be0dac09a805d05fe09c40b3832b056a1642030c2c7062a0b7c1b5813500ba0bfc14782a305c60c5414782c7061a0dac02482df026a08e40a080cd0255017618a828f06d601240aa82c705be04d402e817d0642050c186405d8196012202cc28f062a0b1c075814102fa0c341918321058609d417f4057849a097c13b404f8646012e0a0830c80930a3c163827f051e0c5416382df00960c3c18682ef0091012e1b6836b058e0c5416f828f054a04d402582c10281012e0e482cb058501261478315054a04cc157827880730a1c1038188803f16bc00f81a4806f15e405e80c680630804033818b00c216c2015c11f013900a616785a0802f07f41db4015812a03bc1618139002e005410685ab05fd005e09c85ab0ae1005607782a1058604e416c8015009e0b941b582c505920bfc2cd827304e204ec035801700ae090c014848308ea11ac2408437029e0c4c0de83cb0762096c12c8485056211fa014c0ef05420b0c14680310052))) (q (q (ReplayFast.packedGroup 5 0x3c00882c9008202ec01280210116008c0ee81f9006200e409b85af01a600bc0528033000a00341c18255026a137425e801909c100e6197855b001a1434279801d09d100c616481dd03f2077c11380110002139402080bb0042022c0338023033600c40d3813706620cbc1c7855b031e00342844031859206ac03685af05be028414d857c805312e426d84df024200c2011c021005200ea001c0230006007201bc18b01d5001600284e8804b0094013c00109c9002616985b6800f02a427c8110800b009c2844001800a007c0004005800a00e426d40058002034c023803d026600142a38001000a00dc29a8001000a011c01e8097000e16ac2a481490011001e0038042808f03fc002853880131514002c001000a025c0218001000a025c003c295058e0c542c985af0012044c08780ad009e001a021c28f062a164c2d780d300860a9408780ee80870a3c18a85af01a60a9c15280ad0585002614a83150b2616bc06982a5021e0b040584005800200dc27380050076141c013803d027e00240654005807600f409a84b9000a00d601a84e6800300ec07f80bb000100ee07f84f0803f007c0d285af01a60a4403280ec801b0ed425c400782fa032416a400189ce000400684fd007200ec0148043098a008c0268039000e148402380f3016a147c09e839f05a2012411380d0809b0cdc06185028087131401d84fd007200a403d802306660cc419b832f003615941b1835d016603d41d3804301361412023c0390a4203a4057851c8087029404c858b012100ee26280390052008c01c803b07f200d201dc0230072050400e4035803a141a000c001097100ae19b836706720f0409f8229017203c2000c001005600e400881470072004402285848057000427884e7007205ec015803902f6050c09c83b880571314011802b0085000600084f080570cdc1ae8082800300e40008029010200d42688039099e05ec04b833706ba033404e805b0056018408b84d50262135a01ac4e7007205ec02481e3062a0a3c163802301ca0cdc1cf813901c6030c2828047006a00ec2a5853d023e165c08140478af60824296403b8092078c18a82c700a6011c01a803b0a95011e02481e30a9a00ee0a2811e806b0a0402f831f0496031c07c81f6800313142738039000200a601e84da8003008c0018001066e0d742958083003a153c0148550803b04fc00dc04701ed00060018023066e0d74000818d003a029c08180610106062c12c801b006a06c4283839700e200ea00ec52b010614fc2d3853c8003000c011833706ba000412a80550112029c08180610a560acc041818b00360074034850704b2) (ReplayFast.packedGroup 4 0xe003838b050a0a342be828500160e24069808f018a0374007801300120a34006801105720aec0b3816b02de06b407d807f00ee089c001808d09e1000e00184f709e6005c27d40038276000c0408339010d000e25d850d098e000c27440118026003c1c4808f050a002c069813b018a037400482bf053e0054008807d02d604a40d68019026e006c28584f30a1a1424274810b0055006e09d84f1011a0e140c584b8803306e417381f303ea09da008c3890542004c007808f001a0024146801102ce02f40ca807680230a1406e8389011e043400780d30016014415082bf0026003409d80c5051a04a40d68011032e04dc0dd826902e203fc09e84fd09e202341dd801b024614da008c07307a1003606e828d050a049c19281290572036403582f500ba082a003c10d09f2001c0484009804a1404110800909e2004427e800b008a00342824011851a13d2006c4b9031616041c380490ace03f2002c4fd0b3a14042828503000a01d427f40058092078c0fe81af0436137c08084f1008a0e62000c0410592000427285b7017600840458023000a12e400884fd065e156c00880250316060c01a8150800b00340f5800109ca003c00882c9008202ec0108137000a16bc2c980d3013e028416e82db055606a403784f100521412006c00109ca)) (q (ReplayFast.packedGroup 3 0x8b400580030a0e140c27384b909fe062c0d7838d0295001e05d817f000600140058007001a007c1b085a909b6022c004851509ee012c276400982fe00fc004809500710036001800b02fe001400380ff09e20034148800f0276011419c84e7003a021428b400f800605fc00280ff09e2144428a84ed0a2604fc016800f09c5003609d850100130114004850f003a13aa004c507008a007406f84ee800f020400f813509fd000e00984fd0156002c0018007014a12e426d8501006e003c26f4007800e0a1400480a301b6168c049810f02f9002600385a3012204bc06740078b5e000c142817701ba028c0b481610211) (ReplayFast.packedGroup 0 0x1380130006002c07f8000800713f40bf8003000a1404003828900f2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10397 : (runProg 5 (evenMask 217) (s10397,get4 s10397 0) p10397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h7 h34 h50 h66 h67 h71 h77 h98 h116
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u16 := (R (R (R (R Z6129 u7 7) u34 34) u71 71) u98 98)
  have u80 := (R (R (R (R Z6130 u7 7) u34 34) u71 71) u98 98)
  have u64 := (R (R (R (R Z6131 u7 7) u34 34) u71 71) u98 98)
  have u128 := (R (R (R (R Z6132 u7 7) u34 34) u71 71) u98 98)
  have u52 := (R (R (R (R (R Z7131 u7 7) u34 34) u71 71) u98 98) u116 116)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u82 := (R (R (R (R (R Z7085 u7 7) u18 18) u34 34) u71 71) u98 98)
  have u118 := (R (R (R (R (R Z7132 u7 7) u34 34) u54 54) u71 71) u98 98)
  have u122 := (R (R (R (R (R Z7134 u7 7) u34 34) u58 58) u71 71) u98 98)
  have good : Claims4 f s10397 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z2209,Z4981,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R (R Z693 u13 13) u16 16),(R u113 Z2612 113),Z5632,(R (R Z693 u13 13) u16 16)⟩,⟨(R (R Z1306 u73 73) u81 81),Z3108,(R (R (R (R Z7130 u7 7) u34 34) u71 71) u98 98),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1770,Z3620,Z1770,Z1770⟩⟩,⟨⟨(R u67 Z175 67),(R u112 Z2281 112),Z5040,(R u67 Z175 67)⟩,⟨(R u67 Z972 67),(R u118 Z2776 118),Z5800,(R u67 Z972 67)⟩,⟨Z1376,Z3250,(R (R Z7253 u34 34) u98 98),Z1376⟩,⟨(R u118 Z1953 118),Z3708,(R u118 Z1953 118),(R u118 Z1953 118)⟩⟩,⟨⟨(R u1 Z420 1),(R u48 Z2360 48),Z5136,(R u1 Z420 1)⟩,⟨Z1103,(R u118 Z2870 118),(R (R Z6840 u34 34) u98 98),Z1103⟩,⟨(R u77 Z1502 77),Z3339,(R (R Z7740 u34 34) u98 98),(R u77 Z1502 77)⟩,⟨(R u112 Z2058 112),Z3872,(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨(R Z536 u3 3),(R u112 Z2430 112),Z5588,(R Z536 u3 3)⟩,⟨(R u32 Z1209 32),(R u122 (R Z2994 u114 114) 122),(R (R Z7060 u7 7) u71 71),(R u32 Z1209 32)⟩,⟨(R u96 Z1599 96),Z3519,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z4778,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z2231,Z4990,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u77 Z702 77),(R u113 Z2616 113),Z5641,(R u77 Z702 77)⟩,⟨(R u82 Z1341 82),Z3147,(R (R Z7137 u7 7) u71 71),(R u82 Z1341 82)⟩,⟨(R Z1812 u97 97),Z3649,(R Z1812 u97 97),(R Z1812 u97 97)⟩⟩,⟨⟨Z247,Z2312,Z5046,Z247⟩,⟨(R u82 Z1016 82),(R u118 (R Z2785 u114 114) 118),Z5841,(R u82 Z1016 82)⟩,⟨(R u32 Z1414 32),(R Z3260 u128 128),(R (R Z7354 u34 34) u98 98),(R u32 Z1414 32)⟩,⟨(R u118 Z1970 118),Z3724,(R u118 Z1970 118),(R u118 Z1970 118)⟩⟩,⟨⟨Z471,(R u48 Z2364 48),Z5158,Z471⟩,⟨(R u82 Z1133 82),(R u122 (R u113 Z2927 113) 122),(R (R Z6893 u7 7) u71 71),(R u82 Z1133 82)⟩,⟨(R u32 Z1523 32),Z3430,(R (R Z7747 u34 34) u98 98),(R u32 Z1523 32)⟩,⟨(R u112 Z2070 112),Z3876,(R u112 Z2070 112),(R u112 Z2070 112)⟩⟩,⟨⟨Z580,(R u112 Z2436 112),Z5597,Z580⟩,⟨(R u96 Z1241 96),Z2999,(R (R Z7109 u7 7) u71 71),(R u96 Z1241 96)⟩,⟨(R u96 Z1604 96),Z3525,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2162 u34 34) u58 58),Z4908,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u48 Z2249 48),Z5014,(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R u118 (R u113 Z2713 113) 118),Z5678,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1350 82),(R (R Z3182 u54 54) u64 64),(R (R Z7154 u7 7) u71 71),(R u82 Z1350 82)⟩,⟨(R (R Z1897 u33 33) u53 53),Z3668,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u77 Z2336 77),Z5116,(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1040 u116 116),Z2821,Z5862,(R Z1040 u116 116)⟩,⟨(R u96 Z1444 96),Z3321,Z7363,(R u96 Z1444 96)⟩,⟨(R Z2001 u7 7),Z3762,(R Z2001 u7 7),(R Z2001 u7 7)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u112 Z2385 112),Z5177,(R (R Z506 u66 66) u73 73)⟩,⟨(R u118 (R u82 Z1139 82) 118),(R u113 Z2936 113),(R (R Z6992 u34 34) u98 98),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R u96 Z1546 96),Z3452,(R (R Z7768 u34 34) u98 98),(R u96 Z1546 96)⟩,⟨Z2084,Z3881,Z2084,Z2084⟩⟩,⟨⟨(R Z616 u80 80),(R u112 Z2473 112),Z5615,(R Z616 u80 80)⟩,⟨(R u96 Z1247 96),Z3046,(R (R (R (R Z7118 u7 7) u34 34) u71 71) u98 98),(R u96 Z1247 96)⟩,⟨Z1624,Z3560,Z1624,Z1624⟩,⟨(R u122 Z2172 122),Z4914,(R u122 Z2172 122),(R u122 Z2172 122)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R u112 Z2274 112),Z5024,(R Z162 u3 3)⟩,⟨Z941,(R u113 Z2724 113),Z5736,Z941⟩,⟨Z1362,Z3222,(R (R Z7178 u34 34) u98 98),Z1362⟩,⟨(R (R Z1923 u69 69) u97 97),Z3699,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u77 Z2341 77),Z5121,(R (R Z404 u71 71) u80 80)⟩,⟨(R (R Z1068 u17 17) u53 53),Z2835,(R (R (R (R Z6738 u7 7) u34 34) u71 71) u98 98),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u96 Z1457 96),Z3327,(R (R Z7689 u34 34) u98 98),(R u96 Z1457 96)⟩,⟨Z2017,Z3861,Z2017,Z2017⟩⟩,⟨⟨Z518,(R u48 Z2406 48),Z5240,Z518⟩,⟨Z1161,(R u122 Z2985 122),(R (R Z7000 u34 34) u98 98),Z1161⟩,⟨Z1572,Z3500,Z1572,Z1572⟩,⟨Z2110,Z4742,Z2110,Z2110⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u113 Z2511 113),Z5620,(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R (R Z1280 u17 17) u57 57),Z3050,(R (R Z7124 u7 7) u71 71),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u96 Z1644 96),Z3613,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2189,Z4924,Z2189,Z2189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2212,Z4982,(R u1 Z36 1)⟩,⟨(R (R Z694 u13 13) u16 16),(R u113 Z2613 113),Z5636,(R (R Z694 u13 13) u16 16)⟩,⟨Z1307,Z3109,(R (R (R (R Z7133 u7 7) u34 34) u71 71) u98 98),Z1307⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3642,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u1 Z200 1),(R u112 Z2285 112),Z5041,(R u1 Z200 1)⟩,⟨(R Z984 u81 81),(R u118 (R Z2781 u114 114) 118),Z5805,(R Z984 u81 81)⟩,⟨Z1397,Z3252,(R (R Z7255 u34 34) u98 98),Z1397⟩,⟨(R u118 Z1958 118),Z3710,(R u118 Z1958 118),(R u118 Z1958 118)⟩⟩,⟨⟨(R u1 Z421 1),(R u48 Z2361 48),Z5141,(R u1 Z421 1)⟩,⟨(R u82 Z1127 82),(R (R Z2891 u116 116) u128 128),(R (R Z6889 u7 7) u71 71),(R u82 Z1127 82)⟩,⟨(R u77 Z1508 77),Z3351,(R (R Z7741 u34 34) u98 98),(R u77 Z1508 77)⟩,⟨(R u112 Z2064 112),Z3873,(R u112 Z2064 112),(R u112 Z2064 112)⟩⟩,⟨⟨(R u67 Z547 67),(R u112 Z2432 112),Z5589,(R u67 Z547 67)⟩,⟨(R u96 Z1232 96),(R u122 (R Z2996 u114 114) 122),(R (R Z7061 u7 7) u71 71),(R u96 Z1232 96)⟩,⟨(R u96 Z1600 96),Z3521,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2136,Z4828,Z2136,Z2136⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z2237,Z4993,(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z723 u80 80),(R u113 Z2617 113),Z5642,(R Z723 u80 80)⟩,⟨(R u122 (R u82 Z1342 82) 122),Z3152,(R (R Z7138 u7 7) u71 71),(R u122 (R u82 Z1342 82) 122)⟩,⟨(R u52 Z1828 52),Z3651,(R u52 Z1828 52),(R u52 Z1828 52)⟩⟩,⟨⟨Z262,(R u77 Z2328 77),Z5050,Z262⟩,⟨(R u82 Z1017 82),(R u118 (R Z2786 u114 114) 118),Z5842,(R u82 Z1017 82)⟩,⟨(R u32 Z1419 32),(R Z3262 u128 128),(R (R Z7355 u34 34) u98 98),(R u32 Z1419 32)⟩,⟨(R Z1972 u98 98),Z3756,(R Z1972 u98 98),(R Z1972 u98 98)⟩⟩,⟨⟨Z472,(R u112 Z2375 112),Z5163,Z472⟩,⟨(R u118 (R u82 Z1134 82) 118),(R u122 (R u113 Z2928 113) 122),(R (R Z6907 u34 34) u98 98),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u32 Z1531 32),Z3433,(R (R Z7750 u34 34) u98 98),(R u32 Z1531 32)⟩,⟨(R u112 Z2071 112),Z3878,(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨(R Z588 u16 16),(R u112 Z2437 112),Z5610,(R Z588 u16 16)⟩,⟨(R u96 Z1242 96),Z3018,(R (R Z7110 u7 7) u71 71),(R u96 Z1242 96)⟩,⟨(R u96 Z1605 96),Z3555,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u122 Z2165 122),Z4909,(R u122 Z2165 122),(R u122 Z2165 122)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u48 Z2253 48),Z5019,(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R u118 (R u113 Z2714 113) 118),Z5710,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u122 (R u82 Z1351 82) 122),(R (R (R Z3184 u54 54) u58 58) u64 64),(R (R Z7156 u7 7) u71 71),(R u122 (R u82 Z1351 82) 122)⟩,⟨Z1899,Z3672,Z1899,Z1899⟩⟩,⟨⟨Z353,Z2338,Z5117,Z353⟩,⟨(R (R Z1064 u17 17) u53 53),Z2823,Z5868,(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1450 96),Z3323,(R (R Z7643 u34 34) u98 98),(R u96 Z1450 96)⟩,⟨Z2004,Z3823,Z2004,Z2004⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u112 Z2387 112),Z5181,(R (R Z509 u66 66) u73 73)⟩,⟨(R u118 (R u82 Z1140 82) 118),(R u113 Z2937 113),(R (R Z6993 u34 34) u98 98),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R u96 Z1547 96),Z3454,Z7775,(R u96 Z1547 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z3882,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩⟩,⟨⟨(R u77 Z648 77),(R u112 Z2477 112),Z5616,(R u77 Z648 77)⟩,⟨Z1255,Z3047,(R (R Z7119 u7 7) u71 71),Z1255⟩,⟨(R u32 Z1632 32),Z3561,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u122 Z2178 122),Z4915,(R u122 Z2178 122),(R u122 Z2178 122)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u112 Z2275 112),Z5027,(R Z164 u3 3)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u118 Z2768 118),Z5737,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1371,(R Z3235 u64 64),(R (R Z7238 u34 34) u98 98),Z1371⟩,⟨Z1924,Z3703,Z1924,Z1924⟩⟩,⟨⟨(R u1 Z408 1),Z2342,Z5125,(R u1 Z408 1)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2836,(R (R Z6739 u7 7) u71 71),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u96 Z1458 96),Z3328,(R (R Z7690 u34 34) u98 98),(R u96 Z1458 96)⟩,⟨(R Z2025 u71 71),Z3866,(R Z2025 u71 71),(R Z2025 u71 71)⟩⟩,⟨⟨Z519,(R u48 Z2407 48),Z5241,Z519⟩,⟨Z1181,(R u122 Z2988 122),(R (R (R (R Z7043 u7 7) u34 34) u71 71) u98 98),Z1181⟩,⟨(R u32 Z1576 32),Z3503,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z4745,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R u113 Z2512 113),Z5623,(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1301 u73 73) u81 81),Z3051,(R (R Z7126 u7 7) u71 71),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u96 Z1645 96),Z3614,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2201,Z4931,Z2201,Z2201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2217,Z4985,(R u1 Z37 1)⟩,⟨(R (R Z695 u13 13) u16 16),(R u113 Z2614 113),Z5637,(R (R Z695 u13 13) u16 16)⟩,⟨Z1313,(R (R Z3130 u53 53) u57 57),(R (R (R (R Z7135 u7 7) u34 34) u71 71) u98 98),Z1313⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3644,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u1 Z201 1),(R u112 Z2287 112),Z5042,(R u1 Z201 1)⟩,⟨Z989,(R u118 (R Z2782 u114 114) 118),Z5809,Z989⟩,⟨Z1400,Z3255,(R (R Z7256 u34 34) u98 98),Z1400⟩,⟨(R u118 Z1960 118),Z3715,(R u118 Z1960 118),(R u118 Z1960 118)⟩⟩,⟨⟨(R u1 Z426 1),(R u48 Z2362 48),Z5150,(R u1 Z426 1)⟩,⟨(R u118 (R u82 Z1128 82) 118),(R u122 (R u113 Z2921 113) 122),(R (R (R (R Z6891 u7 7) u34 34) u71 71) u98 98),(R u118 (R u82 Z1128 82) 118)⟩,⟨(R u77 Z1511 77),Z3352,(R (R Z7744 u34 34) u98 98),(R u77 Z1511 77)⟩,⟨(R u112 Z2065 112),Z3874,(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩,⟨⟨(R Z561 u73 73),(R u112 Z2433 112),Z5591,(R Z561 u73 73)⟩,⟨(R u96 Z1236 96),(R u122 (R Z2997 u114 114) 122),(R (R (R (R Z7097 u7 7) u34 34) u71 71) u98 98),(R u96 Z1236 96)⟩,⟨(R u96 Z1601 96),Z3522,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2157 u34 34) u58 58),Z4866,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z2242,Z4995,(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R Z775 u71 71) u80 80),(R u118 (R u113 Z2708 113) 118),Z5646,(R (R Z775 u71 71) u80 80)⟩,⟨(R u82 Z1347 82),Z3153,(R (R Z7144 u7 7) u71 71),(R u82 Z1347 82)⟩,⟨Z1871,Z3663,Z1871,Z1871⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u77 Z2330 77),Z5067,(R (R Z295 u66 66) u69 69)⟩,⟨(R u82 Z1027 82),Z2787,Z5852,(R u82 Z1027 82)⟩,⟨(R u32 Z1425 32),Z3317,(R (R Z7358 u34 34) u98 98),(R u32 Z1425 32)⟩,⟨Z1977,Z3758,Z1977,Z1977⟩⟩,⟨⟨Z475,(R u112 Z2376 112),Z5172,Z475⟩,⟨(R u118 Z1137 118),(R u113 Z2930 113),(R (R Z6961 u34 34) u98 98),(R u118 Z1137 118)⟩,⟨(R u32 Z1532 32),Z3434,(R (R Z7752 u34 34) u98 98),(R u32 Z1532 32)⟩,⟨(R u112 Z2074 112),Z3879,(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R Z590 u16 16),(R u48 Z2458 48),Z5611,(R Z590 u16 16)⟩,⟨(R u96 Z1244 96),(R (R Z3025 u51 51) u57 57),(R (R Z7111 u7 7) u71 71),(R u96 Z1244 96)⟩,⟨(R u96 Z1607 96),Z3557,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2166,Z4911,Z2166,Z2166⟩⟩⟩,⟨⟨⟨Z141,(R u48 Z2255 48),Z5022,Z141⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R u113 Z2718 113),Z5718,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u122 (R u82 Z1353 82) 122),(R u122 (R u118 Z3189 118) 122),(R (R Z7157 u7 7) u71 71),(R u122 (R u82 Z1353 82) 122)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3679,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩⟩,⟨⟨Z366,(R u77 Z2339 77),Z5118,Z366⟩,⟨(R (R Z1065 u17 17) u53 53),Z2830,Z6714,(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1452 96),Z3325,(R (R Z7644 u34 34) u98 98),(R u96 Z1452 96)⟩,⟨Z2014,Z3852,Z2014,Z2014⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u48 Z2402 48),Z5192,(R (R Z510 u66 66) u73 73)⟩,⟨Z1148,(R u113 Z2939 113),(R (R Z6997 u34 34) u98 98),Z1148⟩,⟨(R u96 Z1556 96),Z3456,Z7781,(R u96 Z1556 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z3883,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩⟩,⟨⟨(R u77 Z654 77),(R u112 Z2481 112),Z5618,(R u77 Z654 77)⟩,⟨(R (R Z1278 u17 17) u57 57),Z3048,(R (R Z7120 u7 7) u71 71),(R (R Z1278 u17 17) u57 57)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3564,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u122 Z2181 122),Z4919,(R u122 Z2181 122),(R u122 Z2181 122)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),(R u112 Z2279 112),Z5028,(R Z165 u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u118 Z2774 118),Z5772,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1374,(R Z3236 u64 64),(R (R Z7249 u34 34) u98 98),Z1374⟩,⟨(R (R Z1945 u34 34) u54 54),Z3704,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩⟩,⟨⟨(R u1 Z414 1),(R u48 Z2349 48),Z5126,(R u1 Z414 1)⟩,⟨(R (R Z1093 u69 69) u81 81),Z2839,(R (R Z6740 u7 7) u71 71),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1466,Z3333,(R (R Z7737 u34 34) u98 98),Z1466⟩,⟨(R u48 Z2041 48),Z3868,(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩,⟨⟨Z522,(R u48 Z2411 48),Z5271,Z522⟩,⟨Z1192,(R u122 Z2991 122),(R (R Z7045 u7 7) u71 71),Z1192⟩,⟨(R u32 Z1577 32),Z3505,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z4750,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u113 Z2515 113),Z5624,(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R (R Z1304 u73 73) u81 81),(R u122 Z3082 122),(R (R (R (R Z7128 u7 7) u34 34) u71 71) u98 98),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3615,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2203,Z4970,Z2203,Z2203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2229,Z4989,(R u1 Z40 1)⟩,⟨(R Z697 u16 16),(R u113 Z2615 113),Z5638,(R Z697 u16 16)⟩,⟨(R (R Z1333 u18 18) u58 58),(R (R Z3131 u53 53) u57 57),(R (R (R (R Z7136 u7 7) u34 34) u71 71) u98 98),(R (R Z1333 u18 18) u58 58)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3647,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u1 Z213 1),Z2295,Z5045,(R u1 Z213 1)⟩,⟨(R u52 Z999 52),(R u118 (R Z2783 u114 114) 118),Z5816,(R u52 Z999 52)⟩,⟨Z1404,(R Z3258 u128 128),Z7258,Z1404⟩,⟨(R u118 Z1966 118),Z3719,(R u118 Z1966 118),(R u118 Z1966 118)⟩⟩,⟨⟨Z459,(R u48 Z2363 48),Z5155,Z459⟩,⟨(R u118 Z1131 118),(R u122 (R u113 Z2924 113) 122),(R (R Z6892 u7 7) u71 71),(R u118 Z1131 118)⟩,⟨(R u32 Z1520 32),Z3359,(R (R Z7746 u34 34) u98 98),(R u32 Z1520 32)⟩,⟨(R u112 Z2067 112),Z3875,(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨Z567,(R u112 Z2435 112),Z5592,Z567⟩,⟨(R u96 Z1238 96),(R u122 (R Z2998 u114 114) 122),(R (R (R (R Z7108 u7 7) u34 34) u71 71) u98 98),(R u96 Z1238 96)⟩,⟨(R u96 Z1602 96),Z3524,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2158 u34 34),Z4887,(R Z2158 u34 34),(R Z2158 u34 34)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u48 Z2243 48),Z5005,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u82 Z920 82),(R u118 (R u113 Z2712 113) 118),Z5652,(R u82 Z920 82)⟩,⟨(R u122 (R u82 Z1348 82) 122),Z3156,(R (R Z7151 u7 7) u71 71),(R u122 (R u82 Z1348 82) 122)⟩,⟨(R (R Z1896 u33 33) u53 53),Z3665,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u77 Z2334 77),Z5115,(R (R Z296 u66 66) u69 69)⟩,⟨(R u82 Z1029 82),Z2818,Z5855,(R u82 Z1029 82)⟩,⟨(R u96 Z1440 96),Z3319,(R (R Z7360 u34 34) u98 98),(R u96 Z1440 96)⟩,⟨Z1989,Z3759,Z1989,Z1989⟩⟩,⟨⟨Z478,(R u112 Z2378 112),Z5176,Z478⟩,⟨(R u82 Z1138 82),(R u113 Z2933 113),(R (R Z6972 u34 34) u98 98),(R u82 Z1138 82)⟩,⟨(R u32 Z1535 32),Z3439,(R (R Z7765 u34 34) u98 98),(R u32 Z1535 32)⟩,⟨(R u112 Z2076 112),Z3880,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R Z591 u16 16),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z5612,(R Z591 u16 16)⟩,⟨(R u96 Z1245 96),Z3030,(R (R Z7114 u7 7) u71 71),(R u96 Z1245 96)⟩,⟨(R u96 Z1608 96),Z3559,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u122 Z2168 122),Z4912,(R u122 Z2168 122),(R u122 Z2168 122)⟩⟩⟩,⟨⟨⟨Z159,(R u112 Z2269 112),Z5023,Z159⟩,⟨Z936,(R u113 Z2719 113),Z5732,Z936⟩,⟨Z1360,Z3211,(R (R Z7172 u7 7) u71 71),Z1360⟩,⟨(R (R Z1922 u69 69) u97 97),Z3688,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u77 Z2340 77),Z5120,(R (R Z403 u71 71) u80 80)⟩,⟨(R (R Z1067 u17 17) u53 53),Z2834,(R (R Z6721 u34 34) u98 98),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1456 96),Z3326,(R (R Z7645 u34 34) u98 98),(R u96 Z1456 96)⟩,⟨Z2015,Z3854,Z2015,Z2015⟩⟩,⟨⟨(R Z511 u66 66),(R u48 Z2404 48),Z5235,(R Z511 u66 66)⟩,⟨Z1149,(R u122 Z2975 122),(R (R Z6999 u34 34) u98 98),Z1149⟩,⟨(R u96 Z1559 96),Z3458,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z3886,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z5619,(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R (R Z1279 u17 17) u57 57),Z3049,(R (R Z7121 u7 7) u71 71),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u96 Z1643 96),Z3566,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2184 u98 98),Z4920,(R Z2184 u98 98),(R Z2184 u98 98)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u112 Z2280 112),Z5036,(R u67 Z173 67)⟩,⟨(R u67 Z970 67),(R u118 Z2775 118),Z5788,(R u67 Z970 67)⟩,⟨Z1375,Z3248,(R (R Z7250 u34 34) u98 98),Z1375⟩,⟨(R Z1948 u54 54),Z3706,(R Z1948 u54 54),(R Z1948 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),(R u48 Z2359 48),Z5131,(R u1 Z415 1)⟩,⟨Z1095,(R u118 Z2869 118),(R (R Z6754 u34 34) u98 98),Z1095⟩,⟨Z1484,Z3337,(R (R Z7739 u34 34) u98 98),Z1484⟩,⟨(R u48 Z2045 48),Z3870,(R u48 Z2045 48),(R u48 Z2045 48)⟩⟩,⟨⟨Z531,(R u112 Z2428 112),Z5279,Z531⟩,⟨(R u32 Z1203 32),(R u122 (R Z2993 u114 114) 122),(R (R (R (R Z7058 u7 7) u34 34) u71 71) u98 98),(R u32 Z1203 32)⟩,⟨(R u32 Z1579 32),Z3506,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z4758,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5625,(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R (R Z1305 u73 73) u81 81),(R (R Z3103 u116 116) u128 128),(R (R (R (R Z7129 u7 7) u34 34) u71 71) u98 98),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1765,Z3619,Z1765,Z1765⟩,⟨Z2204,Z4979,Z2204,Z2204⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10397 ok10397)
