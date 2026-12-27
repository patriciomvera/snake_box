import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s29977 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3473785) (lf 9224263834251578359834) (lf 1171593)) (node (lf 3288719401) (lf 9298140884738121613342) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 90163309215777) (lf 5436416017) (lf 5436416017)) (node (lf 1974511) (lf 1098955282677383180) (lf 1974511) (lf 1974511))) (node (node (lf 10671497359) (lf 8855220860888101011472) (lf 909818389160345638) (lf 10671497359)) (node (lf 12416639157) (lf 9298086850338686091310) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1157540566109143108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979451) (lf 7231862345302922264590) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738740763) (lf 6862999526919656341528) (lf 909834881834975282) (lf 50031738740763)) (node (lf 516145) (lf 9298239987019668127816) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 7231799291609604079624) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 747687700647411732) (lf 3178761) (lf 3178761))) (node (node (lf 12081004709) (lf 7822257242551085383708) (lf 12081004709) (lf 12081004709)) (node (lf 50033081294923) (lf 1157559254048997388) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023655) (lf 76969169551372) (lf 2023655) (lf 2023655)) (node (lf 3506497) (lf 891795194289405974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188972293469110281) (lf 3383707) (lf 8781397866791225835556) (lf 1188972293469110281)) (node (lf 16174686377) (lf 9371765736944066543656) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 891803990382395425) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528305913909) (lf 7748542315054057996300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072136) (lf 8855391997673941401616) (lf 9002893904764476096550) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 9372062977818008420398) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 945866983227408458) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034554964132026) (lf 9076545759876487626766) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 8855364980474223640600) (lf 1099009158747635762) (lf 51131384569883)) (node (lf 2105533) (lf 9298239993616737894484) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 8781388844198808289288) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 115454224187412) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174537) (lf 8043735265026314502172) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432139) (lf 1157555955648282638) (lf 14027432139) (lf 14027432139)) (node (lf 16712081577) (lf 9076473701182937939980) (lf 16712081577) (lf 16712081577)) (node (lf 3244363) (lf 7453376400973216923670) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221197) (lf 7895891089861657165840) (lf 945846087204618276) (lf 221197)) (node (lf 134702859460773) (lf 9298122875837170237480) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400518164) (lf 141300398063658) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135043461982617780) (lf 78068144308238) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1237015) (lf 8855139800492854706200) (lf 108856349179946) (lf 1237015)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 1157560360539963508) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728991) (lf 7305793436785970806798) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52231030431771) (lf 7822131141761518780444) (lf 8781560015069509140550) (lf 52231030431771)) (node (lf 13691846853) (lf 1157507576733286408) (lf 13691846853) (lf 13691846853)) (node (lf 778333) (lf 7453367386077380771848) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 1107996566926999572) (lf 3178789) (lf 3178789))) (node (node (lf 32438747504683) (lf 7895963155152276619294) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 1157516373765963798) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175161517) (lf 738667308058443788) (lf 16175161517) (lf 16175161517)) (node (lf 3359067) (lf 8781388854094412939290) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112711552868493) (lf 6420178585559972954128) (lf 8781559996377811468324) (lf 112711552868493)) (node (lf 135802505322647) (lf 8855256906177794457646) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 137447141097505) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 9224047654872394416142) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 13745439023113) (lf 7895963151853741735960) (lf 1098987168514752554) (lf 13745439023113)) (node (lf 4228309039) (lf 9372062982216054931510) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 9002641686692668473352) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9224281842053018107918) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 6862963500321660567580) (lf 270361) (lf 270361)) (node (lf 12101460473106039095304) (lf 141296639574028) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105565) (lf 6124958620587021942796) (lf 2105565) (lf 2105565)) (node (lf 3506479) (lf 7453223278585886048278) (lf 3506479) (lf 3506479))) (node (node (lf 12684992653) (lf 7527109338470707314718) (lf 12684992653) (lf 12684992653)) (node (lf 122609439694991) (lf 88521021145114) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826438094895) (lf 9002758782482003574796) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342703) (lf 1071941381091835930) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1237135) (lf 3219847) (lf 9076707896060143026202) (lf 1237135)) (node (lf 7583703085) (lf 9372080983420424912926) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 1157536165915082788) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 7453367388276404027404) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745353871) (lf 7896026197850478526480) (lf 1107976775717437478) (lf 11745353871)) (node (lf 12416622761) (lf 9371900848231422787630) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1157559257807093828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13946306041455445753914) (lf 8781388847497343172622) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 120409073901723) (lf 8043600154838469885976) (lf 1107993268392067122) (lf 120409073901723)) (node (lf 1056825) (lf 9371927886321861476428) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 6051225685288554807304) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 1071946878649925652) (lf 3326217) (lf 3326217))) (node (node (lf 161631833489447) (lf 9297996768450533867548) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486237360290627659) (lf 141296773791758) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911047) (lf 1098955282677137420) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 1098960780235456534) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152083657228297) (lf 3506559) (lf 90163309264932) (lf 9740205152083657228297)) (node (lf 168229171789875) (lf 8855337967672552390696) (lf 168229171789875) (lf 168229171789875)) (node (lf 1089990970954121427) (lf 1157540564095877158) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641320661) (lf 9224281840953506480140) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97316510998665) (lf 9298239956233342550032) (lf 7748524314949199642662) (lf 97316510998665)) (node (lf 138001528610971) (lf 8043618184630142189620) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 1126010968322555978) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619420) (lf 891790796242894862) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663781805736230924) (lf 9298239960631389061144) (lf 8781541999571487998020) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9372026971011221946454) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 7748380183268449107976) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 137447141097492) (lf 3408153) (lf 3408153))) (node (node (lf 97318121824421) (lf 8855419025868775440412) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 141297579147284) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549855912) (lf 693631311247785996) (lf 136355549855912) (lf 136355549855912)) (node (lf 3162451) (lf 9002920917566147346454) (lf 3162451) (lf 3162451)))) (node (node (node (lf 352271) (lf 5829873768000938803216) (lf 1125990074983792676) (lf 352271)) (node (lf 134152768102564) (lf 9372080988917983051816) (lf 134152768102564) (lf 134152768102564)) (node (lf 134705007206611) (lf 111055640805409) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 945833992576466958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47832447049751) (lf 6420178589958019465240) (lf 134148203626538) (lf 47832447049751)) (node (lf 12685107381) (lf 9150512902146787754038) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 5239505895649074839560) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 9002893891570336563214) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 86441664369572614550765582) (lf 9150296715071022415900) (lf 9003083073541012045894) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 1157533965012746248) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 7453376393276635529224) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 6051225692985136201750) (lf 3227943) (lf 3227943))) (node (node (lf 1342104577880981547) (lf 6862963501421172195358) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197523471) (lf 141297310908438) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980517037) (lf 7748371178268217606156) (lf 16980517037) (lf 16980517037)) (node (lf 3375457) (lf 747682203357724698) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112161729937549) (lf 7526983229984559317008) (lf 8781596025174830497828) (lf 112161729937549)) (node (lf 1107989974287310998) (lf 7600896323561772761134) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748167) (lf 141300532297778) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 693632411296284686) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107194376) (lf 7527046284777389129752) (lf 1071967769371164714) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 9298077849736501100602) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 6124958618387998687240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 891795194289242132) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 7822203199355556839452) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 747686058225090572) (lf 13490512069) (lf 13490512069)) (node (lf 1777825) (lf 7305550241306580729868) (lf 1777825) (lf 1777825)) (node (lf 3277107) (lf 9076536757075279380502) (lf 3277107) (lf 3277107))) (node (node (lf 61026184060967) (lf 9150422816960100646942) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 909815645750247450) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 882782497342308364) (lf 132507192090831) (lf 132507192090831)) (node (lf 3457393) (lf 882790193923768346) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1630359) (lf 3375485) (lf 9224470999834437779482) (lf 1630359)) (node (lf 11879702701) (lf 9297942731852075089960) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1157559255659610148) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 9076680866765797359628) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 909818389160411174) (lf 927837191354318991)) (node (lf 16711622825) (lf 9371909855430677545006) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 909835981346619425) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140459) (lf 747675606287958030) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119859250954395) (lf 7379535382582227583000) (lf 1098987168514752562) (lf 119859250954395)) (node (lf 1564861) (lf 7896161339924160348238) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 7305604282303086018568) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 891803990382395412) (lf 3457297) (lf 3457297))) (node (node (lf 12282306727) (lf 7896107269240841109532) (lf 12282306727) (lf 12282306727)) (node (lf 128656686547147) (lf 78068144414734) (lf 128656686547147) (lf 128656686547147)) (node (lf 15503777959) (lf 6124994649384040972300) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 909809593067388950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342651529) (lf 6346364587667236257808) (lf 945846087204552740) (lf 11342651529)) (node (lf 33538661834773) (lf 8855364989270316662824) (lf 33538661834773) (lf 33538661834773)) (node (lf 133055538446547) (lf 1107976778603741222) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028053) (lf 9224317869750525509644) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 6346382606463792283672) (lf 9224263840848648126502) (lf 7674638256168252833928)) (node (lf 1126004373065261210) (lf 7600896327959819272246) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 1157559258746617938) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498824769596) (lf 1098956382188945422) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 990879889489084556) (lf 6346391615862070296604) (lf 8781560013969997512772) (lf 990879889489084556)) (node (lf 1613893) (lf 9372063002007264231514) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 909801896485928968) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 1098986069003108372) (lf 3522841) (lf 3522841))) (node (node (lf 12416524455) (lf 9298239962830412316700) (lf 12416524455) (lf 12416524455)) (node (lf 14027432133) (lf 111061479538708) (lf 14027432133) (lf 14027432133)) (node (lf 1958123) (lf 7453178237092054122508) (lf 1958123) (lf 1958123)) (node (lf 3293523) (lf 9003083047152732979222) (lf 3293523) (lf 3293523)))) (node (node (node (lf 614443) (lf 7379400270195359711248) (lf 8781532974780047196196) (lf 614443)) (node (lf 30239992635415) (lf 9372026947921477763116) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 115459526115370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684412239320891446) (lf 5682272792713718054926) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252047979033116695) (lf 7600770210677578252312) (lf 945863679390810154) (lf 1252047979033116695)) (node (lf 12685058205) (lf 9298113876334496874550) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 6124949611188743929864) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 7748524301755060109326) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031887) (lf 6862945485923151052828) (lf 9224480031222948347974) (lf 105014032031887)) (node (lf 118211393167559) (lf 1157555955245629448) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 9224281838754483224584) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 7231817313704694988822) (lf 3424553) (lf 3424553))) (node (node (lf 11068316686594672508940) (lf 8855220868584682405918) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131405666967755) (lf 1157555956185153558) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554573144236) (lf 9224110704167666089996) (lf 138554573144236) (lf 138554573144236)) (node (lf 3490145) (lf 7453232287984164061210) (lf 3490145) (lf 3490145)))) (node (node (node (lf 25840603766799) (lf 9297870661063897497616) (lf 9003083054849314373668) (lf 25840603766799)) (node (lf 3825655849) (lf 9297996778346138517550) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 141303619682354) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712130805) (lf 7748326143371455447054) (lf 16712130805) (lf 16712130805))) (node (node (lf 7969822190145161576584) (lf 6715398552731947221016) (lf 1071972167417741354) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 675614712372822024) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 1107967979624251412) (lf 3318163) (lf 3318163))) (node (node (lf 3557105701) (lf 8043591149838238384156) (lf 3557105701) (lf 3557105701)) (node (lf 14027399365) (lf 891801246301208588) (lf 14027399365) (lf 14027399365)) (node (lf 1990887) (lf 9002650696090946486284) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 7305658333195195957270) (lf 3522871) (lf 3522871))) (node (node (lf 34637770711055) (lf 8855337962174994251806) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1157560354500165658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 1071933684510441484) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3211639) (lf 1125984577425653786) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 22541666230281) (lf 3473789) (lf 7231871364596804927524) (lf 22541666230281)) (node (lf 11879686313) (lf 7822239234749645635624) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 91270269976614) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389599349) (lf 8781541968785162420236) (lf 8389599349) (lf 8389599349))) (node (node (lf 26939175854089) (lf 9298059812248247402512) (lf 7305793449980110340134) (lf 26939175854089)) (node (lf 67624059232283) (lf 9371927869829187059758) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 1157559257941311558) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 7453232281387094294542) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 33537051025429) (lf 7822320290746845429784) (lf 1098989367538040882) (lf 33537051025429)) (node (lf 2105535) (lf 9298239990318203011150) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 9224065665972369047560) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 3355787284) (lf 3195157) (lf 3195157))) (node (node (lf 26940786663461) (lf 9371864809538799108124) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 891790796242821134) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711999689) (lf 7305586270103599759372) (lf 16711999689) (lf 16711999689)) (node (lf 3457353) (lf 7453367393773962166294) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261177481) (lf 7379382255796850196496) (lf 1125990074983727140) (lf 110512261177481)) (node (lf 64324987297813) (lf 8855392010868080934952) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 10804936746) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 9224470992137856385036) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1243022086335823893) (lf 7379400274593406222360) (lf 9224281855247157641254) (lf 1243022086335823893)) (node (lf 4094124077) (lf 9297996782744185028662) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 1157559260625666158) (lf 67626341195803) (lf 67626341195803)) (node (lf 16980549821) (lf 891790796242960398) (lf 16980549821) (lf 16980549821))) (node (node (lf 1302559) (lf 6862900449926877265948) (lf 9076743947946906239044) (lf 1302559)) (node (lf 1459212463857270853) (lf 1157502079175065608) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 1107960283043020808) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 1126008766681628692) (lf 3359007) (lf 3359007))) (node (node (lf 12416524453) (lf 6715371534432717832222) (lf 12416524453) (lf 12416524453)) (node (lf 13758931085) (lf 141303619682324) (lf 13758931085) (lf 13758931085)) (node (lf 16040943819) (lf 9076491715581447454732) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 7231862351899992031258) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42333143965709) (lf 8855139796094808195088) (lf 7748524313849688014884) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 7600878309163263246382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 134151224066090) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672183) (lf 7231799294908138962958) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429659287) (lf 9371657641756916432920) (lf 1126007667169984554) (lf 14429659287)) (node (lf 16980091037) (lf 9150666024534118629430) (lf 16980091037) (lf 16980091037)) (node (lf 122610245001371) (lf 7305541231908302716936) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881518900173848766) (lf 7748542316153569624078) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843072142) (lf 7895963154052764991516) (lf 9224471026222716846154) (lf 8191210140627843072142)) (node (lf 1035945575865450695) (lf 1157562552315494408) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105567) (lf 639588114242846732) (lf 2105567) (lf 2105567)) (node (lf 3244331) (lf 738672805079711766) (lf 3244331) (lf 3244331))) (node (node (lf 11879686285) (lf 7379517371482252951582) (lf 11879686285) (lf 11879686285)) (node (lf 122609439695047) (lf 1157562553255018518) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 7305658327697637818380) (lf 1957999) (lf 1957999)) (node (lf 3211631) (lf 882790193923702810) (lf 3211631) (lf 3211631)))) (node (node (node (lf 5301854223) (lf 7895963147455695224848) (lf 9224480012531250675748) (lf 5301854223)) (node (lf 8120639541) (lf 9371864819434403758126) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 1157533969039278148) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114393) (lf 9224065669270903930894) (lf 16712114393) (lf 16712114393))) (node (node (lf 50029859676187) (lf 7895990173451506008088) (lf 1099009158747635754) (lf 50029859676187)) (node (lf 17114325175) (lf 9372026955618059157562) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1098953083653881864) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 891797393312530452) (lf 3482023) (lf 3482023))) (node (node (lf 98967590600869) (lf 8855256896282189807644) (lf 98967590600869) (lf 98967590600869)) (node (lf 13490495625) (lf 1157540562351046668) (lf 13490495625) (lf 13490495625)) (node (lf 958501) (lf 693631310173995020) (lf 958501) (lf 958501)) (node (lf 3375425) (lf 9002758787979561713686) (lf 3375425) (lf 3375425))) (node (node (lf 1071961176731410598) (lf 7896161313535881281566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465169) (lf 90162772344865) (lf 5436465169) (lf 5436465169)) (node (lf 9372022478413690945710) (lf 882782497342373900) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3375481) (lf 9076680874462378754074) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 1237129) (lf 3506553) (lf 7748542322750639390746) (lf 1237129)) (node (lf 3288719377) (lf 9371927861033094037534) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 891802890870751265) (lf 7583965201) (lf 7583965201)) (node (lf 16175194321) (lf 1107962482066341900) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745239183) (lf 9297942718657935556624) (lf 945847186716180518) (lf 11745239183)) (node (lf 12416639145) (lf 9371873826633658515502) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1157555959272161348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731871803) (lf 7305649321597894688782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6107389979) (lf 7600869289869380583448) (lf 945863679390810162) (lf 6107389979)) (node (lf 516129) (lf 9372026963314640552008) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 7305586267904576503816) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 90162772344852) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1107974028415385612) (lf 5302231115) (lf 5302231115)) (node (lf 1892551) (lf 882782497342128140) (lf 1892551) (lf 1892551)) (node (lf 3522881) (lf 909809593067323414) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989885655154697) (lf 3408255) (lf 9002758795676143108132) (lf 1188989885655154697)) (node (lf 16174686353) (lf 8043618178033072422952) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 891803996489564198) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 8781559983183671934988) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907429036952849055752) (lf 9298113855443775946768) (lf 9076680881059448520742) (lf 82209907429036952849055752)) (node (lf 67623924883483) (lf 9372080992216517935150) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885015) (lf 1157555959674814538) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 9224119712466432475150) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 9298086838244058185752) (lf 1108019656671526962) (lf 51129237020685)) (node (lf 1515697) (lf 9372026969911710318676) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 9224110701968642834440) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 130849266024468) (lf 3277079) (lf 3277079))) (node (node (lf 89462576903014139050622984) (lf 8855392004271011168284) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912724082829) (lf 1157560353694859278) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174882985) (lf 9224047653772882788364) (lf 16174882985) (lf 16174882985)) (node (lf 3391821) (lf 9002902903167637831702) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352269) (lf 8043465042451602014224) (lf 1071946878650040356) (lf 352269)) (node (lf 103366442524836) (lf 9371909852132142661672) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311307530437) (lf 108856349114401) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 882783596853755918) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 9371648634557661675544) (lf 111055640870954) (lf 30238650343447)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 1126034058066739316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634616894) (lf 7453367389375915655182) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696838159) (lf 7895918118056491204636) (lf 9002920943954426413126) (lf 34636696838159)) (node (lf 14228717765) (lf 747686057956655112) (lf 14228717765) (lf 14228717765)) (node (lf 778329) (lf 7748515291257270468616) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 1126010965704917012) (lf 3309861) (lf 3309861))) (node (node (lf 3154485291) (lf 8043537107742221467678) (lf 3154485291) (lf 3154485291)) (node (lf 43435743043599) (lf 82466190925846) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980467885) (lf 7231862344203410636812) (lf 16980467885) (lf 16980467885)) (node (lf 3391835) (lf 9002749782979330211866) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552966797) (lf 6641539514444890226704) (lf 9002920925262728740900) (lf 112711552966797)) (node (lf 135801968320663) (lf 9150404811357684154414) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 137449758998570) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 6051225688587089690638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759301653) (lf 8855193843688383250456) (lf 1107994367903711274) (lf 31337759301653)) (node (lf 4228309023) (lf 9372080996614564446262) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 9076428662987640897544) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 9224470993237368012814) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 8043555121041219354652) (lf 270353) (lf 270353)) (node (lf 12101460473106039078920) (lf 725162012774154252) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810593) (lf 639588115719241740) (lf 1810593) (lf 1810593)) (node (lf 3162419) (lf 7748371183765775745046) (lf 3162419) (lf 3162419))) (node (node (lf 846773498580074636) (lf 7822257243650597011486) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717199) (lf 141297579278362) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648379043718479918) (lf 9076545758776975998988) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375473) (lf 1098962979258712090) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1368207) (lf 3244411) (lf 9224281848650087874586) (lf 1368207)) (node (lf 3288670225) (lf 6715398561528040243240) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1071946878649925665) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 7748515293456293724172) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892837519) (lf 8043600150440423374864) (lf 1125991174495354918) (lf 13892837519)) (node (lf 12416622745) (lf 8855401021365870575662) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 1157560357318737988) (lf 5973401685) (lf 5973401685)) (node (lf 1702428837122097210) (lf 9002749776382260445198) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 102265185861787) (lf 8855256894083166552088) (lf 1126007667169984562) (lf 102265185861787)) (node (lf 401441) (lf 9372026965513663807564) (lf 401441) (lf 401441)) (node (lf 14832853149) (lf 693629112224530440) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1125990074983677972) (lf 3211535) (lf 3211535))) (node (node (lf 161631833538599) (lf 9371783744745506291740) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410416455883) (lf 1157507577135939598) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 1107962482066096140) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 1107967979624415254) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10268844169) (lf 3539327) (lf 882795691481841700) (lf 10268844169)) (node (lf 168229171806259) (lf 9298059825442386935848) (lf 168229171806259) (lf 168229171806259)) (node (lf 119861130461395) (lf 1157555957258895398) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641320629) (lf 8781596011980690964492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7674566190327676371080) (lf 9372026932528314974224) (lf 8781541983078813581350) (lf 7674566190327676371080)) (node (lf 104466222637210) (lf 9371864822732938641460) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368537) (lf 1157555960211685458) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619388) (lf 909805195020812302) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914386186381) (lf 9372026936926361485336) (lf 9002902928456405270596) (lf 103914386186381)) (node (lf 2105521) (lf 9372081014206750490710) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 74770146476040) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 111055640870932) (lf 3424537) (lf 3424537))) (node (node (lf 101716168335525) (lf 9150566931048665137180) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738507) (lf 2818842644) (lf 14832738507) (lf 14832738507)) (node (lf 131956832010408) (lf 693631311784656908) (lf 131956832010408) (lf 131956832010408)) (node (lf 3195219) (lf 9076707893861119770646) (lf 3195219) (lf 3195219)))) (node (node (node (lf 614415) (lf 6198808649475800924176) (lf 7305793448880598712356) (lf 614415)) (node (lf 134153036538020) (lf 9371765739143089799212) (lf 134153036538020) (lf 134153036538020)) (node (lf 134704470319301) (lf 111061479538730) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 1071934784021889038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252030385236410391) (lf 6641539518842936737816) (lf 135247849472042) (lf 1252030385236410391)) (node (lf 12685107373) (lf 9298086854736732602422) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 630578715964833800) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889919) (lf 9076680867865308987406) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 87421577519247) (lf 9297870667660967264284) (lf 9076870049835984470086) (lf 87421577519247)) (node (lf 179225630408775) (lf 909801896485855240) (lf 179225630408775) (lf 179225630408775)) (node (lf 761889) (lf 7748542312855034740744) (lf 761889) (lf 761889)) (node (lf 3260711) (lf 6125012669280108625942) (lf 3260711) (lf 3260711))) (node (node (lf 1417261) (lf 8043555122140730982430) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 882787994900373526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16174915757) (lf 8781388846397831544844) (lf 16174915757) (lf 16174915757)) (node (lf 3408225) (lf 747682203894595610) (lf 3408225) (lf 3408225)))) (node (node (node (lf 918828892453732493) (lf 7822131135164449013776) (lf 9002956954059747770404) (lf 918828892453732493)) (node (lf 1107986675685179542) (lf 8043618181331607306286) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415315) (lf 141301337702450) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 7231817309306648477710) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 828750302635278472) (lf 7600833261072361553944) (lf 1098989367538040874) (lf 828750302635278472)) (node (lf 8523341855) (lf 9371864826031473524794) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 639585916695986184) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 909809593067159572) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 8855220867485170778140) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 76968632786956) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 7453124193896525578252) (lf 2105553) (lf 2105553)) (node (lf 3309875) (lf 747680004334469142) (lf 3309875) (lf 3309875))) (node (node (lf 25841409253391) (lf 9297996769550045495326) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 1157536165243994138) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 891789696731267084) (lf 140203907735783) (lf 140203907735783)) (node (lf 3482023) (lf 891797393312727066) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1630375) (lf 3391869) (lf 9224480007033692536858) (lf 1630375)) (node (lf 11879702697) (lf 9371729708147047514152) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 1125990077601628196) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 9224254819355742208012) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 7822320286348798918672) (lf 945847186716246054) (lf 1187857)) (node (lf 16711622809) (lf 8855419035764380090414) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 1157536168196784198) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163867) (lf 747675606824828942) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 119859250970779) (lf 7600896311467144855576) (lf 1126008766681628722) (lf 119859250970779)) (node (lf 1564857) (lf 8855392031758801862734) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 7453178234893030866952) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 909818389160312852) (lf 3490065) (lf 3490065))) (node (node (lf 12282355879) (lf 8855337961075482624028) (lf 12282355879) (lf 12282355879)) (node (lf 128657491853515) (lf 88520215838734) (lf 128657491853515) (lf 128657491853515)) (node (lf 16712081639) (lf 675616912738271244) (lf 16712081639) (lf 16712081639)) (node (lf 3260743) (lf 945838390623223830) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490135177) (lf 6420151563962208682000) (lf 1071946878649974820) (lf 13490135177)) (node (lf 29140480991253) (lf 9298086847040151207976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1157560355305472038) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 9003083041655174840332) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 6420169582758764707864) (lf 7748542329347709157414) (lf 29139004497941)) (node (lf 137451571470490) (lf 7896044233139708969014) (lf 137451571470490) (lf 137451571470490)) (node (lf 1794139) (lf 1157560358258262098) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 1107963581577904142) (lf 16980599029) (lf 16980599029))) (node (node (lf 990895282853224602) (lf 6420178592157042720796) (lf 9002920942854914785348) (lf 990895282853224602)) (node (lf 46734412161093) (lf 9372063014101892137072) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 945830694041763848) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 1107993268392067092) (lf 3375389) (lf 3375389))) (node (node (lf 11342766217) (lf 9372026939125384740892) (lf 11342766217) (lf 11342766217)) (node (lf 114912724033677) (lf 115454224113684) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056427) (lf 7748326142271943819276) (lf 2056427) (lf 2056427)) (node (lf 3342675) (lf 6125057707475405668378) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155085) (lf 7600761199080276983824) (lf 9076680879959936892964) (lf 1155085)) (node (lf 65424633258023) (lf 9372080991117006307372) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679573217476) (lf 141301337702442) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537855774774) (lf 6051207674188580175886) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10671562903) (lf 8043492068447412797464) (lf 1071964470836232234) (lf 10671562903)) (node (lf 16980091061) (lf 9371900852629469298742) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 630578717441228808) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204310257855) (lf 9002902898769591320590) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7010483411371519295630) (lf 7379454319987958022172) (lf 9224317903835385970762) (lf 7010483411371519295630)) (node (lf 13893181639) (lf 1157559253780561928) (lf 13893181639) (lf 13893181639)) (node (lf 1827037) (lf 9002956938666584981512) (lf 1827037) (lf 1827037)) (node (lf 3457321) (lf 7453178242589612261398) (lf 3457321) (lf 3457321))) (node (node (lf 11068316686594672459788) (lf 6862999530218191224862) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 1157559254720086038) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957100478636) (lf 747674506776330252) (lf 131957100478636) (lf 131957100478636)) (node (lf 3514795) (lf 9002758790178584969242) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43432789811215) (lf 6420223621556246741008) (lf 9076870031144286797860) (lf 43432789811215)) (node (lf 3825655833) (lf 9371783754641110941742) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 141303753916466) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554777) (lf 8781343811501069385742) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320454280) (lf 7379481339386699038744) (lf 1098993765584617514) (lf 972878685320454280)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 693629111150739464) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1125982378402168852) (lf 3350935) (lf 3350935))) (node (node (lf 3557138469) (lf 6863008536317934354460) (lf 3557138469) (lf 3557138469)) (node (lf 114912455598217) (lf 909815644810723340) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 9076437672385918910476) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 7453232285785140805654) (lf 3359035) (lf 3359035))) (node (node (lf 61026049777679) (lf 9298059819944828796958) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1157562553523453978) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 1098955282677317644) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3252619) (lf 7305793443383040573466) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 40133852274697) (lf 3506557) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 11879686289) (lf 7896026211044618059816) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 141298384584742) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 9002902897670079692812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 9371864802941729341456) (lf 7453367402570055188518) (lf 44531361882121)) (node (lf 34638576115755) (lf 9150666020136072118318) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 1107994370789785670) (lf 5973286937) (lf 5973286937)) (node (lf 138004481663163) (lf 7748380186566983991310) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 51129237069845) (lf 8855337958876459368472) (lf 1107996566926999602) (lf 51129237069845)) (node (lf 1548473) (lf 9372026966613175435342) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 6125057697579801018376) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 107756703268884) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174565) (lf 7822347314543632957468) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094493458444) (lf 1157533965415399438) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16711999657) (lf 7453160222693544607756) (lf 16711999657) (lf 16711999657)) (node (lf 3490121) (lf 8781532967083465801750) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261243017) (lf 7526956208386795044880) (lf 882795691481907236) (lf 110512261243017)) (node (lf 93091568025198314593337364) (lf 9298113868637915480104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 17247387690) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863540) (lf 9224479999337111142412) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1243039678521868309) (lf 7600761203478323494936) (lf 9002956955159259398182) (lf 1243039678521868309)) (node (lf 4094124061) (lf 9371783759039157452854) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 1157560360137310318) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513900345000124) (lf 909805195020877838) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 17044242358287) (lf 7379409283991684235292) (lf 9003083072441500418116) (lf 17044242358287)) (node (lf 117111747322053) (lf 1157503178686709768) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 882780298319118344) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 945866977925742612) (lf 3408159) (lf 3408159))) (node (node (lf 11342749833) (lf 7379454321087469649950) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 137449758998548) (lf 14832738445) (lf 14832738445)) (node (lf 16846250187) (lf 9224065668171392303116) (lf 16846250187) (lf 16846250187)) (node (lf 3473749) (lf 7305649328194964455450) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42334217707533) (lf 9297861653864642740240) (lf 8781541981979301953572) (lf 42334217707533)) (node (lf 135802102669479) (lf 7822239238048180518958) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716100) (lf 141303619682346) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 135805995245751) (lf 7305586271203111387150) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782161559) (lf 6420223625954293252120) (lf 909835981346619434) (lf 118209782161559)) (node (lf 1564735) (lf 9298239977124063477814) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 7453115184498247565320) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 8781559984283183562766) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 8043537106642709839900) (lf 9224480033421971603530) (lf 1318945)) (node (lf 1646665) (lf 725157614727577612) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 5534662810227242549260) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 738672805616582678) (lf 3391789) (lf 3391789))) (node (node (lf 103915460010125) (lf 7822239229252087496734) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 738675003700289562) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 7453232280287582666764) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244399) (lf 891797393312661530) (lf 3244399) (lf 3244399)))) (node (node (node (lf 5301985295) (lf 8855193839290336739344) (lf 91262820892710) (lf 5301985295)) (node (lf 3825541145) (lf 7822347324439237607470) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068439) (lf 909834887673495620) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812229816) (lf 6125057700878335901710) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 8043564126041450856472) (lf 1108019656671526954) (lf 50031738724379)) (node (lf 17114325167) (lf 9298086864632337252424) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1125974681820758024) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 909811792090447892) (lf 3514795) (lf 3514795))) (node (node (lf 98967590600869) (lf 9297978754052024352796) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399305) (lf 1071933684510367756) (lf 14027399305) (lf 14027399305)) (node (lf 565285) (lf 738667307118788620) (lf 565285) (lf 565285)) (node (lf 3408193) (lf 9076545764274534137878) (lf 3408193) (lf 3408193))) (node (node (lf 1071961176731410574) (lf 8855392005370522796062) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 90170758348836) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 891789696731332620) (lf 1974385) (lf 1974385)) (node (lf 3408249) (lf 9224254827052323602458) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 1368201) (lf 3539321) (lf 8781559990880253329434) (lf 1368201)) (node (lf 7583703087) (lf 9298239963929923944478) (lf 7583703087) (lf 7583703087)) (node (lf 14027448525) (lf 1157533966891794468) (lf 14027448525) (lf 14027448525)) (node (lf 1974481) (lf 1125976880844259340) (lf 1974481) (lf 1974481))) (node (node (lf 13892722831) (lf 7379517363785671557136) (lf 1071947978161602598) (lf 13892722831)) (node (lf 12416639129) (lf 8855392014166615818286) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 1098986069003108385) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243499579) (lf 7453223274187839537166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008792731) (lf 7600878297068635340824) (lf 1071964470836232242) (lf 102815008792731)) (node (lf 466993) (lf 9372081006510169096264) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 7453160220494521352200) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 882795691481792532) (lf 3260681) (lf 3260681))) (node (node (lf 30239724216359) (lf 8855274910680699322396) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107537483) (lf 1125988426924900364) (lf 6107537483) (lf 6107537483)) (node (lf 1892519) (lf 891789696731086860) (lf 1892519) (lf 1892519)) (node (lf 3547567) (lf 945838390623158294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728896521) (lf 3441023) (lf 9076545771971115532324) (lf 1188989886728896521)) (node (lf 32439284441139) (lf 7600959370658021179432) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 1157533967026012198) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389566517) (lf 9002920912068589207564) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724190736521) (lf 9371900831738748370960) (lf 9224254833649393369126) (lf 79724190736521)) (node (lf 94905178124558541550600218) (lf 9371765743541136310324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 1098989370558283850) (lf 14564384921) (lf 14564384921)) (node (lf 9372076526007534436538) (lf 78068681359374) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 85837127663781805736280084) (lf 9371873814539030609944) (lf 1126034055449444402) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9372081013107238862932) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 747672307753074696) (lf 6376054815) (lf 6376054815)) (node (lf 3293463) (lf 134148203560980) (lf 3293463) (lf 3293463))) (node (node (lf 10920724719606218145800) (lf 9371900838335818137628) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 121509793849541) (lf 1157562552718147598) (lf 121509793849541) (lf 121509793849541)) (node (lf 16711753897) (lf 6051225687487578062860) (lf 16711753897) (lf 16711753897)) (node (lf 3490125) (lf 7748542320551616135190) (lf 3490125) (lf 3490125)))) (node (node (node (lf 614413) (lf 9297843639466133225488) (lf 1098968476816916516) (lf 614413)) (node (lf 1098981675520925860) (lf 9298239969427482083368) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 108862456250410) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 891790796242714638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 6198817661073102192664) (lf 115454224252970) (lf 47830836387863)) (node (lf 8389107757) (lf 7896134305132256542774) (lf 8389107757) (lf 8389107757)) (node (lf 104576584816600607743361050) (lf 1157562559563251828) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 115457138711704186097745982) (lf 7748515294555805351950) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52228882882575) (lf 8043492070646436053020) (lf 9076707920249398837318) (lf 52228882882575)) (node (lf 14228750533) (lf 74769609531400) (lf 14228750533) (lf 14228750533)) (node (lf 778321) (lf 9002893888271801679880) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 1126030756914511892) (lf 3162407) (lf 3162407))) (node (node (lf 3959791659) (lf 8855193846986918133790) (lf 3959791659) (lf 3959791659)) (node (lf 61028197556239) (lf 88520752709654) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772262573) (lf 7305649320498383061004) (lf 15772262573) (lf 15772262573)) (node (lf 3490139) (lf 9076536759274302636058) (lf 3490139) (lf 3490139)))) (node (node (node (lf 94568470151309) (lf 6862900443329807499280) (lf 9076707901557701165092) (lf 94568470151309)) (node (lf 855785096552431766) (lf 9297978763947629002798) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907479) (lf 141304022384682) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957162926262) (lf 6125012664882062114830) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84628054252200188107210772) (lf 9297915701458217795608) (lf 1126008766681628714) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 8043681238323460374586) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 9224002615577585745928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 9224480000436622770190) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 9297933718055750565916) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 1157507577001721868) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 639588116256112652) (lf 1777873) (lf 1777873)) (node (lf 3195187) (lf 8781388851895389683734) (lf 3195187) (lf 3195187))) (node (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 141297579343898) (lf 131406606491847) (lf 131406606491847)) (node (lf 1648386740299874350) (lf 9224119711366920847372) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408241) (lf 1107970178647670810) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1630351) (lf 3277179) (lf 9002956948562189631514) (lf 1630351)) (node (lf 7583703081) (lf 7379481348182792060968) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1157555957124677668) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 8781532961585907662860) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 9297978747454954586128) (lf 882796790993535014) (lf 13892968591)) (node (lf 16711622837) (lf 9150548926545760272430) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 1126007669787672644) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936633724986) (lf 9076536752677232869390) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 119857371906203) (lf 9297978751853001097240) (lf 909835981346619442) (lf 119857371906203)) (node (lf 1056817) (lf 9372062994310682837068) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 693629112761401352) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 91262283989012) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 7600959364060951412764) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398221003) (lf 738668406630522894) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577781959) (lf 1125976880844013580) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 1125982378402332694) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342585993) (lf 5756068777307456864272) (lf 891802890870800420) (lf 11342585993)) (node (lf 1482805) (lf 7822347321140702724136) (lf 1482805) (lf 1482805)) (node (lf 133055269994707) (lf 1098969579348983846) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664576213) (lf 9002956940865608237068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850316) (lf 9372080975723843518480) (lf 9002902911963730853926) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 9372026952319524274228) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885001) (lf 1098993765584617505) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 945833992576647182) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 9372080980121890029592) (lf 9076689904751377694788) (lf 121506572230797)) (node (lf 2105505) (lf 9298239996915272777818) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 882780298319052808) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 891820483057057812) (lf 3473689) (lf 3473689))) (node (node (lf 92919941079177) (lf 9298140883638609985564) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 17247387668) (lf 121509793849485) (lf 121509793849485)) (node (lf 136354878521512) (lf 7231817308207136849932) (lf 136354878521512) (lf 136354878521512)) (node (lf 3227987) (lf 9224281846451064619030) (lf 3227987) (lf 3227987)))) (node (node (node (lf 352283) (lf 6420169578360718196752) (lf 7453367401470543560740) (lf 352283)) (node (lf 1098981675520925860) (lf 8043618180232095678508) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 141300800765994) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923154006) (lf 1107963581577723918) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047977422454807) (lf 6862900447727854010392) (lf 891820483057057834) (lf 1252047977422454807)) (node (lf 12685107357) (lf 7896161326730020814902) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 5534653800828964536328) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578824383) (lf 9224254820455253835790) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014032031895) (lf 9371657643955939688476) (lf 9076897071433748742214) (lf 105014032031895)) (node (lf 179226167279687) (lf 1157540562082611208) (lf 179226167279687) (lf 179226167279687)) (node (lf 729169) (lf 9002920909869565952008) (lf 729169) (lf 729169)) (node (lf 3309863) (lf 693636808805924886) (lf 3309863) (lf 3309863))) (node (node (lf 24741897609229) (lf 6862972508620426952734) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 891801246972297238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980222125) (lf 9002749775282748817420) (lf 16980222125) (lf 16980222125)) (node (lf 3440993) (lf 7231871359099246788634) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112161730035853) (lf 7895918111459421437968) (lf 9076743930354720194596) (lf 112161730035853)) (node (lf 9076653869361651826838) (lf 8855274920576303972398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 141303216980018) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259286072) (lf 7305604285601620901902) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 972865490711134344) (lf 7895981166252251250712) (lf 1107996566926999594) (lf 972865490711134344)) (node (lf 12819325111) (lf 9371873833230728282170) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 7231763262812585050120) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 945838390622994452) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 9297942725255005323292) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 88520081621004) (lf 14564270279) (lf 14564270279)) (node (lf 9445732885817342951584) (lf 7748272099076415275020) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326259) (lf 747680004871340054) (lf 3326259) (lf 3326259))) (node (node (lf 61026049810471) (lf 9371783745845017919518) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 1157555956453589018) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 909804095509184524) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506545) (lf 909811792090644506) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 891803995751956616) (lf 3416479) (lf 747687700915863588) (lf 891803995751956616)) (node (lf 11879702673) (lf 6862999535715749363752) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 1157562554194542628) (lf 16174948497) (lf 16174948497)) (node (lf 1126035163149394130) (lf 7453376395475658784780) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9346855575561) (lf 8043681215233716191248) (lf 1071947978161668134) (lf 9346855575561)) (node (lf 1531963) (lf 9150566940944269787182) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1157540566243360838) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857179) (lf 7231871352502177021966) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1286173) (lf 7896044216647034552344) (lf 945866977925742642) (lf 1286173)) (node (lf 1564849) (lf 9150548944137946316878) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 7748326140072920563720) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 945847186716147732) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981531660455) (lf 9298059818845317169180) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128657491869899) (lf 141296773971982) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175128777) (lf 675616913275142156) (lf 16175128777) (lf 16175128777)) (node (lf 3293511) (lf 1098960780235522070) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490266249) (lf 6715299469142098378768) (lf 1098968476816850980) (lf 13490266249)) (node (lf 64324987412517) (lf 9371873823335123632168) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 1157562554328760358) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641074869) (lf 9076870017950147264524) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 6715317487938654404632) (lf 9002920926362240368678) (lf 46731190542357)) (node (lf 137451705688218) (lf 8043618185729653817398) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626206978131) (lf 1126015363751493665) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245757) (lf 1125977980355821582) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 6641539521041959993372) (lf 9224281871739832057924) (lf 8117414157133615939724)) (node (lf 5704851525) (lf 9372081028500401651824) (lf 5704851525) (lf 5704851525)) (node (lf 14967038159) (lf 1071931485487185928) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 1126007667169984532) (lf 3391773) (lf 3391773))) (node (node (lf 11879653541) (lf 9372080982320913285148) (lf 11879653541) (lf 11879653541)) (node (lf 14027432077) (lf 141301337702420) (lf 14027432077) (lf 14027432077)) (node (lf 1925323) (lf 8781343810401557757964) (lf 1925323) (lf 1925323)) (node (lf 3375445) (lf 738675004102967322) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1946296333) (lf 7822122127965194256400) (lf 9224254832549881741348) (lf 1946296333)) (node (lf 65424633258007) (lf 6863008546213539004462) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854716114) (lf 141303216980010) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672243) (lf 6124994650483552600078) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100615985504407) (lf 8855148807692109463576) (lf 1098986069003108394) (lf 100615985504407)) (node (lf 12684992669) (lf 8855401025763917086774) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 630578717978099720) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 9076689875064563744782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 7600815248872875294748) (lf 9224444004624952574026) (lf 8191210140627843104918)) (node (lf 14430052551) (lf 1107974028146950152) (lf 14430052551) (lf 14430052551)) (node (lf 1827033) (lf 9003083039456151584776) (lf 1827033) (lf 1827033)) (node (lf 3522857) (lf 9076491721079005593622) (lf 3522857) (lf 3522857))) (node (node (lf 97318390243469) (lf 8043591150937750011934) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 1107974029086474262) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554170245292) (lf 747674507313201164) (lf 138554170245292) (lf 138554170245292)) (node (lf 3539297) (lf 9076545766473557393434) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43433863553039) (lf 7379454313390888255504) (lf 9224443983734231646244) (lf 43433863553039)) (node (lf 3825639465) (lf 8855337970971087274030) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 141304022384690) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 9002704740385986658318) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269787) (lf 7527055291976643887128) (lf 1108000964973576234) (lf 1269787)) (node (lf 12819292335) (lf 9298140900131284402234) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 74769609424904) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 738675003700232212) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447624741) (lf 7822239228152575868956) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14564270277) (lf 1157536164304470028) (lf 14564270277) (lf 14564270277)) (node (lf 16242262246) (lf 9224011624975863758860) (lf 16242262246) (lf 16242262246)) (node (lf 3506491) (lf 7748380190965030502422) (lf 3506491) (lf 3506491))) (node (node (lf 91277957943850287122169870) (lf 8043699237328807100446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465225) (lf 747687700647411745) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762365821102) (lf 1107962482066276364) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3277175) (lf 7453367395972985421850) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 40134926016521) (lf 3539325) (lf 7453232293481722200100) (lf 40134926016521)) (node (lf 16174686381) (lf 8855256902879259574312) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 141298384650278) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 9076689873965052117004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82208726765350394861289480) (lf 7822347307946563190800) (lf 7748515307749944885286) (lf 82208726765350394861289480)) (node (lf 32439015923739) (lf 9298239972726016966702) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901657) (lf 1157560357452955718) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 8781397854696597929998) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 33537051025421) (lf 9298059816646293913624) (lf 1126010965704917042) (lf 33537051025421)) (node (lf 1548465) (lf 9372062995410194464846) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 738665108498317320) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 108856349114388) (lf 3293461) (lf 3293461))) (node (node (lf 22542605918217) (lf 8855364982673246896156) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 1157536164438687758) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15503794345) (lf 7748308127873434304524) (lf 15503794345) (lf 15503794345)) (node (lf 3539273) (lf 9002893895968383074326) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900812294652559497) (lf 7600743184681767469072) (lf 891802890870865956) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 9371900844932887904296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 107756703268897) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004367540) (lf 738668406630416398) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1243039680132481045) (lf 7895909108658213191704) (lf 9076743931454231822374) (lf 1243039680132481045)) (node (lf 8389107771) (lf 7896107283534492270646) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 1157562559160598638) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1071934784022134798) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915351) (lf 7526983236581629083676) (lf 9224480030123436720196) (lf 52228882915351)) (node (lf 116561924391109) (lf 141296371138568) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 909801896485994504) (lf 14966972575) (lf 14966972575)) (node (lf 3490079) (lf 1071967769371164692) (lf 3490079) (lf 3490079))) (node (node (lf 12416524425) (lf 7600815249972386922526) (lf 12416524425) (lf 12416524425)) (node (lf 8117504253868195217548) (lf 141304022384660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517099) (lf 6125057699778824273932) (lf 16980517099) (lf 16980517099)) (node (lf 3490133) (lf 7453223280784909303834) (lf 3490133) (lf 3490133)))) (node (node (node (lf 95118293082253) (lf 6198817656675055681552) (lf 9224263839749136498724) (lf 95118293082253)) (node (lf 135802102669463) (lf 7896026214343152943150) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 135247849406497) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363734) (lf 7453160223793056235534) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118209782210711) (lf 6715371531134182948888) (lf 945864778902454314) (lf 118209782210711)) (node (lf 4228341791) (lf 9372026953419035902006) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 7748263089678137262088) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 9002920913168100835342) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 9297915703657241051164) (lf 9224471030620763357266) (lf 270367)) (node (lf 40136939708425) (lf 1157503178955145228) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 5682236762817187397644) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 7231862349700968775702) (lf 3457325) (lf 3457325))) (node (node (lf 12684992677) (lf 7896026205547059920926) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 1157516374034399258) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 7748380185467472363532) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260783) (lf 909811792090578970) (lf 3260783) (lf 3260783)))) (node (node (node (lf 43433863667727) (lf 9297915697060171284496) (lf 882796790993469478) (lf 43433863667727)) (node (lf 8120639529) (lf 7896134300734210031662) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 1157536168062566468) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 738668407033200654) (lf 2056315) (lf 2056315))) (node (node (lf 3959676955) (lf 8855220865286147522584) (lf 1126034055449444394) (lf 3959676955)) (node (lf 17114325151) (lf 8855392028460266979400) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 5682272789415183171592) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1098962979258581012) (lf 3547567) (lf 3547567))) (node (node (lf 11544101029) (lf 9371765730346996776988) (lf 11544101029) (lf 11544101029)) (node (lf 7969930299079227113608) (lf 1157555955514064908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 195720854929444) (lf 747674506507747340) (lf 195720854929444) (lf 195720854929444)) (node (lf 3440961) (lf 82466727870486) (lf 3440961) (lf 3440961))) (node (node (lf 8781505959783715618958) (lf 8855419026968287068190) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 90168610865188) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323012656) (lf 909804095509250060) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3424633) (lf 7453376403172240179226) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 1630345) (lf 3187075) (lf 9002920919765170602010) (lf 1630345)) (node (lf 3288702993) (lf 9372026940224896368670) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 909817295487451172) (lf 14027448521) (lf 14027448521)) (node (lf 1974449) (lf 7305793435686459179020) (lf 1974449) (lf 1974449))) (node (node (lf 113810124972175) (lf 7822239221555506102288) (lf 1098969576328478758) (lf 113810124972175)) (node (lf 16711622839) (lf 9298113871936450363438) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 1098986072023400516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936701104186) (lf 7748371179367729233934) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 120409073885339) (lf 7896026202248525037592) (lf 1098986069003108402) (lf 120409073885339)) (node (lf 466977) (lf 9371873843126332932172) (lf 466977) (lf 466977)) (node (lf 14832853197) (lf 9002686722688942260232) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 909817289648668692) (lf 3293449) (lf 3293449))) (node (node (lf 161631296618535) (lf 9150422815860589019164) (lf 161631296618535) (lf 161631296618535)) (node (lf 6107553867) (lf 1157562552583929868) (lf 6107553867) (lf 6107553867)) (node (lf 16577847527) (lf 909804095509004300) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 1071939182068580374) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188989886728962057) (lf 3473791) (lf 9224119724561060380708) (lf 1188989886728962057)) (node (lf 168228903354419) (lf 7896107275837910876200) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361361107) (lf 1157536166049300518) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 9076707888363561631756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059469) (lf 9298122862643030704144) (lf 7453376409769309945894) (lf 114908697059469)) (node (lf 138001394393243) (lf 7822257255745224917044) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 1157560357721391178) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 882783596853936142) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 8855401009271242670104) (lf 7453376426261984362564) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9298239994716249522262) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 7453232278088559411208) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 135247849406484) (lf 3326231) (lf 3326231))) (node (node (lf 10920724719606218129416) (lf 8855401011470265925660) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13758980293) (lf 141297310679060) (lf 13758980293) (lf 13758980293)) (node (lf 136355549855944) (lf 6125012663782550487052) (lf 136355549855944) (lf 136355549855944)) (node (lf 3359055) (lf 8781559988681230073878) (lf 3359055) (lf 3359055)))) (node (node (node (lf 221199) (lf 9371630615761105649680) (lf 1107975676205875236) (lf 221199)) (node (lf 134153036562613) (lf 9372026945722454507560) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510330785989) (lf 141300532297770) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 909805195020632078) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 6346391613663047041048) (lf 130849266090026) (lf 47832447000599)) (node (lf 8389107741) (lf 8855364996966898057270) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 1157562559697469558) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711701987074490430) (lf 8781532962685419290638) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550798350) (lf 8855148809891132719132) (lf 9224281872839343685702) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 141296371384328) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 9224254817156718952456) (lf 778273) (lf 778273)) (node (lf 3211559) (lf 1126034055449444372) (lf 3211559) (lf 3211559))) (node (node (lf 3959808043) (lf 9297915704756752678942) (lf 3959808043) (lf 3959808043)) (node (lf 61029271330887) (lf 141297310842902) (lf 61029271330887) (lf 61029271330887)) (node (lf 16980517069) (lf 7453223273088327909388) (lf 16980517069) (lf 16980517069)) (node (lf 3318163) (lf 9224110711864247484442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112160656195725) (lf 7379409277394614468624) (lf 9224281854147646013476) (lf 112160656195725)) (node (lf 1107989974287311014) (lf 9371765740242601426990) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 141300398063666) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 693632410759413774) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84628054252200188107210760) (lf 7379472332187444281368) (lf 945866977925742634) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 8043699252721969889338) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 6051171642093026263048) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 82466190835732) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 7600842270470639566876) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 725164211797442572) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 7231763265011608305676) (lf 2105561) (lf 2105561)) (node (lf 3227955) (lf 9002749780780306956310) (lf 3227955) (lf 3227955))) (node (node (lf 26941189349415) (lf 8855274911780210950174) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 1157533966220705818) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735787) (lf 76969169731596) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441009) (lf 1125984577425588250) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1368215) (lf 3342715) (lf 9076897047244492931098) (lf 1368215)) (node (lf 7583703057) (lf 7822203205952626606120) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1098968479837356068) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 9002893890470824935436) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 9371765723749927010320) (lf 891803990382493734) (lf 113811198828687)) (node (lf 12416524441) (lf 9298122879135705120814) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 1157562556342026308) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140467) (lf 9224110705267177717774) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 981886983952629915) (lf 9371765728147973521432) (lf 1071965570347876402) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 9372081008709192351820) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 7231817306008113594376) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 882796790993436692) (lf 3440913) (lf 3440913))) (node (node (lf 11745435815) (lf 7822320292945868685340) (lf 11745435815) (lf 11745435815)) (node (lf 119860593524939) (lf 1157516373229092878) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577781927) (lf 6051207673089068548108) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 882787994900512790) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490069641) (lf 5829855753602429288464) (lf 909817289648717860) (lf 13490069641)) (node (lf 33538661834789) (lf 7896134297435675148328) (lf 33538661834789) (lf 33538661834789)) (node (lf 133055538430163) (lf 1157559255793827878) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576181) (lf 9076743917160580661260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638256168252850312) (lf 5829873772398985314328) (lf 9076689888258703278118) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 9372080995515052818484) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 1098993768604794962) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227422780) (lf 1071934784022069262) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 846764701413228684) (lf 6198817663272125448220) (lf 9224263857341322543172) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 891787497708011528) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 909834881834975252) (lf 3490073) (lf 3490073))) (node (node (lf 11342766245) (lf 9371927859933582409756) (lf 11342766245) (lf 11342766245)) (node (lf 13758980237) (lf 107756703195156) (lf 13758980237) (lf 13758980237)) (node (lf 136355549610152) (lf 7305604284502109274124) (lf 136355549610152) (lf 136355549610152)) (node (lf 3277139) (lf 9076743922658138800150) (lf 3277139) (lf 3277139)))) (node (node (node (lf 614427) (lf 6862891436130552741904) (lf 7748515306650433257508) (lf 614427)) (node (lf 1499191) (lf 9298140892434703007788) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 115454224187425) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537923153974) (lf 1125977980355641358) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033067543) (lf 7379409281792660979736) (lf 909834881834975274) (lf 1252047979033067543)) (node (lf 12685058221) (lf 8855392018564662329398) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 5682227753418909384712) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578693311) (lf 7453376396575170412558) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122606218076311) (lf 6715371533333206204444) (lf 9224471024023693590598) (lf 122606218076311)) (node (lf 179226167328839) (lf 1071945231127920648) (lf 179226167328839) (lf 179226167328839)) (node (lf 663585) (lf 9076707886164538376200) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 693636809342795798) (lf 3326247) (lf 3326247))) (node (node (lf 90671650296583557193433100) (lf 7822203200455068467230) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858300615) (lf 1157540563022135318) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554573144268) (lf 9076536751577721241612) (lf 138554573144268) (lf 138554573144268)) (node (lf 3473761) (lf 7305658335394219212826) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1171471) (lf 8043492064049366286352) (lf 9224317882944665042980) (lf 1171471)) (node (lf 1107989974220062870) (lf 9150422825756193669166) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631495) (lf 134151224066098) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125068344) (lf 7453178238191565750286) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 972878685320454294) (lf 8043555118842196099096) (lf 1126010965704917034) (lf 972878685320454294)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 7453124191697502322696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 1098960780235292692) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 6862999529118679597084) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512009) (lf 141296639754252) (lf 13490512009) (lf 13490512009)) (node (lf 1925351) (lf 8781289767206029213708) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 7231871356900223533078) (lf 3391797) (lf 3391797))) (node (node (lf 61026049810447) (lf 7896107270340352737310) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 1157559254988521498) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 945832893065019404) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3539313) (lf 1098962979258777626) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 747687701452734500) (lf 1122313)) (node (lf 16174686383) (lf 7379517376979811090472) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 91262283989025) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7748524300655548481548) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 8855337954478412857360) (lf 1098969576328544294) (lf 26939175854093)) (node (lf 67624059232307) (lf 9298140893534214635566) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 1157555959406379078) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791643) (lf 7305658328797149446158) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 15944730714125) (lf 8043618169236979400728) (lf 1071967769371164722) (lf 15944730714125)) (node (lf 1564833) (lf 9371909873022863589454) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 9002704737087451774984) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 1098969576328445972) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 8043699236229295472668) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 141296774037518) (lf 1679437) (lf 1679437)) (node (lf 16175128745) (lf 7231799293808627335180) (lf 16175128745) (lf 16175128745)) (node (lf 3342663) (lf 7305793441184017317910) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110511187435657) (lf 6862873421732043227152) (lf 1107975676205809700) (lf 110511187435657)) (node (lf 64324987412501) (lf 7896161319033439420456) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 3355787297) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 9076897039547911536652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 6862891440528599253016) (lf 9076707902657212792870) (lf 46732801155093)) (node (lf 4094124085) (lf 8855274924974350483510) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 1099009161767583854) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980599005) (lf 882783596854001678) (lf 16980599005) (lf 16980599005))) (node (node (lf 990895282853224588) (lf 6715326497336932417564) (lf 9002956971651933814852) (lf 990895282853224588)) (node (lf 5704884293) (lf 9372081032898448162936) (lf 5704884293) (lf 5704884293)) (node (lf 17114587351) (lf 1098953083654062088) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 909835981346619412) (lf 3490077) (lf 3490077))) (node (node (lf 101716168319113) (lf 6420223629252828135454) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 134148203487252) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 9002704739286475030540) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 738675004639838234) (lf 3391829) (lf 3391829)))) (node (node (node (lf 24740957921293) (lf 8043483056850111528976) (lf 7453376408669798318116) (lf 24740957921293)) (node (lf 65424633159703) (lf 7379517380278345973806) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109380) (lf 134148203560993) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672231) (lf 675618012249899022) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171548823) (lf 9297870665461944008728) (lf 1107993268392067114) (lf 118208171548823)) (node (lf 16980091053) (lf 9371909859828724056118) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356811) (lf 7231754255613330292744) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099197104318) (lf 9224263827654508593166) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104910) (lf 7822176177757792567324) (lf 9076897073632771997770) (lf 8191210140627843104910)) (node (lf 14430101703) (lf 1125988426656464904) (lf 14430101703) (lf 14430101703)) (node (lf 1827025) (lf 9224443968341068857352) (lf 1827025) (lf 1827025)) (node (lf 3195179) (lf 6125057705276382412822) (lf 3195179) (lf 3195179))) (node (node (lf 11879686309) (lf 6863008537417445982238) (lf 11879686309) (lf 11879686309)) (node (lf 114912858267791) (lf 1157560354231730198) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554572898476) (lf 7231871351402665394188) (lf 138554572898476) (lf 138554572898476)) (node (lf 3424613) (lf 84665751126042) (lf 3424613) (lf 3424613)))) (node (node (node (lf 3154370575) (lf 7600815242275805528080) (lf 9224471005331995918372) (lf 3154370575)) (node (lf 3825639449) (lf 9298059828740921819182) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 891820483057057825) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 9076491716680959082510) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673631771) (lf 7600842268271616311320) (lf 1126015363751493674) (lf 32437673631771)) (node (lf 12819292319) (lf 9371927876426256826426) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 909801896485748744) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 84665214124052) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 7896026204447548293148) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502109321) (lf 945844441829752844) (lf 119310502109321) (lf 119310502109321)) (node (lf 958533) (lf 675616911396077580) (lf 958533) (lf 958533)) (node (lf 3350935) (lf 8781397859094644441110) (lf 3350935) (lf 3350935))) (node (node (lf 855780697969049742) (lf 7822347315643144585246) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 1157516374705487908) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 1125976880844193804) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3309943) (lf 7748515301152875118618) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 40134926082057) (lf 3359103) (lf 7748380198661611896868) (lf 40134926082057)) (node (lf 11879653521) (lf 9297978760649094119464) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 1157532867514368038) (lf 185823505580115) (lf 185823505580115)) (node (lf 8121131061) (lf 9224263826554996965388) (lf 8121131061) (lf 8121131061))) (node (node (lf 82209907429036952849072140) (lf 9298086833846011674640) (lf 8781532975879558823974) (lf 82209907429036952849072140)) (node (lf 67623924949035) (lf 9372026949020989390894) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384981) (lf 1157562556476244038) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 9002758783581515202574) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 51129237069837) (lf 7896134288639582126104) (lf 1098993765584617522) (lf 51129237069837)) (node (lf 1548449) (lf 9372081009808703979598) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 7453223270889304653832) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 111055640805396) (lf 3162391) (lf 3162391))) (node (node (lf 26940786663433) (lf 7896161312436369653788) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 1157540562485264398) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081609) (lf 9002686724887965515788) (lf 16712081609) (lf 16712081609)) (node (lf 3195211) (lf 9076680872263355498518) (lf 3195211) (lf 3195211)))) (node (node (node (lf 122893) (lf 7822104113566684741648) (lf 909817289648783396) (lf 122893)) (node (lf 134702591025317) (lf 8855401018067335692328) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 107762944606250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 747675606019375118) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1243039680132513813) (lf 8043483061248158040088) (lf 107756703334442) (lf 1243039680132513813)) (node (lf 4094074909) (lf 8043681236124437119030) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 1108019659557224564) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 1098956382189010958) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882915343) (lf 7600770212876601507868) (lf 7748542346939895201862) (lf 52228882915343)) (node (lf 116561924391109) (lf 725162012505718792) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587295) (lf 7305793433487435923464) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 1098989367538040852) (lf 3522847) (lf 3522847))) (node (node (lf 6789194545579406164104) (lf 7822176178857304195102) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 747686058896179222) (lf 1695823) (lf 1695823)) (node (lf 16175161549) (lf 738667307521572876) (lf 16175161549) (lf 16175161549)) (node (lf 3539285) (lf 7748371185964799000602) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112710479126669) (lf 6346391609265000529936) (lf 7748542328248197529636) (lf 112710479126669)) (node (lf 135802505322663) (lf 8043600166933097791534) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 141303753916458) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 8781325797102559870990) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870386419859607) (lf 6862945483724127797272) (lf 1071965570347876394) (lf 963870386419859607)) (node (lf 8523341883) (lf 9298276005921082507318) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 8781280757807751200776) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 9076707889463073259534) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 9371702679952213475356) (lf 9224480056511715786868) (lf 270365)) (node (lf 48933166964745) (lf 88520081440780) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 6051171644292049518604) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 7305649325995941199894) (lf 3506477) (lf 3506477))) (node (node (lf 11611185293) (lf 8855256897381701435422) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491851) (lf 84665214181402) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856700463) (lf 8781397853597086302220) (lf 62129856700463) (lf 62129856700463)) (node (lf 3285391) (lf 945840589646413850) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961593105864873607183) (lf 7822203192758487072784) (lf 891803990382428198) (lf 9961593105864873607183)) (node (lf 8120639513) (lf 9150512897748741242926) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 945863679390810145) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 738668407570071566) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6107160603) (lf 9297942723055982067736) (lf 891820483057057842) (lf 6107160603)) (node (lf 9371806279240076607646) (lf 9298113886230101524552) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 675614713715015688) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 1125984577425457172) (lf 3383707) (lf 3383707))) (node (node (lf 12080971941) (lf 7527109337371195686940) (lf 12080971941) (lf 12080971941)) (node (lf 1663051) (lf 1098966829160628236) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 76968632680460) (lf 1958119) (lf 1958119)) (node (lf 3473729) (lf 882787994900447254) (lf 3473729) (lf 3473729))) (node (node (lf 1450033) (lf 9150566932148176764958) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 141298250367012) (lf 7583965257) (lf 7583965257)) (node (lf 1657395039200477232) (lf 945832893065084940) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3449251) (lf 9002902905366661087258) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p29977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48761568abaa437331462d829f18e1304602986e50dd22b843758add0dce2b8c36d85670ac217dc0b681df1496175c10482c503a60ee43ae845b0df22b4c40c861b09f61ac22fbc6e50dd22b843738ae3064e0c841268aa50c3a30445dc823318e117d62fb856f0be92e065c0804318b548662b3832d064e03bc00180f2a42f04dc4be474f8c261d3a403cc9f078232f23a2c6eb0dce16c42e74025804a1d14380c8070e011d3e37386e50d3a138437646f18e9e1bc41a6521584a24622909c32b0632003c00481f6a42312ec20f49658dca14ec2b64219843205dc0df496192c20af415c896492c325841628988a407103490146658ab21b94332520f863215640ab520d82ce04ca905c7fd0cd948260b382cd05da0cba8f7d1ef09cd481e03a8073119148163058574a4070cec1be5201894e11528f6c4070a5e47dc8f6856d071647fe2538344a3fb15642ad832ea3f7183c13451f9867614341de51f78a0a141c1a251f591a201c447b51f38ef60c3a8f8c0c9120947b620391ed0ad947be215842d0c2613aa8f3d1e7061d471e33091c70cbe18441aa8480a3db0d9c1f6466587da0fc42dc85f08cc319842b88664a3d70a7c11547d58dfa1f528c8c18d04c91c868c88720a3d31bdc3fe4a0b94420ba450547d182ce145403181348f6f20543db47a58df61f442a8475f86a600521cec4ff03a60e743af87d30f49479e3bc881f9042207a8f2c38b09cd478e4048720a3c320543b751df854242fa8eec5b30ba9476e2d985d29827304c60a832ea3b305a48e58567065d475e3078574848b05dc1678244a3ab16cc8e840eb82d203aa0a9c16502a5474e2d98574987330ec61c832e9833306460d832ea3a316142ba51cf85da0aaa8e6c421234f469c39051cb82d203c28e4c16505e2054a8e3c58f0b1a0052379c6f3030d1d1e8d38746a35711848d5834ca38b16242ba46c78dba148c36351c38b0e15d23b9c8210ee5470636e86c6a37f0c3c3f487eb0efd46f640a87e4a3771eb4405c7f310151c8e1b483588ddf1c8c377874b031146e63f187a790421e9a8d9c74b234b1f7c391519983da07cc5ca518d8ad60cb4195806101593256308918c8f2b1f1c3ca46f38e9e108437987b298d71d043a24c698de61d3a3b4c74f069e1bc637987968ddb1da42db81830dd61ba437386e50ac21564378860f0b0e1a7434f918d0bde197432f84b3052a139c1df845d049e0f6c634822b232e1d9464a86ed0f1e0d3a634cc6b235a31a2385c8090e1546268c4818a8de31da42db86eb0dca46cc18c87690b6e1b9c37283210de2469264ec253230e46725f8c6eb0dd2169c2d4835b032e0d2c0c38bef8f2a1f1c3a646f1877e2fbc3b4919907c60f6c64e86f117e2011c5d151698afe169a378c5b70dd61ba437386e504a646e4376876504560a5434f85710be207940c5874d0de21e548b4834aa3731bac37487470f1e06241a5819706b616ba64ec7690dd61ba464e8be704a646e48ce87650dda15fc2d4874715bd46e614e8c46a3330c643b485b70dce1b942b085590642466427351b7a3520d3a5f7c7690b6e1b9c372832106322fbc63591998c2646628d8c57f0ae92fbe6398769236e2fbc20b85610ab212cc8d884e6a36f16dc8dac6eb0dca46ce2bf85eea3630efc1ed8c69235f117c8d6c34f235710848d4c78f234f20243d54bef8ed216dc37386e517dd469615586a08f431fcc3d047698dce1b942d9876917df2fbc350519d84a608aa5f5c45515a51da65f587690b6646743058c710aee319a5f5c5610ab22fac27385b323431bac37391a0a3470ea41a2519b8f0e1ea238bc8070e2d1da62d986e70dca1da42b8919a958f17842ee8ac6a33f094c22f9196a2db187430d8cc1845232ce8ca841e99331f1c3d84bef86420c6415547af8fbe1eba3b4cbeb0ac2156427385b303061bac37486e70dca0c9c18c919f0c16183c1338769196632ac658825317de325464c8ad90b4e16a41ad819703121d1c3a686ed0de21d943ca8227069a18743228ae299331bac3738c818716173a56cc6eb0dd21b945708ad90bb62b225f7c6eb0dd215dc6408ad786d2169a3b4c18306320c9c13385610ab2139c25986eb0dce468c3b48bef198232e42e7838b15ae45b48cb829d18b52b5e66086eb0dca159c2ac847f1932117c56a8ad70bb62b128b6c46300222f4a3b4c5610ab2139c8d1818306320c9c13384b30dd61ba43b486ef0e9645b256fc19703111da637486e70ed21ebc1138adf083d468e1298cc10dd61b9c2bb8c8b23430e9c2e7519f8b66467637386e523370c8418c919985561a7a8cbc421045646563d887c70ed5464e0f9818aa32320243b2518f99760f0464e518d8dd21b9419383190cba197c23c826497d713745f54adf8c42189c56f518b831246263a386ed0eca08aa8c3c18b230b459c3b25183844e1d943768747031146061288bd68e83201c3a0517f845a08a28bec6eb0dce173a8bdc7df0ed145e601780aea2ef30242bd8c7ca2eb192c5504b1d8c922c725f5cbeb17c6013c6264beb809a01445f5479fa2d61e7a3c3c8070f0d45ce37486e508ea19728b8c197030d45be37586e90b4d45b60c481970b5145ae404878e8eb31fcc3ac44778ae611dc218516986b6169a3abc75722cf20243a3516587820d3a8b1cbd103da2f1a8b0c1ed0315) (ReplayFast.packedGroup 6 0x1ba4599827f093a058402986db0002000c0038005047a028c38786f70e561ff40e780e6847b1b9437586e90ad615641fc8b1b07e215fc2d441438dca1bac45586e916664864495827f093a058436d823d02860ff41fc8401024e2c6c58183530eb6291c00c80e9167a1cbc001800505811d6e37586e506a61b9c59a86e9166615ac2b38559006a49141be92030b3a02341d48b2307d6186c2f8916f177108f637286e90dd62ccc90c892b04fe12740b086db0406082c1038a9f148e29440c7823d01d22cf43978003000e0b0637d8ba71006073e92386430cd9050e37286eb11561ba45999219125609fc24e80530dce2cd42b3856106560c9c9258017003600645818a47249a06fc11e8a5100d201940a186170c36288459141438642158419681330dce1b943758b35058a05b43748b33243224ac13f849d02c2014c36d866f0ff61ff40a18bad0dea1bdc503875b0efa04140e7830f05362be211ec017064e0cac37286eb0032291c92681bf02da1ba4599827f093a1b9c59a86db05820864556861d0ede08f2926c6eb0dca156419683190016003c0c78b8902b22a7c0388a0685831b9c37286eb166a1584196832706420b1c16082bd13662ab457c813304320414005818f140e2e240388a9ea497058407480a324931cac3ff870e828705843fe88030dee1bec387877d0e5e027c187814301c9491e37586e50ace15641938319090e09b459480c703d11ef637d87bc86ab1bac372856b065a0cac1ab800706aa2c6c0578b031156006c0398b3aa48b1b94375856b06560cb405788ab0ace15641fc840107fa2c6c581812707da0ea41be47718dfa1dc2921c1ef1855490619683270ace03ba91fc461165148f63e9872ea47708142ff4c25984a311c0f68c96a473310464181ed183d48de1638128921f18744874ae198e230bc193831917a6099457052358dd61ba437386390ae617423e4c8210f9148ce39587ff0f9948c637c871081a7159c2ac832d064e0c6406991cb00020562917c739028d48b63f1882190421ce2915c57f0be11cc639887b8a453194c913c7650fe320243f85225835a05fa911c41d232a089a90bc6e90dca485a910c6e90dca163432f521d8dd21b94193831904ca099c304858d242f11f432e51bd8e9646068bd8226a2df15cc31c4c118dd21b9c3728b370c922caa5f5c5510cde47a43e64b819546177c58f4b0d86560c9c1908319000a003c8ec4b0b98e646046194b098dd61ba42d74b078dd61ba42b5856706560c9c0df837d0b0a169a3b7c66f0ede20543fd4aeb86f20d020d9c6eb0dd216140d985a895c309440f44add8dfa1c52569c00304c92b0e37486e70ace158431d86410c1a114a0e9c209058a074c2ff91bd0eb52aae187877d0dee1ff43374aa58db629e63fd866e807315ac196832b007202c2533c6eb0dd216140d785a89333099c3a2c25303d1049e3a281270dce1bac2eb86e914ce05dc2e7856f0b511d1609386e70dca1ba45868b0f1556266430e8a670e8a05fc0d78cb918b61b94195831903f230bc0f68a7894cf1b9c3758a670bad266637586e90dce18ec2b985ce91371cd440a8728824f1ba43728b0d0dce2c3c093861d154a2aaa093c6e70dd6175c02986e516161b6c2b5855906560c642e787450b6616d4093899900ba226c0b1820f080617fc3f686fb0e26027c03781fb07de29e403a8b06824f1b943738b0f0db615842ac83210632057c28182c70d62206c37d8737024e03d415884eb15d603ec5844ac18df21fa2552c6e70dd6175c0ef83270642185c1264a6786560c840f147998fd61e623aac6fd0ea9292e0bb824c94430cec22d488f8f0e1e321fdc66f0c2e116a0f4c3fb0dca1ba457086eb0dce159c2b085cf03d2223c24a849915a62b0419d845292fb083c20185fe921f0b04358488f83d21bac37383fb0b9e17443728561065a0c84447890f12fa018c09b490f8dca1ba457086eb15ba1b9c57186db0ace0cb41938503058e1ac43c58813060a09f413f86f51442243c3f280f30bfe00ec1ff8ac0911f1b943748ae10dce2b8c2b385610c2e186c5f5478b858e140c33786b10ff6152640a881283d31bac37383fb0b9e174437286e915c22b7457186db0ac20cb419081e9144209f4106878b149619bc3fd87fd0dea1bdc40987e70bfe152420186b1111e0b1c030921694971b943748ae1093a4864487478b8dce1b943748ae10c322b8a0f4c6eb0dce0fec2e886e9064e0c840f4860d0c7605dc12142458f8e1e2a0f4c6e514961bac37383fb0ba20c9c0f48245154907a637286e915c22b0424c86eb15ba0ffc3738ae30db60cac18c861d04f219bc2d385850afe1ff46178cb90dee1f9c2ff81e903f2299a525c6eb0dce0fec2e886e50dd22b84571832706420c64525859d0aea184c1228aa50c3a486c90e4a4b8c1a16742ba47318ffe205a2fbc6fd0e610fee19083fb064e1ba42b986e70bee090c31d43fb8dca1ba457086e715c618641fd816d0dca1bac56e86e715c61b6c02981df1496082416281d30eb61d7437a86f90fca206435885490bfd0fee60885b50ae615bc37286e90dd62b743738ae30db615ac2b0832d064204dc4be8503058e1ac440986f50fca2e0431c916f23f2175c561817707f6288490fc20d0bfd30462b986e50dd22b843738ae3154a18ec30e8c111701)) (q (ReplayFast.packedGroup 6 0x1b94375832b06320c8419380c123b224ac2b5832d006a02c445585670ab22c0c00d82c1169a120491f8b4882871bac37281430a322ca404b80c10ace156428d8b1b06320cb428f8a0702b20f7424084170dce2cd4281803901ea0dfc2a2806f010e22ac0478a9f04060c0437f87c1098a19f4259811502220c841564301812e030437386e50dd62cd4163850302be0cac193832106321c3439980a1024a005c07091d91255050e37386e50dd62cd40a18af90d060c020a1c1430845034e2ac80c106320cb40ac86eb0dd21b942b380d3001a002c49584810cba491a211c32106320ab21cec327063209942c78268860300e407a837f0dce1b943758b35058e140c3748b330db60c9c19084c30f821bfc40886ad0c2e18741238aac828712cc04b80c10dce1b9437585670ab20cb419383190b761a74307861304d2120c0f48b29018e0e6201cc09701821bac37386e50ab20cb4193831902aa281c01c8b2f01f21be449580c303d2050c5f985bb23f61a720a1c6e70dca1bac59a8321063219f434181428073025c06086e50dd6159c1968327073200e437286eb0632156404b80c1065a055450386e70ace158406280c3165207a4180848f1646108c27484830b76196c34f43018dca1bac01c839d06022c8c247c0b5175100e637286eb0632156404b80c1065a05545038321027a03dc57c848f16461be449580b5007219f415846f9812e0304920448f8dca1bac18c8559012e03041968155140e03dc57c839d0ace0c9c1fdc301073303bc49543018dca1bac18c8559012e03041968155140e159c06280c3165207a42118301090500e637386e50dd62cd4163850302be00d43748b330db615ac196832b0c3612543568813102e206c37a86f70df61ca43e587b90e6e154422092370732049c1c58b1b07f20fd44558b03016200e401b8017148e24ac13e80e8873b0c8418c85bb05610c062c0865b0ae9025e04b86f510261b9c37286eb166a0b1c28186e916661b6c1938321121e1ac45568617048d026637286eb10261b9c59a82c70a061ba459986db0c361ac204bc6e70dca1bac59a82c702be00d43748b330db615ac2b38561065a0cac39487fb012e2ab490c892b093a09fc07380e5002e02d40588b231156006400d8a47160602640b6817714a2015c1fd820706620cec09383fd0739026636d83270642093430b866e812f1dec39d87290dce1b943758b35058e057c01a86e916661b6c2b5832d065609e437c892b0e22150c247849916522c0c92080d701b6281c0f482e3061e052403780ad1156026437586e50ace0c9c180820b012e291c0a4803b140e035c8e540998dca1bac3748b330e221264581848f1652150c39486f9125609e43bd873b0dce2cd4163815f006a1b6c5b280d701b6281c0f482e3061e05241058099148e00ec59c47118dca1bac3748b3304f21b9c59a861d15491be613c815f093a02cc07245f18fd61d4a1e3c6e90dce112c3068638858b1ffc39542af84862b0a0e7c77d061d050e1578af882671bd453c408d8b0616a2045c5b10bdd02062d885f0806b1b943758035011200240058083010a2a7c2fa808122c62f02040c6e50dd600d490c892b01120204503800b00120c9c18c80c304ca07a2044c6e90dd615ac196832b015e00bc01685ae806b1b9437586e906560c6445581cf0112005c0008003000e001401a8b030802022c54f916903f9022e37286eb0ab20c641968159140e1ba45999219125609fc24e816100a61b6c101807101462e2c38792470dee190c90540898dca1bac455921912560b040448b030036022c046809d8dd61ba48b4408d96762d2437586e50ad615641f88b5107922c6a045c6eb0dd200240058b41248e16042d34089839e050c37286eb11561ba45999219125609fc24e81610dce2cd436d8561065a0c9c19083c700de0024005808b16360fe404e8a9f0112281c294808d0602081c5288219155a1874059866f13661fe409986ff01ea48ba046c6e50dd21bac5999219125609fc24e816100a61b6c1938319013e1c3c16286f705c6023204ec6e50dd21bac5999219125609fc24e816100a61b6c19383190406027c38782c50dee0b84046c7fd03d219b4321826c81170f1c005806f039e1b943759219125622ac16081430dd22ccc13f849d02c2014c3738b350db6159c045808d140e2a7c1738203058a027c04e854507fa0384093814924061ce459186ff0c361fe433742c58dca1ba43758b3304fe12740b086e7166a1b6c193870f0e221bdc37c87fd0efe19bc187861d058a2ab410c8a50878f1b943759219125622ac0e782c10ace15ac1be859d06560c6492283c706aa19921e3c1cf0dca1bac45586e916664864495849d02c2014c3738b350db62c6c3ad8a9f0bea01d41018ba11736027c1e383c10e222e7437c83a90f9e049c27f85508eb70cac18c8355831e07da160c6eb0dca1ba42ac832d063200440068159140e160c1aa85a716520d4c0628b1b00e62e2a0e7c6e50dd622ac90c892b02c2014c52380190416073c58482c10dee1c3c051809d07f201bc58d835324890b0610580190dca1ba43758b3304fe12740b086db0e561d443fe80e7018208f40d2866d0306190c923423d8dd61b942ac832d06320d4c0068b1b167605640398a06839f1b9437588ab148e082c90c892b0032) (ReplayFast.packedGroup 6 0x2f245e0872f04a61f4c401866c83fb16340fe442383c60ef42eb435586d20d5213ec27d034d0d5637586e90b06169a10cc621048e2aba0fec61122e505161d48066813b1c543c2879c812b137c23f40898dce1b942ac8319065a02740018159141205740028007002e00d43748095160a0ffc37586db0ad60cac04485af115a00c4107892d043217f42ec83f103fa051210cc6e70dca1ba459b827f093200d41ff86db0ace15643f487ed0fd61f4c400872d0f3619b407383610c86119c211409d8dce1b9404a8b05065a15ac2b3855906560c9c18c80af115a0864009801101e205644968a0900362cec038809d03fa2a8a10cc6e50dce15ac195832d015e22b404a86eb0dd2156418c85af013a0fc40a2818f03f9051637386e5163e00d455185df09290256375856b012a0d4c10c857f0cca1bac374832b06320d542d440958dca1b9c0a288ad163e02542479213092b1b9c3728b1f0dd62a8c2fa80751741123e37386e5163e123c04a8145115a1bac19685670ab20c9c18c80f102b224b4504807316762e8400c85f50eb62922247c095006a0fdc37286e7028a22b410781630db60cb42ac8319002e000c0ac8a0900e617f405084658fda05563e98712828b0cb42b5832b22f1025637386e5006a1ba42b3855906560c642ec85df154607f45868193001e0014009892d15c6471c0aa40838dce1b943748b37006a1b6c30b9219125a058413f849d0cde1ff43ff870f0fce02540298083011222b410784030bfa028c2ec801b00322c145248219163e1d6c0a242198ad615641a983f08107025402986e70dca1ba459b8617243224b413f86db093a19bc3fe87ff0fce1c3c0b0803500de048c4568083010a2a8c58f820507ee177c2fe4123841e100c04f40958dce1b943748b370c2e4864496827f0db6127433787fd0ffe1c3c0b08035065a159c2b08327064204dc4da8465115a083c201848f012a01bc006800b013e028402b8059003600645298b0f160a292410c92030c81025601a86e50dce1194456820f0db61ba459b8617243224b413f849d0cde1ff43ff87e7080617f42ec856b0ab20cac18c8123012a004400783f103fa2e020a2c5df154502560a28095171203845c5414596c203845b241238dca1b9c23288ad091e00d420183210ac20cb409b89b50dd22cdc30b9219125a09fc36d849d0cde200c3e9872f0ffa1ffc3e681610ab20c6459d8b39167a039c09180c10aa205640a28a08891f00d410786db0dce1b943748b370c2e4864496827f093a19bc3fe87ff0fce100c2fe85d90e1e0584196856b0ab20cac18c8017000e00140018001014205641f881fd14122c7c03e8aa288cb0cb42b5832b016200040564423890e2caa0aac48702a90fee30483998b0215d2180c3530b4d0b06281923705821ac20aac6e70dca30440aa8b2a824b140c16386b1024a0b0640d823d8fa61cda101c6090ae9023637586e9011905560638bd6813302644d7898b0202253204cc09913da03e457b41438b0615d2093c12702860a841518c3a8287319414e8c7482671bf439f412797c62fcc14f8be481a746fc2ff409981f603dc501403986d20d0a01ac6eb0dca15841968321006a00e409b89b2812f16cc3504039806a1b94375856b065a0cac19383210632025c060809901624764455892b0072049c02c8b3901c22d8201cc6e50dd21bac599832b06320c841938097018202648ec892b0ad60cb401a80b1115600e43738b3501a604cc30d861d16462ab48fc8b031612006c59c805714962942099c6e50dd21bac599832b06320c841938097018202648ec892b04fe12743738b350db61e2a069c56b006a00e42b083bd0dca1ba43758b3306560c641908327012e030404c91d9125609fc24e832d016222ac3738b35058e140c0af86db0ace156430b83c70d62204c37a87cb0ff619ac32184831652118c2328b79169a026c2a840998dce1b943758b350dd22ccc36d86f91256127413f80990c2e1e2a04cc6e70dca1bac59a8503058e005c0698b2302661be449586e91666127413f809901662ab41938321048d02660af8098826700e404b80c10dd61b942b385610ab20cb4193831901ea055450380f701f22be459784eb0d360fea069c039012e030437386e50dd62cd416385030dd22ccc36d85670ac2156419683270632186c24a80d301ea055450380f9165e13ac273867d082e1ab440b86f70f7210fc05a839881a71b9437486eb16661b9c59a809701820b1c2818567065a0c9c1cc849502be09fc05a809981d2226c0924039813200e437586e502862cbc26f809701821bac37285670ab20cb419383190002001c0ac8481140e2ca4062839881331bac372809916461ba406985710b4e1bac3728099164608f437586e5007203d404c8b2301a61ba4599832b06320c84193809701824764495827f093a050c59784df09c61b9c59a82c70a06057c36d80e1024a1cd437a87fb0cde19b430b86430c29026637286e90dd62ccc195831906420c9c04b80c123b224ac13f849d0dce2cd436d861b02660262069c6e50dd60cac18c8321064e025c06091d9125615ac1968035016222ac01c8143165e137c2b38559040608f400c8a470582167424080d316520314503423d8dca1bac2b5832b065a00d405888ab012e03042b38b39047a016490181268407))) (q (q (ReplayFast.packedGroup 6 0x1ec662383c918a91e3e3a9832b063201bc0fb807913991df626f83948c8f191c52c47618c362a22323c6e90dca2a0c3238a7e8eb71e3c404876523391d5e1a786510f261d3e3ef87f48e771f7c406441b8b06161420d46c18d822c5a20dc58108351cbe39d872f192d106e20d80950092317a20dc5670ab211fc04a806f06560c640fb857f0ea6106c024874e8837192412785590ad6025403783f10ae215bc37586e90dce1b9453e8a8b15222a3c54685db1856325c655818b07861d3465187c7072a1ec4259841b0866186c31c8cb88ea71d4c0f581f318a91d4e9218c1a8e9f314c22f8c468e770f141e48c928e6b222403889dc8e5f0f0c65145fd8bfa2e9201ac6eb0dce00d4596868115e11cae3f987da8e1b1c3460246ff8dfe2fda388c6bf0d191c362bd8c788dff15ec60f46fd981a15ec64146ed98ea09445ec46db8d0246222c8c6bf073b1fcc3ed85e483eb07d439e87d30ec1025604a8591172a16142c186e50ae215bc373869d06560c64193832118321bb42718c4d0ad6156462386db0b0e07e462a83eb078200241ce46db8dca15c42b786e706560c64193832118321bb434e84e30afe1d6a2c8c5810b0a1642360cac50c8e2c522c8c0950b22160c2b786e50ae21b9c34f869d096615fc360832b063207e4375856b0ab20c9c19082670556138c1f580090d3607a4563875714b2463c65346c1852a30ac65d874f195631b4129919708be003464b469b8efa2f0458582551839164637285710ade1b9c04a869d09661a7c14a832b064e0c640fb8b8f17461bb43a784e3173e2e7439586fd04ce2e5c5d08253232e07b4386864515b102562bf80950b02161462a8c6518be1afc3b741e78d1a46ec21040958d8215fc34d832b064e0c6404a85910b1a07e413381e7001a17f618c832704ce2e845c78ba3172e1afc3a241e78b1a16442b785670ab22e943a98cc707ba19241ca800909be120a04ac5850b021a6c2bf86c106420c64156832b03f21cd437f832704ce079c04a8c73053e1b6c2fe40958ace156435f8649012a1cba0f3c319064e099c195857f03f20c8415686c10d360dfc39d81ed0d7e2e3c60e871103d20a7c12a81e717820e2c3bdc14b02251cd65d287530b02159c2ac83270632099c663864908fe137c39a46ff974232f42c083270632099c00486fe8e67118421046ff9976159c2ac84870dfd1b062c2858106560c642bf81f906420ac434d837f024e1dec0f386db0d8201345ee47118ade45f236dc56f0dd61b9c3728a7314e219fc6408a6a8d830c6419382670ade1bac373873b03da31b41298c810e65079e18c832704ce1b942fe873b03ce30ac35f871115d917f637586e90dca29a45398a6f14da295432385db1975079e18c832704ce1bac36d873b03da079c636825303d22adc55886c107ee17f48dc83ca8ef730d43a9877a8f3b1f1c3d884208efb2c2c129825717911dee6638c9d18e91a6e34d8b950afe16142c0877a873b2f1c375832b064e0c8418c8c39073a09440f48ac714b11dee2c1875a8edf317c1958319064e0c8460c899918711d6e62f832b06320c9c1908c1918aa31342b585670ab2311c1f583c100122f1c243826d04ae119c562469b8d362e742c285810afe328c61381ed06560c640fc8ca70b061d5e2b38559064e0c64004848704da192234dc5810d351d4e65e81ed18691a6e2c2869a8e731afc2f246498dd21b9432446ff992e2f446368467053e0954559469b8afe1bfc37486e50ad6159c2ac832b064e0c640fc87390b060fac004848704da1d4c3ab86498d361924323864514b9192637286e90d3607a43248a908eaf0c9c18c800904da463c5858a588ea70c9c18c800904da15642b384870e763094372832106320ab43a981ed0e221afc60e829f15d91d4e6158c6d17a2094c14f846715651cfe40487d88e7732ec0f68c328e731ba4372856b0ab232f461a8cc703da160c1f58c9f100e29fc54186470c8a1cde3b4818a8dff0cac18c8ba50e562e845d181fb0d7e1bfc386c6e50e1a2a0a39ac5710ace156421881130296121a399c6e703d22ad433f8ab88e5f1b940418a990d0629ca396c5db110201cc4e8472b8ad6156437e83ee8e2b19fc3428ae88e2729343408a4e8e2317842ef80348e1f2fb41518cbc8e1b0f042c18b9a8dff46642c28b8e8dfb15bc2b585590dfa16241f646fd8dd61b9419583190bea17bc2c581f68df7057c05a827b01d11be6371921e826f15a42ae82d1026d1bde10d80ac8deb14c436c46a18a6e11fa34dca6322ea2a32336c757039119ae20a8223015d199620685070ad9196e37185fc8c2b18dc28786ba8b3b059c09b4519858e1aba280c53f05fa1b6436b84c58c1e036e2c091d28113036c1428088894b128429a84070ad9123e2a887c9029104a60b180590a0204a210cc15f0586015c09440f18aa248cc0724089894a03ba041c0890002020c19383210dca1b9c2b380f10ac2116c59286e9166e086437286e7065a0c9c2b380f3125a020c0448b53177203840048bd281e3022404186e70dca0cb42b3832706420004005800901e224b41238ae1091e2abc11b8bc901c22d1a24ac6f10311123e37286e7065a0c9c04480090ace0004078892d00160d543748b370ab20c641328ae3091e031c5958481090e160464a448f893a09fc0b086db01ca) (ReplayFast.packedGroup 6 0x30621b7cc650d7e317a157c3310dd61b9c2b985d10b9e15ac2b0836f077a077c1938321055d0dbe37386eb0ae6173c1d786090c161bf4093836f170e010c632436f86de1f540218049001a2d721b7c0950dd61ba41958327011a169c1b78013037d1f5662f86bf14ce1dba37ec6eb0dce15cc2e780810dfa328c1d78b7d0086315230ec6e90dca020c598861d0c3632cc113472f8d0245b237ec0810dce1bac2b985cf0ba21cbc1dc81df0df91cbe1bf86eb0dce15cc2e781270ad615841aa83bc8e1b0d442d341278fa2049c211c081065b328c0288c54824f1bac04a86e90b4e1f44373832b06422ae4093832d06f2108c53381e30bae1f5491a805117fe15e462d4423824e2ae4211870d03da01145b7470d86560c9c19083190e5d108e3868ab908462b0e195832706420c64376872f80a23062386c1911571108e1e0819087d707bc0f68b8e865b1ba437580950b52169c2b5856706fa06ec21141278dd21bac04a85a90b4e1f44093832d037600041bc83eb23321cbc38646ff8c3633121f5c6eb012a1ba42d385a9024e0cb41bc81bb0dfd0cb637586e70ad6159c195832706fa06fc1dc81df0bad049e55c86e90dd602542d480810fa21b9c0d983b90b9e15cc093819180a2311a093c56b0ab20fac04a86e90dca159c1e08191001e197c243812706592ae63e88c4d157207bc0f68b9d0016309a384c7090f2d2ae63e88ab9189a324c3978c27001601245ce472f8dd21bac04a85a906560c9c0c186ed037e00043974ab9989a1ba437580950b52169c373856b0ace06ec1be8ac30bae0ee455c4ac383be2ae60218b74956f2b044134ab38b664812211c6eb0dce15ac2b0832b0642108a558c5b5075e0e423e8c7d10b6a025437586e90dce15ac2b3832b0642169c2e885cf0b520df41d781bb03c5020604a86eb0dca0202557c5b5072115460b185510f9648c416280a1060a03a2556c50509d500ee01d828f01e52a9630984e1085d2a8e1ad85aa953f19a43284a998e1e089a548c2f504d12a3603a80a08f3710cc21647758f361dd2545c5b723612a0e2708a0294fb0954115480d83962032108c2cf04220cba53ccb7916ee0cba539c253044d29c621b8f1694df08b40bf4a6d8e9e1d2a535d1e90cdd29a6231825701a1297622f834c94ab479c3624a53837208fc0bf4a5188ba1072527c44b085d292e1bc834294431a8c34f82f90de909be143867a84d709bc189826a8f330da41a04291852219ea0dec1bd0cf50d8e1b187990aa128261ad834089a71324269856c940f112c2164a038c2610c24f6c22d044d27768b5916493a30d6c19e49cd8d7a194a4d7c5b7240926661b4833c931710141a0497d801a0044729494d84ae062a495d1e301a1243e39e830e915b0d0c1a0849f0a1a15b2455c4a30cf5226e2a487e4902b0d6c409c433068520360cb817c901306b40bc480786820d141ad84330fff0d34366d1a908390aa6219841c854f0a9c15446b58c1616dc35286a30d9a1ad419747fd847e06ac0bf47f9844e02dc20e47f5882202ba154c2a9065d1fae1db83448fbf10ec11b92228faf1c3c1a647d3844e1c84067464d8d7a19323e7c65b15821542396c5e10e590b060af82c08f171b7c3c5472f8bb21cba280c6e50a0104960af812483a71b7c0e947cda40e47d237dc4970df5146636f85188f8f1b8c91d47c585064642337c6e10cdd1b0e36e86c28d8b1b7436246ab8dbe1aaa051c1630145027e0b1809e8bff1b8c2ff40e982c203a2072c16101c9039e0b080e68d5b1b7c35646b18dbe1ac2354c6df0d511abe36f86ae8f371f4c3e247778fa61e6a39ec7d30e791db63bb876c8e4f1ddc39347098eee1c22392c7c70e491c763e3871c8e0f1f1c383475d8fd61d722bec7ff0af91ee63ff87b88f8720543e147a3902a1e8a38dc7df0e351c0e40487028afb1f5c2be45518f9e15423e5c7cd0aa11e063e58550861f1e04187477f8efe0c3a3f9c6e90dd602542d3414782ba051a050c163014105260ae81488fd30ffc37c46f58dca1bd230ac6e70c291bde0b586f68247058c09147db8dc625f23ecc095242d1f562539202816305ac05840ab82d602aa057c16b015d02b60b580ac8263059c098412f82ce04ba09ac167026905660b2815881e705a407940ed82d203b2077c16901dd1f462da91a08db31b9436c467b8dd219ea0abc16502ad1b5e37286d68dab1b9436a46bb8dce1aea335c16b0cd502260b480888f930b543e847518ffe1d423c1c30f0aa21f543c147798ef20c3a3c2c30f0f0a1e0a3e0c4b3083d1ec622f84bb235906ce53380950dd61ba42d481b3160d1e3e30685748ea7100c2a887cf0fd61fa44be46c18c2615d2093c1270dd21b94360472f8e5e0f045ce470fa2d61d92376c09517e1191e25f841e8c8b093c22e87368837119c1a742b18dda30d2093c6e90dca049c58e81e8824f19143258ac8812b161409385830129049e20d85710ade1b9c372832106321a7c34e84e10555025604a857f0ea615642b5806f07e20cac18c81f7083615bc37386e5064e0c8415681270efa1cbc5418a8114d21a042c08cc704ce191a093c32106320ab404a857f0ea615642b5806f07e20cac0fb8127056229a2196cca700a2317a158c0950562327c1e48cbc85631ec4190831905620cb4037920f0f1e1c3c15183c917cd)) (q (ReplayFast.packedGroup 6 0x31ec2bd8c06954330fc2bd8bfa953708cc1144a97952e312c0268be8952f013c0288be0952b19c431d4a938b0e2a26308857494ff01440218b7294cf2db40228c4a94cb0b140e74a638a560bac0a34a618ce216b252fc1df0301296e1ae81f88ef7052c3bd8a598216142c2ce49df8b520a343158246939721b4061884093930a040bf4989841e100c32d4489a4920282242c4890aaa12123e5c07105ce052227cc3fd09f21f2a49bc53f02b124c68e482f102ae11cc299843091e30ea41a041db83ba075c15941d583aa076c159461585a6185245ac3dd072122b62c285aa901b163c8eb47f38b720f8c1c847d988c21072205c40b0a5e0fc23eac3af03be01a23e8c7d10faa0f141e4910c8fab445c1e1910e8fa33af475c83c11d751dbe0d7828d02fd1d861c8834507260d04253852f0a0a101c15a46eb8a5a1baa3a2c5150b391cd6288859c8e5f0604144817c836f06dc0bf472d82fa0b3c0bf470d835e05f237fc4bb08411bf620283ee804f038401346ed89ba280a375c4a1078d037617b80dd0a720562374c1af0b0a16b2373c46123591b96156810a8db703441a786b58e4e1e5a34dc49f0ccb14d415a466185aa4832324c5bb072518762db857f2409186e23c85fd8c2210b2104c2090cb517ce1d38aae8b2b12c414980f28adb12c4077456b8b8216542ba456789ba0e4a2b0c60f238515661dc834089a718042bf84a505f617ba252c57f090718042f944518a0e1434217442580da019c10d80ae842318042e94035806a0842211c0350d690fae01a88ac87d300d426942a7806a0a9a1e3c0350cc90dbe01a84a4865f00d48f6431b806a482215ac0350ad90ace01a832e84970acc18882b48493092c18d824886af12cc1aac3bf072906b60d68a00865b03e44c441c9901a0722195cab70cb50c9e1d48aea8643250c06188bc863324dc06288b48603265c4fa80f715cd0ac6270810c855f24c44e580fb139107e623382570929079e4e08a2f00e621e20d9c251044d06b657a80f71359064635f81e6812b137c1c9408d87520e42040c2530e6d00ee0d6817c806b00d40f286eb0dce0cac1908319011a0d5404085d10b9e0ee40f18a6703f20abc1df803b1586064201dc035065602341aa831906421bac37380810ba2173c1dc81e314ce07e415783bf0076079461386ed1925020601a832b063216c4040408d806a079404a86eb0dd215ac2b3832b063216a42d3808d03660df40fc81bb055e0efc158857b17ee1bb460242b1836631e43768c1e811b0234533803b056215ec5ff805118110ac601d82b0855f025437586e5011507f60cb8a6e824f16c42ba408d806a025437586e506560c640fc81f70b620fa42f7408387ba2ac201dc5b5006a0cac18c803b236a02060fd800b03f100ee01a832b06321f441ed83dd03f500d601a85b5007500d601a85b30077020c04a8574806b00d41e38c8f007615ec60a403b806a049c04180950aea16cc63283c7191e108c37486e70ace15842bb8cc50c721fcc0468a6703762ef42298011007630d490e8b5903fa2f6434d81ed01c223c201ac081006a0cb20f4c5490f0100d633e812703d200d41b780130edd00d618c8321064e0cac0f48c39189a19f41568083024e025437486e70dca15842ac81fd244219742728c53049e117425d8035232e10843d9876d044e08b4180861d055d0c062ee835683d30f1c0f4830107d6014465343eb8106049c193831924421f645338264860301448bb41e9824e190c35f8301002607a2180c3270632004c13341e983d2004434d42af8c76486a041c1270026020c1578081078e48e2158cc4100a231f2041c12700260abc09386e90dca159c2b082b101062a8418081fd0c120f1c2124301855e049c18082b1055e049c1aa83ea884b3224228876087d7307c193831904ce1d1463342b1855e1bf437586e90dce159c2b0832706320ac430586130c1e099c1e38c1f18ce322c2288c8904a6296c531861b14c90f1e1aa81268563049c19383190562004413243578d022a5a158c2af024e0ac41e3847d06ae0d5464743c7824e0abc37486e50c92198418043578dfa0abc09386bf06030d5464542b1855e1bf437386eb0ae6173c09386e90dca15842ac830103fa1824330835707d60ac42128a9d153619fc1e38a9318ce0e9c27244258562025437586e90dce176c212870d150110962ed86e90ac2156433f8619152a29fc1c584e487d731c45e98251185d0f1e33f872f179e09446144357812a1bac3748a610bb61c3452c43018dd61ba437385670ab21a6c5318a6506021afc3248c8f090610941e386ff14b50c0634d8cc718e61b6c61942af8dfa1bac37385730ba2173c09380810ad6159c2ac8327063200340088007002646340ac91cb055e184c0fe82690d3617f40f4872d06020fac52c83ef07160d5c21543eb83d200442b38327000e472c00685590632056400986eb03e62b1c2ee8bc106ae0fac56a430186320c9c134869b03d2184c3758425084e0c0439a81f30bba2f041f5c90b018a277a180c1e90dce299452f86490cfe331a157c1270026003415783310dfa1bac04a86e90ace15842288a8907d60c043ea4a89855e2a2252dcacf0bba296a544ca89196210e45dc4a89886e10f45da47d58dd61b945448a850bb629ea1f5c32b064e0c8418c919907d6) (ReplayFast.packedGroup 6 0x288c2d281bb00ae2b9400d8b5682ef082c00c827b0efe17c40d3405782d622440b38983035a16942d0817715ca2bc4389840100ae074a180c16502ce1b3404b831f0ac61aec10c80990d020c0210cc3250ad219ec2c0855b062e0862180c3250ad219ec321831f0ac6025c35d810f035a1b7c09485770d9a156c0b28167062e323435286d7060202620d6c6cd02ca059c0d6430185be1b34469816b02ca056c15e830101ee24ec28c886f1022206440f8ac10d861f6c2a1854513fa19642d089c286031b340b5816502ce215c4a2852b0d86208c413854915821abc3ed84ff13520c042d0823d8b9605f2087c1290aee0c7c2b180970d761b342b4855b064a05940b38317021e27a407d8101191a252c15e84f50c321abc4a488110cf6207c32186a50dae026428e82df0d85043e09485770af20c7c2b180970d761b340b28167021e15a41928329062e0cb430c89870cf608f46098c8d0c3e16842cf817d0b960d0230fc31f0ac61aec30f85b5152d1a962d886010c3f173c1d38c6300a232a211ec5810d9a156c0b28167062e19fc04c82198dae19540934129812e330c18f85630d761b342ad816b02ca059c18b81290b6a16c46528c590dae130415180991306224457a82c70a061ac440c8ac10fb62bc42e085bf0e2601ac02b8b7e8253025c661831f0ac61aec366855b02ca059c18b8c6f054204a42ec857f0c02086425f867f195e026454486d4843305ac0b3898311222bd457882c70a061ac410784031136196a094ccc30d9a31bc150831f0ac61aec2ad816b02ca059c18b81690dae32dc04c86bf0cfe32fc4c1891711222bd42c08575058e140c35886111032206c560823d0fb62bc430f8219025229342e587148c3f15a4192831f0ac602d4059824708aa2a9a04bc61f012e303c30f857b190e187c2d986cd158e013c65240978d9a187c63784c5197e0c942b4867b062e1a942b880970c0216a40d78972812f0c942b4867b0d4a15c42ad831f062e1b6404b8ab5035e16a42e4824702f52ad66378cbf0d9a0c9418b897384ce30b41298973053a316230fc3250ad2131433d831f048e187a352c5b30ab60c5c35291b10db1187e366816502ce2ad457c80fb020224d430f894895f305940b389ab0c3e275407b8970935705940b389aa956b1b3455a8af30c3e2aa255ac16502ce261c30f89d301f225ba4b9c6cd02ca059c55a89d701f225ca57bc45f100d2bb62c785748d1f1a3c2ba46cd82ca059c08786cd17c1293e3068a4e95d31b54571c5b10c0248aa570c58704052b662c3812695ab184423a843094030f8c50449ff841e196a3e7c20f08061f3a4f5c5b123611e0e35f86528d9b010c0b28167021e2d9c54b832b8b6a0c3e1d78392828306ec0be413f8ce2169a09ec6710b5104ee22f81238d9a0d3a040c45f0101046e19586c481cb04f4201820f0f060c3c08d811f02aa48f4091813b01c904f61078141027e04f41878155247a27aa137c16513ca059c17582e3013209bc55a465984f6082c00c830f13fe0554500426f8ad2156c18b865915aa09ba532c6170cdd280608b80a293ff00641058a6501d127a60b28167020203ec341894a930f05940b389e901f2261a196c16502ce0cb245bc16502ce05a445b80f9119927ae091811701c926ae4d580f713fd24ee07b85031401234e0b2816702d2234c07b88be8d0305940b386850d0206b233fc16502ce19fc196c32d13d51c560b281670e2a0c02330c50b0cc100de0af816302ba212401b893a8517118406640f3851612ac0794ad58daa187436c4ac980c61d12058c21b0161113e226844f05692b1e1d38392958b0b3c1214ac3872610141ca4ab98b66182c35986a28a7f14fc36a4ab78efa137c53fc57308611a6e1d4838e88a3101430984510c26280c34d842e94f3110c1a14a678872107a504c5b907290e2e2f9852f0725015602a8a6702ce05ac1c583b900cd1bce2c183690b551b960d785aa871705ac0b3806503be29fa158ca090695015602a838b156e1bcc0048a7900aa0efc15884b3235a11843724a7995721bcc0068a78957301541c58ab782d6059c0334a79988a010c5b840558b6a0152372cb6300862f1202ac6e515620152444c463232d0156158816b02ca12cc379800d000202440f2800b00a91bce379803f00922db2379cb5b00862e4a02ac00914f22adc18b832504da105c2b4855b08fe1bcc21087ab22d6459c4448c3117062f5402a818a911305ac0b4834d11122cfc00e801f108122260b5894d16d22d0c02a801d111129e618b832504da105c2b4855b08fe05ac0b38b7119362f34611846304ae29e2379c4170ad2156c23f8ab919362f3461184630de52ae618b832504da05ac55b84210f5645ac8f19167030e2da45df8b4300aa0d34444801b019d2ade22f846117a91b962c085750562105c2ad85630c1e13a4307816502ce0c7c18b86e480ab05ac0b2816702d20152557c46104a21f7a550c46104a2465a4e5c35b032e16b202ac32100aa272a53cc88900aa25da158c2b1154201340218aaf064a0c7c194831714f2137c5b34aaf82d6059c1d7806695430ac462884df17c201045b6816b02ce051461f857b0faa2fea53fcaa100a22aba158c16502ce0c7c18b8a9714fe01441588c5094ff05940b3831f062e3284158c2b10dc9299e53f8a66955f)))) (q (q (q (ReplayFast.packedGroup 6 0x6362dd856682ef140c28c416b85ea1f120b4c2d5159104a617e853e82430bf449b411f852615b208ec6010b5104662038340821f0f240f9873682030c541918264813f100c04f846513fd03ee277855309d903e6233834c81ef1794395874881cb142435d40d383be05f205bc5df0cb5026e10982f5031a07da04cc4070721025e29886d680d702d402dc0e908821edc39440598a061ac202bc6cd02d605940ad816702d2015c30b8ab9012e016c0bb86e1016e01644f289171122026c24e80990a5601ac16182bf024204641638a4d15522bd431b85cd15de2b9c19b84f90f721102035c05b02ca01644f281670d9a015c55c809b01320bac04b817702d2245c13f849d02d62244370861702b601ac5268207155501ae02d805902b61b340b289e502d6224405b8169122e025c0bb86e104fe059c02b8ab901360264175849d01ca2bc429586170b92172c0d68ae70a061ac41fe81e880b302dc04b805b02ee015c30b86cd11a6127413f80590f1606b202cc6cd00b6056c04b8177016e0aec469827f02d6059407b886f02ce015c55c809b01320b7c069811f0dc2171c2e489f5055e01ac02c8207170a1dfc151875d03a1034e370820f0806034a05bc09700b605dc37080571572185c366816b02ca056c0b381691306215c45f8945093a09fc04d80990a5602dc15c82bd056e258c4d689710b9a18dc4cb89a114d613e205bc0f902ca059c02d89450d9a015c55c809b013214ac4c182dd012e05dc0b488bf04fe12740b588570dc2185c0ad80fb040e083c05b8963023e06b42e586ab132e15241fe84ff0f0103ee370815b155503e60b281670d9a015c55c805b013602644c1894505ba025c0bb8169117e09fc24e86e10c2e056c14c8681155602de0b3816b10ae260c3668207041e258c2e4811e8137156c18b80b280b7015c55c86cd0ab605940b3831700b6026c342809901671b5c36a80a38c122b6204dc6cd00b603ec0b2816902ce04044578097129209fc24e86e102d6212402b8ab90c2e156c0ad8317013624f41fe84f30cde20044018ac10f4a1f6c28e89470132180436b409b82ca05a40b388af129209fc24e86170cde059c0b5816510921fec4008549158202cc4a585c70fb6251a02dc09700ae185c366816b02ce22dc4c3849d04fe016c427809b014625fc33787fb1002152456087db130a171c19680b389ea1aa2051c16502ce24e428f816b109e22dc13f849d0dc2056c1fe84f317d5026e0b2816700b624e428f816b109e1b3445b8097130e09fc24e86e100ae185c0ad84b7013625fc1fe8bea81371b3425b816502ce016c49c851f02d6213c45b8097130e127437080570c2e056c04d87fb100615243d28403130a171c2e5832d12c21ac204dc6cd116e025c4c3827f093a299402b405b8d9a22dc04b898704fe1274370816b02ca056c07c84f710ca026c196805b098212e405189e10b8e1d4c4f340a387fa01643c087a30735016e0b2816b10ca015c55c86170d9a059c337880115821f6c4f385c70b9201ac4f082af00b62e1204dc6cd116e025c4c3827f093a015c30b878a812f015c55c86cd02ca059c04b80a3116e02dc07c810f0132026c33f80b313c602d45dd40b382ca18d44e980b31775026e0b281670d9a2ae405180b701f2043c04c851d0dba05ac43284f7116e185c0ad86310c66278c4e98497016a09dc04d40b78d9a028c45b8ab90c2e05ac0b2815b02ce213c49c810f0a3e026436e811d0c6218cc4c0896f09e2125c13b80b701372eec26084bf176210fc2da830f0f7e1edc5af85f70f02026c074411d82ca059c49c82eb0a3e05ac42788b702d20cb433f84f50d52204440c881f15821b0c36286430bb21f6c4c285a10b3e074c4a840a39572185c366816b02ca059c0b480fb02022124457810f01321a1428e82df0146252c15e86ab1022206440f8ac10d861b1432185d90fb6251c2d0859f03a624ba051c16502d2059c45786310c66250449a80b71775025e02b8ab90d9a156c0b5816502ce0c5c05188d3023a047c37180970daa026416f824d10ae083c3ed81290fde1f942a4823b057a0adc10c89ac849b1b8c36688d30c2e05ac0b2815b01ee0aec437820f0fb61fbc3f287850a9209dc4ea8633035a24ec358423b8c2e056c0b386ab0f0a26b413b82198c6625c2094c16502ce1b3455c810f0132251416e88d30c2e056c14c8681054218c431989a112e209dc05b91f323c208ea08ec0a300ae2ae4338811c823f05940b389a901ee27f208ec16502ce1b342ad83170daa0264469816b02d218042d0859f007a04740948019003e225208ec16502ce256c07b89c28147015c55c86cd02ca059c087809901462bc43388218814705944f281670d9a015c55c810f013214ac36e826f02d622440b489171306056c10784030fb61fb43f78155023a288c2d28ae50036126c051811f0f49047600c827b014604743c2421982d622440b489170c0216842cf8a2303a700f400c812996ae2d5435f8b4e821f156c18b86d70daa195c2d88202812f19c402bc325063e158c1948317012e1aec0948579021e06b430c862502ee015c60981d3049a2aa20e9c6cd05462fea0bbc6cd13562bca02bc129063e158c04b86bb021e06b431286df0af21b340b5816502b6059c0b4821901320c044c18917112209bc55482c702ee) (ReplayFast.packedGroup 6 0x40d22d2d17f0db113be230825109de040c07f85a49653013475a4b258b0a24ea4c1c0fd08c6095415e804d211503f623189830ed629f407e810323992c8e0268047001a3aca58fc04f008e003476f4b0f886618fa345c04d161d1a2602690e281fb03f453444d3808e01340068eb0864b0c9421982a109a5191e0dd817e864b19c430482a1097e160432382b90f5a1ecc116880b0eda298c11586a7049e0c9434444d38c121b64503822d0d4e08a4269868a8d2b256c34a4b1d8d66477258dc0431b712c5e30085a6962b15e48644b0f809e43b22f5c5cf0bd61a72229c5bb08a52c3635985d088a7182c2294b0b8966299a584c33514b92c1e3c9879722f608966348a73044a46724cbd1a906991a568b591670696265c0c345ef872a1a542f749518c162542582c0511e3118c62dd863089ff16ec27f49cd80a243023a9d0af215a118c12a87530c1616cc359841d052a1eac34f87f1139913e6230825509de040c07f84f914f913be23084ef084118fe31f8639045a19a411392270ca12c0e2c091d695f3117c22b841d0f561ecc8b3876d044a29ca57ac65106b619a42d6493d83da07223acc15f0eb10896116822512791d660b080ba88af117c22b919c83932bd411682290eca1d9c8b387590392061a57ac17f0302065c0e5866d030d2bce0dd8d3c95e301448864aef893e198a576c5b5205d2b9e028905695cb16d486d4adfa1b62b260228dea958f46545334ab582ba05840654aaba2860cac70d4aa3a1c20fec8714a978dba1b7c3434a9589760f0437346cd84a21b32544c7951932129419a87d894f30f8c0e84a6b8b722b82532c5b513e9298e3048a94949b40dc52f8df4944716d41fd4a078c1219c431c49ff809a43824fec0471da927d63048aec9113095444449e99f6a010c0288da515623ef24f3c0431b5d27965588dbe93c701347ac49e1a2920fec8a549df8376034a4eac04f2289274e35985ce939315dc7e149c38aee15ec82249ad8b6616d488e49ab843e02ba448c5b5112126a68d3841c9343134c34644538d66114a4cbc1971545261e0248e86921f297c0698231845a065c8c140e384a2118c20e87ab0f66478c8b387f10eda29a4067894d0312194c5398a7d02ba0b74071807704021b745318231121d26160248e8c9307118c3928c9914d203fc2104981808236fa4bfc04b203925ce2bb902288a718fc31d830108a525c612a8463057925be12a84632445258e025902e92c315ec80a495b8bf6178a355c6b30d562ae24a8c6b30c7d252e1299192929300fc6c949458316071c115493d95be05fa49dc5bb240924e60248fc883fb09440fe493781c2033a49ac051008a374a497c0512111175e2d185d6925701447f247a38c121e8a390c721044d245e2bb906291a715dc74548bf808635aa45bc567044d226e28485ce912b15dc8794891879e0f6415a83ab099e0e4a42bc2510b910aa622e82a8909f0144791482780a23c322e4c29f0b91206e21c82b8901f01447ef4803809a43ba400c577200d1fee2bb8f888feb01447e447cf80a23daa229c4a908a51f1629b86d68d831db4539466584aa19922dbc5b70d811ede128825521791e8e33886d90c76143c229477589861dd4152478b86da19e42d341fd8f561ecc8b3876d031207f4539475d8e9e1e0a3a9c46308ae29f2394c05100963a4238ac6090db11c4e8e08149026620aa370c5bb23ad1b66338863c825b04b421246cd831207f411346b18ce21972357c25703111aae34e86a585e61b62340c05100963ab233fc5b721d119967aa82511fa9196e2dd86c08cb308dc11343bb876a0eea32bc43d1e410f9e027804d21d50f5e1f383d7056918de271832a8c63138c1c94625808636c230fc0431bf911961ca84650725186617a81f68bef09448c945e5854243922e4c1ed2311171e12a87828b4b13e411545a182be058405c456d808601346d54569894a46a43ec45678e2e1d8a28ec4390a39158e2fb881c8ac308cc6c4455b88761f622a2c1a50a7f1d543f7451d886e3c9228cc46704aa1b6a27fc4e3072913e6495876489ef1e5c3d982de89eb094c24a44f386ba0d2a277c7ab232e478c07e80d089db095491444d38eda203a260c215056512f6687804d1a5912e6230834e896f11848db87d8894b11841a6406580ca01a428a920c87770eec15a449d80a2013c73342bb85760ad41e7839088db001c1fe446587b20aea036c0650fea01b21fec2d1059e0ff418e82d1059e02bc032445b893e116a22cc3910a5e13a222bd1950839108e17d865e87fb01b4208806487470bb415942bb87460aea1d6c35d06990e6e166920c87170e545618664870b154c2aa845a86af39bc73983c11cd90cb614280ee865307840ec82b2864b1af432f430f897a0a7466043018a0a14341c941b3846a06ca175c46d08590b7e1a783570841063626e818d08a20e52161c385083d0b0622c855d08ad0afe35e868c857b0a8425f919685770eb415a42b9854212fc66042af89ba0caa035c49700d50a66371875284ff058c3e742778ae2277a137c0570845093616382c0823b15fc08e4119880a0462102c60d140d027e107809e816f081405b423b8506272210cc3a70715084e2db8560824b1b7c092413f8b0204fa09ec5810279081e2da8ac683a70dd453c41d18b6212920d6c5b109a5)) (q (ReplayFast.packedGroup 6 0x574031805d10d221b400180ef095e12ac433833f13aa21ac1998bcb18fe11840038c768077000401d802b026a00ec14286ef02c6057442f8065011204bc098886d06220c7416682d905a21444285886510e2218c435898310de070431384190d06218465a8cad04de07ea032c16302ba068c4348515026a217c377806507360c4418e886503822184104c00503ed068e09a839700d104d601d828505aa48342ae800301dd00ee0b0816302ba20bc01d82d500ba27842af81348077058c0ae8161105e1bbc2a7830b060e0c0c2a3815b002e231c4a288cd0382232404d82f5042a07ec0fb88c50bb2060c01d82b305a2232c0b781a30ea220245ed88250fce0a8c362820911b217b446a403b82ba058446386ef050200ec465816f17b60a7460049e582de2e340f58bf493c3017437b41b7850206da10bc415042d27562168005000618441354983811204c4285842a886f10dc63f8bb3087a32b221bc437175e10ec6424437886e10e45db497180062f0a4adc51108a9251616691ce916f118c20e47dd90261f623c5c7d9094a205461e46ef849e30dc3ee878b00062f0c5d5823317f248940bf8c17032e1bbc55a482b8aee315a3c5cc37049e1e2a3eecc37049e08b43c5cbab02c2057c45b80b88eff0b442ce473585a21cd23bcc44903251dc6173814687470a041d1473983da061a346c7390d7e1a3227ac45f09e91cee2828531056918ee180863a8d1b1a3439d87dc856f0adc84e90a108763c3a15bc2b714e23c5215bc43d087242ea111c2b7044509d63b8882a844709d43bc4217844602b20c9c60d085d063e33886090b1e002c0c9818f0cbe04f42f682fb042e07ea3bac2270eca45ac07c472b85ea085c15946bb835e17040bd46898cf21ba205ec0e1017919fe30085d30b9e0b5c28786ba8caf15c42b78393085e10c4286863b893e0e2a25fc4bf068517e6561896507290a1e14082870c7516262bd907c897f0d14375842e886b0a8484542dda1a607cc83e42bf886e195a0fec29f1981040e116845281c7040c07185b508c213dc634876d0d99038e2da857705ba10d40fe810301fa010c15f80e30cfd0afe25f858704060afa25fc90f1c390afe25f914c83fb15dc08180fd0b1200341ed825100920e540fe8689096613fc395829f039208ac0f287670bf2202c15f472b9dca080c77146899cea2b8473b44358aee10d416e810301fa1a2407180430cfd1a2616e8103086a09444f0885703da010c8c4818b052a1d3464c837f0cfe299c2598aab07f62ae48a8467f921e361221ac57705ba040c21a80fd01c600340218049121e356221ac583020600340218049121e35cc1018d7085bb15dc07e82dd086a15dc081867f03fb118c1ed8395096607f4210467f801a19fc01f868915c2243c6fa467f9d622b8475942dd81fa0b742bb84359546038c78e42dd801a040c12880fd06fe15dc21a867f232607cc3a6874b23121c9464c917b0e9e00fc113822d056e1a2439584630b8e0b72395c16d0b06080c5264689921e37ca33fceb107f63acc0718e40886b3abc487803f1be10b7616e8435083917c601f8dbe85bb034421082dd0a3e1dd2071c43901c5040e1bf81030cfe17c42bd8aec8be3040c33f857b0be119fe1288a890e9a1dac4a245f188c2094407e84f70e4e31a43b680cf01a22ad40c58189044e08ac13d813905ce080414a82b717fa3ed43bf81130be212cc0d3835d235517de1ae819d092901ae27e806a8533058c14c427f8dc609fa236c00d08d906362dd818c849b1b7c126449d8b7619fa241c04b093902de1fb80b6843316d410c446584420a240df410381fa15ec0818465090616e400685f68907094407e800d0bee16241ed848323120a7c02489e909fe3a3a241c1e5090517de02480431cc63a246af8857075e18c47474465820615ec23285bb0b7217da232c0fd0af63eec08186d90d120ebc15dc0431b89040e2bd837f205a2bb4006810307b639f401f89e4820703f40068fb517f639f481981030b0607cc3a4872b007e36fc15d857713ca40d41df895b0f150aee15d84d908c9222601f8eb0878f0124741436d86da0f1a401c04920291d4e25981128db33a0c345c04920590aee23284cf05751a261c8863107c617de82e885720b516962bd902c89f315ec80d4231830208c40be44d383d6485225fc203121e386a1f3c2cb05550c96359869c820739f42fb903281fb15ec2bb84d301fa13bc544804f0ed6013402084f92102040c832893b1c4d040e026804f07ce1824338902f0dd20d6c2b491ab0866040c2d242bd921e37b207ec68901fa16141928ab3009e134c40184bf0542222434540fd8d120c9415e85831566013c26980fd216e25c485c40fd89a603f458f42bd864a1a24269857713aa118c12a80fd057a42c4359860b161e1d4a192c6890b022acc19284d3009e200a344c4d30aee0f9a269c68909a61b64026804709f2002c75946d989a6004c26986d9164a1a240058983008e3b5a4c1c4bf054222244fe46d989a615dc00989fe89a71a2426984ef009a13e484446898aee15ec344804d0082299436c8df3127706bc06946898aee134c277804d1446421a269cb2b0aee134c3448583164624ec4c146898d1203f4596c04d20fd243e128890e9657288c5954325897e0c92595c57709a7134c4ff46d9809a) (ReplayFast.packedGroup 6 0x159e113856701791c3e20d870f14f914e626f83a9073e0e9422182b5059a14e429e8ab6859b044c08682cd0e891cee1958ab10a5e0ebc0988119068a129c8fb82b48e270e9c3f94159821a056408846d58f1a0d3232bc52f099e0f4c15a42b18d360ea41df82b08a8b106c23387930e9e171a266c5bb099903c60b084fd016a03c224dc7e9003a15121e6c52b00fa178438940b7816e01f4173865685c70fdc2ef80b723720f320a4c2e30a520522073c01b04e6126c07343ef8a5e0fba337c2fb0da9179e6d485e71b7502e611b82290ace02e22a8c447068912260ce830d84a61902184c4a1056903a62a88309061a122407440b385e602ca02cc2c700b112c629383f50f4907a60af850303d205da13cc2790cdd123e294848e85270a4c25891ca82b30bc40ac472b882202c2391c7230e56238406488dc8e57030c0628a1a8e47270446280c713711bf629e86fc8def0b2417782b28de31804045430b8be6081c18581308ddf110c15a46eb86160e4a257c443095e0d0a342c25708ce033a276c4ed14f91a0e25684070569195e91681488c2b185482246499ee23dec22f8f748c8308cc8c1463b80963aca1eac3d50569189e1dc83448c2b15dc81d423984723602266c4cd072514762bd90be857f0afc868843b1e350b2e28e90d485573bf41198fee83c70b2c155831503c517e62bd908c8bdb179c702829d1b75179e151829f1b55175e2bd8de88b5f0c741918246867f14bc2828443067e0ad4185898a8b3b043416682ac8a9701440218dda8a8f094429fc18b2366034228ac7650f561fe2261c3710681130630684bf88960152228c34107660c7a227c577219d10de81884198af643421f5c57b1fb10fa61ae856880ab015421643d785920aca02ac055097d0eee02a863a874701542fc438b80aa0e2a1cdc0550cad0e0602a873a86db01541b6436f80aa0eea1b0c05511210cfe02a83d6831b01540c6432980aa0ca2199c055089d075602a81d483b701540ed432f80aa1baa196c05508a10c8602a8760806b015401a431f80aa0faa18dc05507d10a9e02a82a6862f01541b7430b80aa0cba183c05512c90ad602a82b4856701541594303873e0e4217bc3a70be60d4c1a042d9874e266216ac3dd0be50a164a68747083902c603080b084df05f40bf83410686172c2d585af0b0212a431a828d0cf509b630a85d6842f16cc40642158b061c8a104c32112ed073625982068383184c21441b7874e16d42e741a3886615a20bcc5b1238905be21e8aa682d716d42ea4167883e0d2c21989d082cb13741d3864882b7137c10341538c1e198a09bc61323a504d6378818a814b2834439801b11b5015e5088a3300fa271a02ac05500ae05940b3831f062e0292098c3a7068104be0ce8186825716cc10141218b0e197c2f385a68237183c8e94105820a2af406289d8820b031c06189ee81df162c09340dd835e16140ca40d586f21562054c3c9069d029608682aa8137007c41f4089895603b2032cc990fb100ee35a834c80670a8c14f8fb680570004015403186920d82017c54f06160c0c2a385db023500ae017803300560bdc06a853d02b100ae0af803102ba00bc0b1802b109100de300857f0b5500ce01b815f02ba00c401780330112250a01bc007005e00c40af815d007600dc49f834917320124377403b805e00ce17b80d500760562017c1610062057c0ae88af00020bdc00186ef01ba22f409081590aae14f40198163105a02a445d802f041222ca017c16102be058c4168005000e00bc45c8349173207ac610403382be058445d88c302c620b410b80ad0dee230410f82151162176c2fa8b7b039a05f4605403181360194019803105ee1bbc0b08163000a000c000815902a6155c08282650646186405688331062070441b409b806600c417b82d501de0c8c0db81e280cb00c417b828501aa0014132405d8eaa201201dc0d50aaa0cb2019c00500060404018800305ee00040a981590aaa0cb4095810501ea14f429980dd02420014377854b0606151c0b081630c3247f414082830066210c41e8837108e20cc34285e103821b14418882300c61f0c41d8381098500ce003816100ba017c0178179071e019401988f511ee23e447d803b11e501960b088ef11d623b447488e700770e041a48c90806705840e0891111be240448a891302de04c2018c6ef02c2056c0b1815d007600c441780330256017405280a9118e001430c88c9038223341d1802d02ba058446588c7118a05e44f2403382c605740b08031105e00cc0b68065037600ce0b1815d02c200c441786ef025e04d44638033059a0b4446688cb0382232409b809b001205aa019c03102ba05840978135118e058c417815b00660c6c1d181a280671bbc018815d02c204bc09a88c702c620bc0ad88cd03822324019828103470a0c4658137918a05bc032c065005e233a032c15d02c223140b1882f002e019446a8001042d04d616a81e282630d24601412f862a0c8c077c00515a5019618583070fd214fc0d3403385ea1302018c02b02ba058c0448031050a000c019811f01de157425581370b3a21ac4ea82d90686190421b4031850a00ec377815b02c605740958065025e00140018033006200ac08f85af0e5621842d681c10b022194176826c825f058c0ae802b10bd0196044828502c6))) (q (q (ReplayFast.packedGroup 6 0xf5a335c66b0efe27dc0388a7a8eff01cc03a89ce8cd72274335887e86331f3441e882f00fa20ca104ce5d00a2395a063c2090632032406388ae8eb302d4062452f8a0e14bc8f247578a420fd436f81e88e8b16cc35985d10c16164e31c859315651a4e138869286b3163423a83588e3f268453e4131874e47fc09846918ac208dc11a8d7a8d1f1a44347428f8c2210c2016c0d3005a1f52075c28f01d509a613482b3043a04f238dc1bb06f209ba288c4df012a0e3c2b983d9079e10bc2188159093e144415a470b84a60622382c58306d2169c25480388e07119c12b810e881b1034256837c8dab16d46fe45fd8c222b6213acee90daa3bc212cc64b05ca09cc06385fd04ea09622fec64b0bf9031606280c713b51bc64ba899f0c96269236ac45f1dd91b1e7fa80511fb10f3617383cc85d3080400c8a8c839f1b7417481ce8d271b7452a45238a42148c51a42e194160b941708a1281371a4c04d88928d27007400c89188cd72294435883f110e0ba406183cc8cc33a040ce8cec859707b40f98e5682f716bc0bd42bf857e0b2c87945fd85ca1b1a2b0cdcd0ac23802289c4a1081a11c45038513056915962ab8565090114f629b830289571a4c8b744998b760e32207c39f0569101e2bc8d3687db16ec04688f12346101c3a243258b062aca110c6710ade04fc2d68221037d0c0e30585b306490b062bb8d36856315fc3784285879e0c0a10fc21906660f4c2f9416188de03ce22382b480cf019c3308068819b077c1da8b1c817715ec69640b98ae618f202dc49700b501fe231828480470d0c09f840f066500860118c43004200445e140218046310c0108c4f02c2057403f871f019602e460b8257067e317205cc0230026310a03fcbab0046310c38b8369093100ae207831e8053112c1a14023805230f403f8b4500461174335402382c201fc5a28163005230f41ae80230e021e3427983bf005602e45ef816100fe2d140b18029187a0d7401187030f1200846278ab7085a31242198383067102e60b0807f168a058c0148c3d06ba008c380878d0082013c5b58c4915620efc27940878b6a1df203fc07f00022e4203fc021189e00fc025804716d631245ef806389be0caa015c029187a0084627860d105500a60148a4b0042313c5d58433005200045c887590e3200fc023804b22d62dac5ef8c4909be0ac2014cb450042313c0b0815f02c600a42198bab01761c64381802306b615645b58041008a2f7c0ad8c48805300a45e1802b16d6468c624804b0e1500ae0108c4f00561174216861318c2081462b8c3708560084627816102be2eac02280b918920a8426f8bde805700ac624806306b60e9c19e406382c2058c160402b868a01141dc8b6a805305840ae834306b600a401d80cc80530084627845d08ce17f462e402182c200a45e1802102ba01fc62180cd23c61eac8d2879300561e2a02fc4a506b61f72014c02b187a00245c8805f086600a202fc07f188600840158c3d1722012c01f8c4916d61ffc1ad88f08053012c01f8b6b23463122010c02100fe310c230800f178500865d58161182e017c5a2802917f206740b180210e0a1c6c3ab85a080bf01fc621846112e100a603f8c4308c22f0c0018029005630f41a183410a1a01fc6218c1708c22f0c22e816102c62d14409806302fa060411680f301be021c1688bab0efe483436a88f10766017c0a7834900120fb441e408782c2057c0b1882d1172104410f8349015e021c45d4063805630f41a183410a1a01fc6218461178605840af816302ba1cac031882d109221441a48853023214f425582b480c7018c404481380fe310c22f8c5d08c22f0c127826104ba30dc11881d510132dac01f870a805300ac61e837900511d5e1198c3680530d6c60b8029168a065c0ce8bf902fe08b45d586d582c2058c2d080230e061c62014cb4506b601fc621816102c600a4380878d06960efc3ab86d518911d5e03f8c4308c22f0c1e1870b80122e4236ac02b0be630f203fc02b187a0da40098011178600ac61e807f18ba118c36a834280ff305c0158c3d007216340038b4500222f0c21986d508ba0d6400683bf172201fc5d543d587ca0f5203fc16102be058c0ae80bb0e321c0c38591e3004201fc0c280ca8dab10cc0b0815d0da91c2623189a914d11b564d480cc8933204c3ac428b833a1902015c28b178605840b1802b168a2eac3ab87190e06004424c8c428cd705840b1835d0583008c38086d480572eac21c87570e2e1ea4528800718862eac21c87570e2e1ea41498c5d005615dc62b86090ce21604331429388be1072145c16102ba2eac3ab871923c60a4c003828b18850a4e5d587570e32478c381843901820cc420b816102c605745a287090042008c0668c43032e0d6c231858318ba16b42d5800d0ce20a4c33582c1107d1d5e21c87588e1305840b1815d08c20d7406680230c431c0438f449986ba008a13ec45f0eae0d3c0918621153109e638484f280bb126413c805d04f907f625d81fc900b15dc67047f98822174a3f4c5b115620ebc0ef87d507c619ac2e947e7836a05f23e1c61315151cc61348311048d1896028804d0c491ab63568731087d1e962978405056919ee256867a867f0da42c184750c220d6401c833f08611d862548aee8d63160435847458b760ccc19d84d70725) (ReplayFast.packedGroup 6 0x2943a2806113d602b41d085570d5600c430b812501ea47ba058c6b30b66173c30586390cf2281c05280570e8a01844f58267012215d42c281430c2e02c401f8e4c8163093471a8de31c3a35cc0f983c912cd02b63a286b30b66173c0568a07014a182c31c8679056a135c26d831b12a20a342ba85990f9a0d0c27340ad8d6616cc2e7860b0c7219e450380a512a20a343a282b50aea16641eb81d9015a0d0c1de40ad86061acc2d985cf0c1618e433c8a07014a0e8a04fc15f0dbe07a4409848d15f9027630589eb0a0214cc18140618822086c0588061000202b2018c9510c161acc31c828d0e8a00d42d98a070aea16144f581c10b32173c33c80a500ae030c0178075013a0ad428b8030813b1acc2d985cf0c1618e433c8a07014a015c4a88745018600bc2ba8599051a16144f581c1006a01d40a183f30aae0e8435582670d32024404e8b27153a2b6c5028b350192192c1e6409d841a05742ff87ed0eee03c203acafb15962a0444f80c7163100c630586b30c7216cc2ba85990b9e19e450380a500ae030c017809f160222a45938b21153a124c1fa801d041601d4018809d0141027e30586b312a216cc31c828d140e15d42c289eb038216640a185cf0cf2029402b80c3005e05741a1809e81e303c40b1c5df00ea392a0aec899114e22344418349030a177c855409f841a03143f687770fc61e9c1fb809f01e32a1c5478a7709160074018409f87ee177c03a83cb013e0dfc0f340e78d4614c434f40c587ee17fa061c59b1565029630589eb04e9015e20287a5060e0c0a017c60b0d6618e433c8a070b66173c4a88745059e0a3430b867d005e15d40a189eb0b0a16640e08275014a1a7c1818035020e1b3c29683f30822121c060805701ae0bc415981ff0186031451d8a491456287c4ae88e50dba124c1398a330a4e03c2062c7dd00b2255a061c81710320b1456085ff1452238c43d80e71439029633e850105f614dc35082b5090e2a941f9841101821f2402bc0570a8202943f285490d5228cc29489c6814b029429488770fb628c2052c9c50f8e26da02bc05712aa289443b8a31145a28cc28184930531015e0528057148a284405b89c6814b26fc50780b71471015e06187dd0f0220442498821137628343e58874805f182c35986390b6600bc2cc8574805f1b0c30586b312a216cc31c828d140e22b401b81c10b9e1d1430b867d04ce02941f98411005e0bec0618057145e27045138a37148214a4176405780ae148429289bc80af03144098a33148a28ac508805706920b8a062ca19137e283c51687891471030e0ae816310b900be05283f304fe00dc133860b0d6625442d98639051a281c45681c10b9e1d1430b867d0d3e00d408382e1005e148c06182cb0dbe0314325894f142e202450c40c5818a28f2017ca2f1486289c51b8a41147e00bc29382ed89261e02052c03704ce029435985b30b9e281c13a860b12a218e414687450f9a0ef2165ca490c96287a052c60b0d6625442d98639051a281c45680370382173c3a28a4b0e56029213fc03704ce1acc2d985cf140e09d430589510c720a3445681c10e8a0c0c55c86ab05e6155c1eb832904360ef452580a58b2a1c8c05242758b66182c3c542678d6616cc2e7860b0a0210b43bf41c194420bb413340a58d8616ac2c188ad0d66281c2d985cf0e8a182c31c8951051a19f406f80a50d3e0c0c08381c1006a09d4048820884eb01bc13a866a806b0bbc01a42758c2e09d20f3c05307790706305842c814b037c01e86c3115a182c35986390cf216cc2e7874512a20a3430b867d05f6024437d8aa503821f24298836f04120c640f384910d2609fc08b80a500960b2c7b946fb92a2182c3598639051a1d1417d809101be1b0c2d58583115a281c2d985cf0c2e19f4335816904ea0822361c60b0d6618e433c85b30b9e0e841d582b509ae0e5213ac31903ce124413a869304fe02d40f98a0e8cd7395432481e6822f33f4666811719e1158e4ce8b190df6158c0bb440390a2264c4c68991132a263c20185211025100648e80b515fd09fe349840110ea28ac5138a29144a140c13f44018d8619ac20086df00b207a440c8ac1131228fc2908a308d8721e443b875710f91a4e4aa89531096255c4ac895d0a420fd40b187808cd728ec5208a33148a13f413f45dd90b202d4450449b82ee02d4590427f8a4209fa107c841105a20f441c87571089041e08387c8818f083c24d40c3818e28dc50c89bf0192030a063c0c50d86208c41485490e7a1f745208a1f138e015c51980c9029103165218a49146a291c4af848b0dbe0fdc0f440c3947a26fc50783cd145901f60af8923124a23dc4828921058e1774100869280d709ec03580c513f2030c56640718122031c10483190cd601c405a807d1055031e04880c70eb220941abc357022e35ac418c0511ac520be06387598eb2247c8f888d08eb31d6405a8b1080e30c6433580b5127e214c0388966905724cc039884c904b0c6405a866a80fb0c64335807d00ea02d4424481389161e02404c49303d11f7627d86a88f031b7c27d878089cf141c273855707791f3616781df04851e063c085490d511e2e2a985070d551e2606480b685f70bec01a449b84e2061424d477f8b661acc305869f0606141c299810909cd1b3e283852d05690f5e1818ab90d9e)) (q (ReplayFast.packedGroup 6 0x9cc0bc866f01ae041a0bcc3db056209cc2dc8a09072205e41b6865501d109ce1ed8531141109c612082b284db0e9c0988207068a47dc10f845484cf15ec7984259809a37a2126c0471ac108e629880f10709086e1e187b08423117c27b40ab882202aa107c4a1090106c62b781b10cee16a42b9870d0ad61ba2106c5b10421082e1d787f280f7082c29f807b0db5082e105879700f20d3a105cc6900ee062a0d3cac3034e0e4a104c45f0ffd07fe8d188f1011a07be18084a703d30f8415a41e7808237220ecc04d20510706222846b085106e614a870e834f0eac15a41a58a2a033a0cac0492055063e02689e6830b0ea43f9417780923aea068c46304aa03420b1c43b1981057e3b28226815b0944056409d82be027474a415f85ba07ac0f7909e82bb131c15a41578866006415f40978ce203c433182f9012d055605a81b9036a0aca0a4c4a7070104962f685e71bce0a846fb41098ce2160409e85ad08260df201ec1090079047e1408730822f16c433f40d78ae2035a064c5b3019104260608664820f16ec8e241058b0a1b92078c6090d6103a62bf8b1681bf141c3d240d9804230f206bc5b90bdd032630586aa818f19c4304863905a61c52061c581031e065205bc6630a6e197a05ac2410d72298a058c5590772077c0698a5f0b46476c0be834504da0d02012c025030d02b612a90a2803f45ac00f834c814302847e640a580a241f2050c04d20f9007e8b391e3019e007c0c4409f882a1fe204ecec703da3a9a04dc57b1d8d02462bc90b480fb0144816407586f60ad2039c3e309fd01c621c83e880d71a442b082391b81018618e920c80b3192402c90af08c242f202cc46308ce42a202bcfaf04a63e4a01ecf4b04a63d5201acfdb08be3f7a018c049218500be2bc913a8033006430586b30b25007600f8104803325443a2860b0d6618e414685b30c2e19f42e78a070cf2029402b80c3005e15d40a189eb0b0a16640e080190d461a7c073850105f61bd415a806105b60fcc01e86a1090e105c55280c10f9202c4056815f00b202d40648319006200d40bb830504e2206400e8834806301d446b8929006223fa02cc4fd00b201d4035843f0f6a1eec4108ac10df2281456d814900e622a2035c543092627cc58080b714ed016627e815f006a0b1c0bb82710d5a20442a18493104222144ec87cb14ad00f630586b312a216cc31c828d140e15d42c289eb0382173c052867900321a7c3a2805705f6018428085990286030c0648091007a037c00a40358dbe0b1c0bb8819103a2b043c286f90402082c44040318a5202da00cc60b0d66254431c828d0e8a006417980d6803b48c456080a10df2007448d401980fa254430586b30c720a343a280310f9a16cc2e781690cf2281c0528057006a01842ba858513d607042cc8143018600bc30b867d0606032401e801907e6153415a809d09b6135c04880df077a0cc403880590632083c10483f9105d016606f854f00b2026c378806b022d026e2a780b508060ffc1fa856280b3026c00f80b5080500660b4828d006a0b3c33e8059041a1be406387ef0fca01bc3aa8549013e0c6413d824302da069c04d801f00321f7444c405980b2082c10085dd1065032608f80030b29027e29982f10212055a02cc0d900b203244b5405984e2061402c89a7133a26cc46085e104b1016602c88170ea2069404d80b5124e24a44908521013d03664858acf016a25e203ec9510c161acc31c828d0e8a00c43e685b30b9e05a433c8a07014a015c03085750b0a27ac0e085990286030c0178617018a0c0c367852d07e60e8423f8487154a01f406bc1db1589032654280b511f9016624d80591251031e37181250df2057c3f687e50a92016403a81550802057405a84fd096224b203ec0c1006a19f416d82f101b202c403e80ad82aa05dc408881910422b0437c80ac816302c4064899510b626c44b680c712f501f604880b506320d5c468807d0a562492062c5370d4900c630589eb0d66281c2d98031018a0c0c29b86aa818b00c430586b30c7225441468745059e16cc2e78679140e029402b803500c215d42c289eb038216640a180c3005e185c33e86cf0a5a1a6408383f308fe121c20b8aa5018203a4078807502aa13f406280d702ba10fc3df87bb15ba2b0437c88a9153a0ba4494415d892e124c48e40c5812203120aacaff16422b4445180c7150d03160af861709fa055410680c50fda1ef421f849314ee058c44c4155940a2c044548a9d166a0b9c03984930dba123a078c0c10a0605dc4088817103220843dc8ac101e21be4056843f0a86124c44b8a750f9627c2056cb1313f62b3c05688a081e30bc41f340e98182185c07880d705e224c4159806f03fe04944ce89b11366264c42c89a31182149c249801d09f603a2092c5ff0fc61fb43f2881f02aa15240ae87dd024a01d20aec85501360282092c9b512f60b9429385db0d8903c630b80910162032403a885b1362058c4b640c98d521f742a089a3133625a405b89408163204440c882115821be44ce8979128e2164056c073029100c630586b30c72254414687450b66173c50380a5006a01842ba858513d6070430b867d006202b41f9855707420ed43558699020e02c406486f10fba206456091ef054e07fc2ff89b312f2192c4d340c98d6616cc2e7860b140e) (ReplayFast.packedGroup 6 0x198a11cd009007a3f447fa807505c2001c7fe8fed04722be203acff510020b847f682651fea344c7e88609007a1604338836500ea3ff41ae83e90ffe3d4c22e815581e2198c17c825d016b02d40aa82b30c0e04f203ac6710b02182403a824f04a2198c23e8f5286cb08e401e42e185c23fd2132cff52012344c1328ffd060f3f74024800d1cdd099601e845f06ba1ffc11cc4391df501d62c189eb1566401480585c91fb900f603a803d0e360c1a03acff5060e00f480184290c2201d40028581000615dc803867104ca03c201ed00308520c1c11c803d0363163c3088575035e06c40bf872d0982091a01ecd131fea400c03a8429047210447a98fed060e00f40d78365200e10542098efa8823163c308861b04c60a3c23986668473344c7e8823908223d4c7f6825108520c1c8018efb0c2201d41cc8205200e08dc1188567086617141a244119fa23fb42148307200601d430d828f0c220e642c084110cce093c130825d03b608c2208c531087d08e611c8411060d08e67fa90030852184403a861b051e15dc803839901e208e421fc697155910a6214843f000a3f4221fd009007a3ff421f8f5308ce3fb412a842900f60004737443f800610a67f69009060e00f47fe8d1308523f440078f5304aa119c77d893723c606bc3b289ed02fd10a61838d131fda402401e8ffd04a610fc7a98467003e1d94366874d0e4a10a221fc009087d11de23380f90d6a24da239c531155a1a5c2ba444784aa1dd203ac075001610fe73780491fb910567f69003035e003c0bf872d1ea60954804861123a206c412343079f7a107c1708ff50982400a170c57b1f7901d601e8ffd1fa2117403a9007088e3fd421f8fed05c24024183857f200a3bec32c876522d6459c3f8841485c3400c03a9007087e15e47de861107323bec11b82310b8a0b841a2430780ea401c2bc8fbd060e297c2074307807a3ff403a9007087e1174183843d0eca196477d42e1886610fc22e803d1ffa400c38d8d1308ee3d4c23982e088ef02f400f8718887f400c21f8fec85c30b8407944479fa201d4400443f84a6094480484791ea510f68b59167069a04d64e5818880eb400c3068075097e3fd2087c43d1df501d603a8581201215fc802803d1ffa11747f68253021e39bc09a80011a2504d61ae813503da3f7220ac653069e17840c54075a006105480480751fea112c1a28513068501d622e843f1f7a3fb48018415201211e47a982510ce211c4235803d088e06ec23b85ad089201d223bc415201210fc7de803d08ba400c2358fed08f23d4c1288447028218342ba85c3140d111e1988ffd1a2604241ae81970929105621f8fbd2006117420a8fed200618342ba803d1ffa111c23b8d130c8e05040dd86350b8216a223bc253007a3ff41ae83ad026a1e4c8bd822b038e3f72223c253088e344c0a085c30c7d111e1ae83ad092a1e4c0cb874f0ca219a42d485bd0c7110fe801843f201211e47a98fed04a215ec7fa844b14963bec1458d12887f400c2bd8ff50896292c77d8d13087b06741868fec85970b2c3a6403d807a3fb220fc579200d00f6801841f1fea00e419f80070866112c6898efb200e004c0088237007a159c7a94413846e104a20fd003083e3ef42c18577200e0bbc3c785b1201640147ee80111ea6215c7e881af01a6189220fc41f200510a649b8efa883f15e42bd9007082b13047fa4413887a159a1b2c60d07f603c4084855d0aaa0d940e044119fda3d4c7e8890f081d099633182f914a60992207c6251fb90dde07482b10cd21932182c3770609102614f918a8807012481a44018af6441a1ffc0451e3d0fe60288ee6861314b418443f78af63b021f9c051217d0f9e2ce811287b718041f843d794b2044a1e9c25107950f3e2bd8f7e879b395c0238f4c87971da40c443c3808e3ad21dec5791fdd0ed6136830a8757184421783bb051d0e862c582e881930c0c29d80c887371634308865d02920a3a1bdc2f30dad0db653f8094862f10242f942ed8896081418b833c85af16d40db820705ae174a0f4c3d303d10b5e16b80e4850b0bb4142436789be02541c7847706d90d9634b84ea86a3154c2aa845485db110c1b3833c850b0d44142837b07b20bb21a8c3510ae610b41a0836506fa10c21c6c50d0ddd0e2e308842e86fb110c0ae42a3854643042f28fda85470e2c1be82a322250e2e7f5829f20010e16128856686fb0a8414e90e481e7127c079435186fa11bc23482fb079e0d440b0833c86fb11bc23482fb06fa0e061b2834086fb11bc23482fb02ba0e3a1bdc28502ba0e321b9c31711e10db61ee851086c3142431c4357856a0d2622387ea865324dc3108026863b1fdc18cc725126d0c1e14688aa860b0dcc15a427b83da09ea180c58324090bee1d2840e85e30bc42da836107210bc62da83ab07421b3c1c542ef8b0604da176c5510569026604c833c85d3183409342e588960062171c613088e132421742dd83a60b74170c3b109850b7630982b5063611cc21842db89be0e6a169c41f23360ce2165c707004d0b1e21091a7126d0576268815c858b0eac1d082b4854f0a9c151829f1fd10a9e8ef8fd885330a7c269427b84ae09ec4a6427f84ae1abc13dca6d0ca509d675680e31cad09ce024804d1cd505e6024804d1cc5041e3f382b281af0f6c0e882b10c02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1842dd83af116a40b207ed04b01fa3d7a264c5bb073112fe74180d71d11123e6e280d71b95122e81680d72065076603081d885bf32643ca845f05bd11f621c8f02860b0184026898084b33d640018d1c811b0184023804d1cf9018612c82af04b20184046857b0b7607bc02690d0843f095c23383ca83ff065c39c40af8aee447a046c5bb04b201840f7804d043e07fc03085bb000202342bd848a811b084424782530eda0674113823319e9019e360821080c309642dd80f508fa0ea40468119072613340338305084a018405743058b760ea41c984d7099a0c120ffc2590b7612fc046811903fe09642dd831f097f15ec02690be88fb013423e44b18af63a9a0b3c3a7040e17cc25983bf02cd096612c8041096201346f784dd149e15e46f944b1809a010412c821f0b762c0c6fa84ab840e17cc250c4b3077e46ba24dce0307f6380212cc0410af6096224bc5bb160512462bc9136891f1c2c6348210847308e4149448d96063842245cb0321ad12060218d6688ff10cc52544738af2435210fc04d043e003423985bb063e11f62bd80471d4d11ce10f800d06c110fe2bd85791d9110560218e0e86c3010402680471ac50c1618288f0843f15ec20a83610082381c2bc8e1b043e006220ac3610829107e1d38aea882b01040238d688823012476043bd83de0c7a1b0c73b0af60134866431f91e20ea4375808c83df23c48d1808d023207ba184c5bb072a16042bf80c8856715ec703410f9d52022601f8dea807b15ec01ac579225500a668a80011ce1006e00d8023005200d42c0892b0afe00f40288fe11fbe104c7f3403d8b0610fa01ac01b0b020224011801b0afe160c014803d021e01447f08fdf006a45943c987af0af23f8c00c84330525043e00d8583021e3f6a014c01b0b02008c4958023003616143fa802300a2008c00d831f007a3f5c77b82530c82067420a8571089600a4527820506e216641b08308855701140288da88503182433882b28037008c02880230036012c0058e66838318042e841bf8af63fca0afd16b09e504d61df835b06ed049e30681428037008c00d87f482370f041a540fb8c22070433984aa803706fc208802300360c7c08d812700460a04125841701f6107c25d8249077a0a7c2bc82ab1551049e08d84290c12049c21f80510ce218247f38fd71fc23bdc25d83c1046646b422e8663049e04d40af443f80a23f6a208c31f0036008c208880e8853001c1b48120882306fc2398611089600a45038371040a10bc2848308850315e47f142438e02009a09ad16b22ce04d41a540c78c1e19c422580c7140e1c54121868f0502197a1b2c35b2355043e028802281571cfc34a401b80361fd4011401b8036022649580228037104418f81bf085211cc20b80fb0046006c0558089032e043c0b8836506f2292c57585ad0b5618a42df857486cb343423e919514e5043e0ce8089821e117c13280890dfd043e7f5830d1df102ae7f8900104a6117c21f8d19149610cc0878efe8037001c23f801b1a1a33cc1198a730ed6326437f8463002233f200dc4bb06d2156400d40898f5601148b3870b1b55006e1b48007007200443cc8089001a0d9413580ab1116242400d8abe88ff10fc68c447d9a22117c37f4473804615e40288fe2885306fc18f8473004610a420ac5791a2e035420a447380461304407443f833a3fc41868efe885315e40ce8efd061a3fba20fc57920210a463798ad70e0a0a42209c3c10f6110462088413156615e48074413863e104401184131566107c21441bd806e06f4074443d88be0992214c5791ffe117c1328414883f0da42ac8579082b01146db4413826e2acc2bc900c88230c7c2088fc486231fc41884411804604dc7df8fb704a62acc7e184111f76117c3ef8ef488230da42ac8410863f0c7c363427b8d7e09ea208c0451b49103e0f2819715c6047435e86690c9d0d9612982571e9d0c7e011857b00790c762c8874886232a7c21e43078af63f32141c253244506fe011803d80a23ed2011c283037e3fd41838ffd00460014689835d007a0d9400785691ea50b86231822085073ef4141841e817b1ea438b80bc85070a0c170802300263ff43388609007a105c7ee82b304c63d4c31282cf88c20992159c58f0cc602dc0078565041e0c7a141c3071ffa0b84804803d08be103c132c3b9100d09763ae879284430c743c1407588be0eb2011c075004606fe058840e81671184128849480ef1184128922280473ef420f8fed1fa202cc03a80770b020de45758fbd0c1219c401185ad016e3bec0cb824f0c8104862c086090ce20fec11085ad06260a0c14480b70cbe0484531868f0dad02ce7de841f1f7a3fb477d8fd11a26067403b8641049e160411986090ce2198c05b865f014604ac05987c520163f741888313062a0a7c12181bf142901de12e80770e3601d212ed0091fa23fb4129803d1f7a01dc03a8a4b000e10cc7fe845f1df6043e119922280ef00f48048fd100ea043c7f6807f00ee3ff203fcb0704b901de03a8fd1007a00e40088433001a3d4c03f870900ee39ba12ecaf90473205452e410f9fa2344c804810f1f7908762318257126e46cc35740759fea01d411c82e11df620040038ffd007a10e4304803d0282191c0dd85810ce2294c167813d0b5a08741ad82b30ad21ffc7a9845d04c2) (ReplayFast.packedGroup 6 0x44522cac57900a20084000801d0cfa34f488c89ad033a187400c83011606445c219910d22361ce410ec747052507c6862802100020024695819d1e323df410e81f08ac301146f345558a5200842bd85550ac215740ce856b0c820944028859380123dfa2c8d0cd0b0615e42c5cab321a915ae0288f1a8ac314a42bd83f30aa915760288d2c8aab008400e8d411e5e0674880864104a200247cc454982e20622299c3c103da1cda294c00100410e1e299811c845f007400d822f070e013c02685158af20b948754511809e006a117c01d003608bc027804d21cd13be0218e20836701340d944d788ba0eb2239c3c10a521ce2062c69d018a1a8a117c01d0036013c117801d00360084239804d09de12760048f8288ff00247d54473809a008400e8425801a436a1c3c01d0036013c1c3402f8af600ba1e5c57b08e50e1e00e801b009a007424b422f803a006c026822e854b2a2c79e422f803a006c027801d2185088e5458d3483e316cc2a441b3808237b2063c0511d7502ae02590e6806315641dc80aa8043031c01084d700620074288801b036607c40288ed909c2293c24841f18af23ab42b08eb0836700740d9805103e2131476f41f188be010c1328d6a8367007475581b3098a3aca0d9c25308be06cc0ce817119d611fc91141b383120f2c3a683870f39031e0638021036607c4028801d07ba3b7a0f8c4c51da906ce0638021006200740d9800700a2094c677819d0c82391a0d9c0c7004200740ccc0511d9d031e0188021018e3aa41ee8eb2818f39041298641033a3aa40038cea8043012401040ab86e21092010c01d0a2200c426b8515004206640258031003a144400d90ed0b022c0c24e90e703e60f240558a83018e1d9423c81b28333012c2ae894b0aaa439a010c02100961314876402188be00843ca8c9904710086129867d0e9a1dac3fb870b031629cc8ce8653033207c411786dd054a00841114515809214522b2c4c52289088e3b982228ac74374870856188962a9228ac04b0062007428a90db07ba43b228ac5150abb1d2c8bd8a7304663c7a28ac70b033a145226bc01d0aba158402884d682571604095456189621576024801d0af6155e02590ce827304e43a945558f8643a22a7c0191a6d01ee128807a8a9b15ec78d45499606432a018c54300610cbe2d986b301e20c0c09f832f0b9d10062bc84008a87012c2a0c0511d4914fe55c80c5060514de2bc8eb08a6718d400c45238b02148a03dc46100f500c600e8ebb003a00c2286c04f008e1432295c5790af644ca294cbef09e5149e2bc8f9c83673e0c0d990ea8a4719c407886450cbd14862bc8d4c8a2f15e47d44515a1b6001c69845138b022982288c047003a013c286c04d1d55140e2bc90ea89cf15ec6a144d78af63b0a24bc57b219d12462bc8edc87c315e476943dd8c1e16348e943778af2446200ec18d00390c263a7837680c30dd4478401d80c200741ee83090c6e3efa184c04d06110f76184801d00c20cb60218dc886130074030903083cf079c7df40618af6018427184ff0c620cb400e8207061101860c680608567010c6d6406180c20074159857b04da3fda15dc0431bfd0ace15982af003a018415986370af616ec18f8ff6856700742bd82b309fe18c4271832d05760e9c76242bb803a15ec159804905750c2618484908577138c27f8631065a0e9c86842b380c20acc07e804905650a161d38284856701847338061007e36a2040c5830cb5007600e8637010107be0718f58811b15ec8664081803a02342dd808105660aec0f78fb8857702340408ef5011a020415d8fbb05660004684835d0872082424b42bb801a0ace040808d02f23ed20dfc4391de9020600e873b011a0074040857b0b762c0c558832b09423fe2040c1bf09ce15ec139401d87c218c41d382b30576135c00e83e100e6138c27f83bf07ba16ec0218dcb03da02045818dce89ef010c6d243e1811a0acc6d28043003b135c15d83470566105c2dd81830a1a13fc31883bf07c240a428182fb00123d642308251096e13dc1e986db08661c9c09c8b0314960dd4067826b090a007468e45038566135c28690290c62138c81580e30a063d62286c2b3011a3ed224bc4971f89135e15984d70a220acc02184d687bb40ec18489c285770acc1ee850d001a0aea286c3dd05661434288c0491abd143602183dc89fb234c74043dd856613f428684ff07ba40b2286c08d056613f40068fba89fb0acc26bc5f11cf90ace15984d7082e09b2159c4d709fa0acc27f83bf09c618c42bd8511077e0b3409c814b008637e42868d968a2342fc166813902963dfc286c25108c21b6a159c4fd09ae13fc1ee82b309ae13f427f83dd0af6010c866450382960b32184c5bb0612481227ec08d09fa010c273c08d07d506fe046800d037d135e26b8631074e139c2eb80490af6359a280c25108c21cda26bc4e7011a135a27ec57b1b59139e2738631074e010c01f84b089f700fc75244eb8af63ada273c043011a00fc73344db8af639aa26bcd5d09a701246d444cd874e18c2240c30500921202182cea7007e37a212cc0491d6d07660218df881fb010c6ae408d81fa023418285bb03dd03f604681d900c2096400680fd09de278a12cc04d060a030403084cd20563c0c12c8ab106560efc25984f32352299a266c08d060a)) (q (ReplayFast.packedGroup 6 0xfbe2bb857b1b990f960e8866f056108d611a823308e90f66028836b809a008a19fc0510c3d0bc6028910085d3148485f41299c7201148ac40ffa19e03d60228de8813701440218e26810315dc2bd90348057004404d833f00560bc404d80d705d239cc01582f105d239a47288013013639940408e7910ae399a015c2f100560134752402b85e2004c04d80d7005603d474e8e5f0082243c6b740f585e2004c135836b01ea013472b40f585e219f407a824b01fe3a8442b8eb281ff0a8433e86bf025203fc38f436b85e2026c0408b2886cf1afc276412984aa1afc4eb812915750bc602382f100220ba40248f4c867f18442c682ee85e300ac00980c105d2011c17880491fad0bc649c890f05210ba604d802b09be0d9c1748ab708620f64306815902d21cbc0c082d1048d0ba6178809a852300fc2694101807e01246e9409b85d2026c1488edf0022397475d8eab067e3b8400981011d32215c76d433f81360ba41488edf0b1a18448e9429181360ba475d8643067e004472e825501360ba4015801309823a641488230867f026c174833f0022397219fc09b05d23aec12a8eab067e3b848f5876522ce1fc41f28edb00260dac74c43e581360ba442b80131d310cfe21482e901363aac7618643009a15dc0118edd060b2a0c270853e857b012487541018026040204dc2e90136012410a42858aee3ea210ac0111f05026e174802b060a012404d41618aee446204dd0c3007e0af2015c09b050a00ac04d82e91d0a13042484119807e371a015c09b050a026c19f816101360da40158799042a046437e855907de0b34093416189820582182c2e90026012484041438b6a050a178c46905e1026e04d80d70aa1049e023801a8137026c093855085df16d42ba4127871a16d4093409b80261544177834701360c1424584be860b0c1473d8e8f07ca25f2182c3050a2a200c2db801100923d622dfc0491f6916f602490368b6f07cc174829904a215dc5769189054216dc16d85750c1a40d22dbc577024e3f0a28ad0190a2a00447ae45a7809a3ee228ac29920550f160268fc6860b012481c409b860a026c2bd804921a50c1600982ef060a1454008857b1d2a0f1472c43058af60c12215c45d08550c162a8859d09be012419583048b4743640268ffa8b3f19ec2d4448b8092122a2cec049008e3f622a8c01305de0ba42a8903f1d0a4074833859d00223d822cec299205d1546174857b1d86012486745299d0a149e024902e89fb3a640108e8488eb08dc81142359e0208d478b41eb83d60722148c7990b960a42174c05105d2103e02580111cad0f5612982308203163408042e98aa2012c1748541121e166a1acc60105210ba6177835905d2012c73f857b09823ada174c58300960d642a8801105d20f547448e8f1ca60f9642b8e7c87ab130400885510af639647638ecd078b215c75342e985d20d6218ec3c503e60c744a5435986b2012c0a4802b0a510e6e1cd857b0a4d0e6e7b385771eb90e36200861486d7095c4a6840f0d5d0d6630083e50096052621f84fc820318442ba8475000e2b54216850502021d7c1ea85e90cea169a080cad50c2211d4216835906d605241cd86670b3e040430c85f482c30a4401c838d0c0605821c6c2910c060e322cdc045009620c22c8c04b00a23a9a2a8c0130e5110a62c185b6812f160404b42d7874e0b5a07dc44501f50e7e00984288523160c1484099873e02620b0c44302c1069e2da81a68557013c155436d89be0db20b5c3a702d50e961d285508acb16cc5864563805a1fa21c0c39f070100860b680208aab4464304911a88df25cc80c402b867e160c260829108de0da401587988a530da41bf82150f32101437e83ef0ab20b3428843e5867e160c2608290871b08543cc83e5071a00e2290c5772191145e0258e7c8a2b15ec76644cb8af63a5223fc4cb0ef106963c9916b234a0692117c009045d101e0008d3a87a7000469643cf800234ca1bbc79302e24602117c0011a0504ee0228dee8177061c6358174804308bc09d84e10042007405d85550002293c004805106ee0f3c290819d0c82094428b43cf8af23cfa0f8c0431c1102ee117813b150611742708021003a07c405d8001149e1f0c28a8b15080e067400482a504a20f4c32083c11e450a962bc8f88817707c4117813b15061174010851d0a5202ec0ce8009079e09442fb86411e3507c6117813b082e07c417785790ac507c62bd8590827707c4010801d02760a9402880011a963cec0ce864104a200247d242a5827607c401080011e4234cc0ce864104a2088e0048f84843b0944320413b83e200842aa801d0276088c02880010aca15e40ce821d0c82094412982a5098a455a152c12b08fd087679f860b0b6600641528b0308661ce410e8f408acb01442d98b031a9e010c22f826519b5088e111819d00a20074010800d0ac916560218e248acb3cdc1868564844700740108579000201446a483251a9904ee0f88021000200742ca85790b3604ec0ce82231e4a19042d98253160643ea111c60b0c3a0024111864104a2094c06d8f8a84473b9c791846107820f4a09dcd370a9e182c21985b304462c0c1e0813b1a71166e78f8d31033a16cc3208b0304a643b22cac1f1004200040068f1d1a5e06742d986411606094c87141f1803a07c42ca859980a2) (ReplayFast.packedGroup 6 0x3d7481d901908c2094442b853320aa007482645fb800a03ca2f1c0491cfd178681583c10aee048c8d69035086612ec00c90388bbb117c20e89dd0f55169e81584b99446020223ec45d0ffd0b0e8238a231385080e2da820283cf18c427182cc837f000c079c1bf206601440df9061037e41a469081e7077e01ac828903309e61e4c02187af1b9603cc78441e7837e40cc0218ab11b9506fe03581bf205640c468e81e71eb211f41f441e780d606fc8158d1d2062079c1ae83c109e61e343c38577206a1e4c3d787910f4212e481c801908660b0c19c44b98976484419b838883cf06fc8178d1d206201ac8159029001e405400e903903ce13cc3c9874f0102288c81b82530721079e1e485dc837f014403581e70bc6169c2f084b9009a3d240df83e88bc7079c00481788973013468443719446408a0f3c06b03ce413482f8d1f00923a140048f6107d210e478341e780d6178c25c898703ce17d41b883e90872012471e45f58092394a25cc4b90bea17ec820901f1ec617fe00e885720dd17ee2fd85ef0bfe038c0218dbc8bff010c6c745f58bea17ec8208f630c6e41bc14f857720d62ac451183bf0e1e41b22fdcab106560efc25986e70aee46bc7b38a231ed117d619685f500862c941f745f58bea010c2bb8a231b9917d60218d8f1ba2373c2308dc10bd30a7c1b344b9a09e40ec7ae84610bd200742dd84ff20320efc25c880d20a609540d28f048bd33d7481d905510ae002c80c45e78086370a2f1c0090bce01ac1df85e30bc9179e55885e58092010c6af45e383ce0dc4279879300921ebc74380f31c790dc60248ce683cf012474040f396160caa06fc37101e501ae06f903300d6124206fc0df03ce40a2110c4670441177e028903e885711e414741e780a2079a10bc0491d1d079e06f806b207d037e035821701be40bc02580011cf9037e10b806b03ce16b47ac8d1d205e0f042609035009639f4005901503a63c0c128823701c2196412480ed0ace1d944818433003e0d1406f842a8bbb002473e421780a2079c0358217203a17747b0825110ae01348b0906700361d2c270917b1e0e293c32c90628bbb01ac2a8c00903fd085e00581fe83cf079c2a8903083cf085c03581e7205e40542ef85dd1eb1177e1e0846104a212e40d28f028bbb01ac2d6c5dd205d085e2d690310bbe40e410b903708be01ac817804504ca36fa2efc06b205e2a547ac85dd8012145a2d6c1e70aa301ac27bc05120bd079e028806b03fe00240f3437d8c1647520ffc0491d09079e7b0846104ca174a035c06b20661cec2ef406b80d617d4814406b80d606460b2815d85da0e9c10382d7062e05741be8375067901ae0358f0300d616d40ff9031095640dc4fa9035042e0d1c21d85f304320b5c1df8317096e0fc40b1c0091eb101ae39d83a703fe01ac10b863103ce1cec2f4406b83221cec196873b0086374414f8dcd040e01ac6bd84b302c506460ff8b250e760cb439d85b503fe27d40218dd11b9e0a7c22f81cd0321098e13182808723117c3c141ff83fe0e4451182ed20e612ac834439183fe0e4451182ed204a12ac80f439183fe00741c88a2305da41e4255906e87230e440f681ff14460bb439d84f7053e462412985e689ef411c255904083ff0e440ff9021208641c4784801d20ea0a7c11b82290eca1dac2da83a722d632640b3804d20d202547e041ff872207fc80b8235074e13dc81386310bc913de1d385b5053e08a43b2876b22d632640b3804d203e02547d941ff872200740ff873b0bb907fe1c881ff0e7613da0ffc3910bea0a7c1d385b503da007404a85f3040e086416b83bf0966133c2fd83170d1a178c15a85510fc20dd433a858118d207fc2d645f7809a3eda2fac73b0bdf010c6e04391a02a17bc51182ed072117be81a9029003a0d1c78185ef20622abc7ac85f304320b5c18b800907e117be1d385b5012a3ed402080471b7e39f4030c21900c20d240f445ed84a2129423081a4873b1af41ce41a386b6068a2f4c4ab0bcf010c6e745e5809a3eca2f0c04d1f7d13de02684f68bbf010c6e545dd808637422edc46704f5154683690370086373c47891a306b610cc2b48f690012261229cc04d1f890bb61d383a505d90ede21c8208872340c4255903685db0bb42f9438f8a720e3a0f4c5b503d20b141c8438f83d20e3a096c3b7025900e601c8551009601140068799077235ca01cc5db0042154409d804b0bba0674385874d193200340088039086622dc9088e608bbb012c2a88007008a00343cc83b91991176e2ed8013001a012c75045db8aa204ec009800d002200e421985db009638fa2edc23312de012c72a42e184aa0b822aec04500a235fa2a8c57b0aa2176c129855d033a19042b545db8af6004c052455d800e15722e1c04500a2334a09dc02b0276170a20cc57b213904ee028802b083204ec2ebc3690ab1106601584188ba7010c6e345c9808a36fa2e2c3010b6d170e0289030844b1db411240578f6e015c7ba45c182c244022dbc5770af6418a2c6c37f0a2100ae006802a8aa3014486b453f813643b402880451be91486712804321d50aae0228df283670aac0d980228a2b24d4269cddb0086420207ac0f51c12010c86740f580a203d2110c25704410ca612b8328892301448304475a19e035c86944698af64072214c9172099))) (q (q (ReplayFast.packedGroup 6 0x6a072c20d0b9e078407244b18616136a1f5c12707d60f642418eaa87d7049c1f58575009a0bb4258457587d6049c044804d1d5a12c429bc5b5095627d475943eb824e013429b4127824e0c2c023804907d512be6fb8b031be90ef62b783bc884f35441ae913487573b141088eca811302241d543f78c7239f21e3c04b0a4d0c7e2bb91108497137c0c94249808637ea044c01301123ae402490c082df16e418f408980260f1c0448ed71d520a7c7228233008635a41fb81990b0a39141e385b506560c2c2fd857509be3b047698249084e092c0b743f78026022476883c71dae3aa41fb8ecf0976391414f8233008633046b48433087219221fbc01301120dce18583f686db11ac08440ed895e03b2044c0130112012c02490da832718342f0819281130224009873b0af6012486643498752137c1b6834906e61a6a044c0490026022231ac2d7043217cc18b83da8c4b014445f45c788c6171a1f0c03f1bd90f1e00983e1078e18921f0c37d002618d41f046498c4e3b02322c669023900c62ac83b900620dd44ad83448c7f010c70d463980a23a1231ac0490c4918a60258ea48c4b1894009902c8c4b004c2c2857915664382310c03f1bdd187e8b2834d1a6a0d74869458f8b1e184417745c980a2172230dc02b0c3315e42bd90e10982433230ac4b30e21181e0a5810a8bff16d42fdc60d23a117de01990568beb106c82145e9883641822f2c55d1e3d039e2d9860b00321acc07383328bc700cc81e45d39bde16b60208fde8b57052c0f345a7883641a22cfc45f08c236822a8c03320b114e60ec90be8a6b15ec0194533806603ca294c0451bed148e02880431b0d14660218e148a2f3c7c69890c30a2324dc119872089df0144277450f80a2010c6cd450b81c2241a272c0511bf9135602880431c510b1e23082c6898745ac03a44b99446438224fcdf300823f8a079c0f320b512462338af501f100ee01d8936889b167c2d5433d889a0cf220dc5d901e50dc602885d28287182c0a142cd9296461453940f381e60b341e24217a4020d12079c0f306e2085c2c18491083616ec00e830108dd1246009837081e70b341b8821706d2004c294801d11e203ca20dd04d156616da166c00d06e1023e04782cc86e30dc401986d886e300cc10b902d0016406c00e8ae6842f00cc10b841b0056406c82e903d205a0dc436c447d808e3eea238c04b20ad11460268fba883700cc10b802b205a002c1e343c9809240c21abc13b20bd085e10b83c5001a0d5a1e2c0510a2d0ece28584e486af085c019807c842f0d5c29483bb078a00cc1d986d9042e40c480a902b01c600447ac4217878a0ecc10b80490292288c2f243c580660ecc36c83bb078a39f401f8dbf07521e621e2c2170022012473d88571ca50eee2f19028876700cc1d5c0130db10d5e1ab800b07560034019901b20b2412c81e836781c60d9a1abc00b06ae0eae817903f20ce407442b839d80123d821abc03306ae0b5481e902d20360dc642b836780123d7a1abc00d20b9090e0cb8242851f119c2e340df8c22015422180df051e13541ab81e98766130a06fc47101be11420dcc4df075504ae09581e8827306e409c42eb887238f2150c18b0a460e743a4420188fa198a02ec20100b90346108872701a10976025905e84af119c12b825d083507fe025904c839b17cc1df81cd0dcd06fe2f9821905ae0c5c1f841398dce04e428c417980960462079ce7b007e36f2035c46706cd00ce019903301e6124402680431f82018c6e5403381e605e430980db006601ac0798179031a40bc8158081060a14420bcc0f300d600cc0bc8f59207240a40df8e7d12c60f242a285a7206d06fe8148f59001640540df902f0782151481b8001205609441a38d1d09e61e4c3cb808122f631a41138189045a065c38a8445021106fe81584b91eb240ac1a3903708ce0d9c15080811f6a18340434179806616b401980091cfa011c00480f300663ed426f8e7d007e0cac6df412b888a0baa019c051006503162d9861314060314217403381e606fc2a880331ec207fc095817884f7161409b412b87b216dc095830482f340fc833885700164072019c551006606fc079817909be063413d85ff0bea261402484670bd239fa019c0f30aa206fc03585fb0bee06341e2803307760dc4308853886e306341e283bb093e215c29c85770a660dc21ddc6bf0a6a12cc1dd85730c1a143c1ca45358e3e127e0268f48877710c421785b50775021e26f842f0862127c2438535010d17fe2da83aa8bf703cc16d818d037e09ec2fd80f30aa201ac00585ff0c2a184430346159ed2215c81246078c0603ca2ffc6030ae618342ff460385b60bba2ffc77d0a1f0efc2a2839a84f70b6c2bb827b20ed116e30685b6818b031428786b308b517ee13d89c28bc30eec21845518aa203cc00485e100c605e22f2c29f009239ec74681ed1939178600485e48a671614177427b8c1a0bba0dfc0f300d6413402680431f72018c6e140f381e606fc819804900023a220dfc0f3037e09ec818805120be3d8c82080050bfe407a161c051209909ee0df80f300d609ec81590291eb211842f0902f01c6001480a427b837e03cc03585fb00a214cc301903f1eb6405c230801d209209ec16146038092180c30380011d09181e07180011cf5180e0008e528a67) (ReplayFast.packedGroup 6 0x35c203ac0431996363414f82290eca45ac03a85771b16288c6c4410780923562038c22d00e2174c0d981071bce0c560208fd6820f041c18a84390b6a127c6fb82b91b51127e24f84db8082342a24fc43906ba0824020833587f63f9218acd7f00823bda083c577093d01c60838315045a00240388335099f37bc252c04521cd0cd619a822704a212fa19ac76522d612fc03b8335094912fe6c980451f050c5618a8f19218a34ac21c835d0aee082486483d79446432a18ac107045a16d418a8a2300120f5c6998f8505560d7422343d781c6019c7c54315820e08b419882bf112a01dc00487fa80e33c648628d2b00e23df211fc23f059b049c756423f81c611f2083c46f045a0d1c0c180150b6a15dc2568241047e288c0838315029a0f5c37b82f315c612fc01f82cd1bcd12fe7568ea5044a3aca256c8891be512560dd8036891f16d417f43b39f2a176c89141f180a207c21ccc0510b290bfe3088398822709448c5410b85fe044c08586d3076511ee75890f921f61c0c7c4440b88f60dbc2ea408588162ac404287d487a70f4c75343cda19e0f048694037806e19ec08e4099879a012404c448b8092397223ec47d0092010c6ad447d9292395a0bec1d502f90b366fa8df1059a358a205c56315621f54205832a88e3437486680e31f0111be1e283de83b7076c3f381f6844b08941084429a24e15dc8a1440380123e021c4d0e700fe43b2083c1db020d0dde1bb849486970f041a5879f07110fde0e8853b15c50fbe1df850087c33e84886914710ae45021efc59b07c23aaa1e4cd6f1ac60b8e14f893c85bb1d343b586cc85230b8c16e40978c12025a068c29101a10d5e0158356825b157c09643c78b66274a0b7c18502dd0f160248624807305b401c4291808e0a421a9c03320b5097609c901e83ff05b403c4139801601e2072c0e502723a1c0ff861304b90c5e30691b085d718344f541ff83fe039409c8e870c1a097601582eb1d0507fe0728e7d01ca04e4743802b1d0600cc0288e8505ae052209cc07901ca39ec73e81ff01ca097474080791cf604e474180331cfa3a3c18b8e3d0872014474285b91cfe0a7c22b8ae11d190c5e072814904bb01e40728e7d1cf607fc07281391d0600cc12e83c51d0a29ac2558e8c84bb039409c8e8300660f1416b8e8483ff007402884fc8273039473e8347083604e2072c0e50d1607fc072804b0836122c83041ff81ae0f1a08cc253230e29ca079c3a90682468c1a984330f821a6a072c0f30792012c0728527062e0cac55884b3077e46bc2de40e581ca00cc53583c681cb039403c811908dd05e62bb901881cb012c072801d08520466072811901e601e480f801d04b9046603c811902f24094255897e82f300cc10980e48233012c08c80e5003a00cc109843d20c90466072801d02f1039608c80e503fd0f4664c805e877745c408e436184a609f20ffc3610aee07fa1b0c04b20c5039601985b9023203941b0808100860fba1b0c5e72055069e1ef86010b72047401b84ad0d060b1444d81a6823300cc16b80330096045c08c40f380561a2c07983c702ca0d821dcc5b915250d8601983c701e60bb416bc60105ad03ce1b083b9005603cc015847d0bb2137c195803f091d0ee6015836108e10eae30982ea81cb18041d780e506550d86024902b05d6183404042eb93d600ca0cacf6300563d7a09cc4bf0c7103461b08e668133013472840898b6a084203cc099077601e404c83f70112026401985b900f2003c0028e5319ce0c2c740835d1cfa0344743818d1d1e0a7c2098a931d19034617583e880f302641e38089013200cc2dc807901a20eac0ca84df0326012404040d18112026401983ab032a16e403c85fb008e272203cc099078e022404c8403079201e4024800f1eb101e601985b900f20fec1e84079806616e41dc85bd027201e4068441388ce1f5c53e440381320eac0ca43d18aee100a1dcc0470b7d0eae1d58099078e022404c816f00650eae04c8317809217c2140c0431d49098e338811c83c33c9c1fd8f248133001404c41278092188208bc3b9022e0d1204cc1e1050215040f0828109d607841408ebb0132049c044834704c60f4431a4263899a3aea04cc1e1050213ac0f08281011215e475f83470b6a08642f983f101320c5c0db862d23a108e63cb87b3047107861d5857b0b22078426083ab0502078404484cf00a2098a09ac7f10269098e13180a31d663ab422f82650b35098e1a38ead1d6a3abc2098a951d66098c72b44cf86fa0782197c601065d0eae14081e1024e0eac2bd849709823b0a24bc60d0c050eae14081e10112125c2bd84cf1d862c942da8a231d9a0eac14f876d1536390a267c30b1db21894132800f08c23972258c0431ae512860218cc8892f0a040f0857b1d4e022475685371d550a06025804903c20a0430681270af6130430190ce85030124025857b0502434418590e6850315ec04481e10502433c51190d7007e37a41f5cab109420caa1e8c5f3074e081c10c83d1099e0ad419ec37506790a060f08089068e0c2c1f590ed04c60a047c1824f08c2145a1f5c3e121ce117c132849685570fec87a41e183c20aac2bc8edd057b014475842ab809607842bc82bc841b0aac87541e183c205242bc804903c215ec86a41e18112049c1a384cd0c69049e09383eb0962)) (q (ReplayFast.packedGroup 6 0x3f6a02ec05d01f2040c12480430aee16cc1808e00820703e40818107008615dc02485bb001a0c046b84107808601442bb83251c49040e07c805d0086040c0c68e1701c63664083804d1b5e13fc31881e7080a053c0a583f0820f040c024818f00e635a2081c0511c2903e602e807101f2040c6fd800d00923592081c103020e045400684ea822b0454071800d002211f208ac0d7005638ac42b80111b39041e0248051001a35aa081ce1f053e040c49e8e18820736140288e15009235a414f85b9140212cc2bb8e1b0afe29ac3c78e1d1c2e2b1c8ce40f9808601c203ac479017d01c602e80711bd6379c03a8ded001a166a03ac02b1bde038c0088d9280e301c402e8045084a0f7a038c05d00e200ac1bf80411fb6137c2bb90e115ca064a038c0712182003427d4071807e01c4008800d04e901c61988ea9001211c202ec05d00ea01c407c8cd3031a0e4207cc04301f1036e27086130f86036c06240f980e2017403a82c109ba16ec2bb8d370a9e112422283a3060501c603a805d00e2040c0c684e506ba01441ec846f1b0e2a0c004845d01f2366a081c18d0b6615dc6f987c316060c140d94071808601d402e80710aee43242d987c316060c1418a407186ba01c402283df03663c7c0048a8302063e0a03ac075022a041c02182c0822b01d402e8115024a13942bb805108de38a4712860d13d6388c42b82ac824b04541ae807500ba37b46fb8de71afe15dc0258df31ac618344f58df1078213cc3c9874f0012364c128803b051e117405f8df4822b010c03a805d022a011486141158aee0ffc1ae804507be43bc875860d13d643a408a853f0442127208ac0bf08ba11e47c180f984a200ea05fc60d012e10c203ac05d00ea03e405f8cd519ca012466484d90223137c0048a01199a215c66f40f980ea017405f80f90aee38042b6837f09be1b540c940f981f204942bb804d1b6e126c306825313d646240f68db481f3137c2bb85b50efa06e40c983bf1c7238dc279829f0eb502fe021807580ea379c6fb805d0aee37cc30685b514461e3c4f58df505b637c4092919d0ece202c30a819280eb017403a85771a6e16d43c782db09b501d602e80710aee16d4864878f05b60c52038c35d007e01042bb807100ea094c23b80bf0c1a16d43c7819305b6134426380d102563d3203ac0f90b6a1e3c16d80748207094422e803a81f3123c87d40719dee125c792405d80e203e427e80f900e201740818456820f170c66d410386620aac21c84f5008615dc6708a2319c6117c1298103244503e6038805d022213bc2bb80431c5a0064219810701f1044602e8071022a0d54088843907d20cd208ac11502a2044208ac35d022a10e42bb8209020e127a08ac0e3008635dc024804d1ab216ac6bc407180ba01c46f78d33094a0cc40ab81070b5901c602e81531e3210e469583e91bce01c408a415382a6334c1608cd301c633fc26d8cd303ce00fc0a58cea82a70d740aa8d7f087215dc10487ff1be637d422e860b0ce2160407881530d961acc14380b482ab0d7403883ff0bda0452038c35d0b7601c421c857704120554083c35d09fe18c41df839709e6223c19c40718b760d741988157041215dc0f0405d80ba041c03882ba821b16d4086839480e3041c02e807109de104c27ec04319b9104e2bb80431c6238b414f80491ada13f42098e2e89fb0cc453586091c5607b48c4824f0e2a1e8c2c0876088270d7420980091b39041e083805d02220cfc0a884f5808633520a8c37f08720d742bb804302a10f961f183e489b30134667449f8086013424dcdb7144636e2083c05d020e0d5422bc0430723014466d435586ba148c2f68335808601240288d6b055b00246cd410780ba041c15584390086339414f845719c6288c40242ab8086332a083c0e306ba041c21c857700860aac02482ac859b288c71d42ad8ffe0824511859f001235ca155cd9f009200246b8410781c6010c08380091aed017602e90c51bde129444a8d3306ba3c842da82ab04a611dc7c280090599017602e8d2b06ba3c6421c82092196379c2bb90c914460ab20aac04100eb0cd47f1405d80ea10e402e8cd306ba0fa42bb87ff0412364c6f9845d02aa37d202ec0750872017415682c1808a34c2156c3e90229055630486710b02055208ac3df008a127202ec03f01c601d421c816d022a16d415682c10c2e288c69c82df08be094c3a687f7244619440c5805d0e150ab61048d390aee288c05f411581c601d421c835d0aee082405f8115144600247c5411594463aca05fceb100123e2203acd7f1e5233d41ff835d0b6a15dc0f082df08be094c27a87f7072219440cb86451e4501c61168071017e01d402180f9809a36ca03ac1b30ada01d421c8043024a08a46608765009a12cc8b58ccf0b6a0d5427940bf80e202fc27780f90575043626c83e481f308b40218cdd1c620d742bb829f009238b41148d6d0eca00248b58d9d01f2288c71740bf80e2043419f85230872010c2378051017e0a7c714410d80e20dfc08681150872010c66a835d0aee054610486d509350456038810d0223010c6c0410d845a038c03a84390086127c05f8295053e368c2bb877b048238e205fc22d045233043b584b30e3a02fc08a8111021a0b240a882ac893f127c275c0491ae9127e21c829f0092115c6b985771446) (ReplayFast.packedGroup 6 0x27e04f806d005a01742bb80431c01027e036802d00aa017438d81d880db01b404f90eb035a113a04fc09f00da06b452f80d3036e243c144824705a20b240e481bb07f907260e485771f12013c3038fe283933dfc02786071fb106de0d682e900db027c02881ad14be034c0ef85af0512091c16881b7037601b20dbca5f01a60a2412382c905a2170448781b7009a008c3038284836f3e64303836a835b02c404fc09f00ba069686480550e3615dc85f409f80a2017402a91190e3615dc880402d805a027a07ec04901f906867f280411be9027e04287d501a6077c2da800d013d067e6fa803f1d65027e04f89aa82ab01240218d5882a70d741044131842e0d0208cc0510a3102f621d80bd0ab5043e0218d6881ff043c2bb80fe821f15dc0f8407180ba015402180490002359202ec055000e01c402e80550002034207cc0f91bd5040e0cf8de880e3015438d807f00aa0004240805500ba000408785770b6a0154001805d047e06e424b807108f501fe237800100a9017602e871b00a9017602a800700ba01fc02a8647045a040c0218e0d03da046470885810dc207c2081c0550376191c081805c8223010c703407f808601fc02e8055022204c40c681148263191c11681bb0e5a012409885bb160600046b682251ae504c60288e2309de148c0d9846f127a10e414a80770ef6366a088c11100a901fe021807e8223191c0dd8103870e01c202ec04300ba0154088804902050456000846e8223015414f81eb022200040aa411185d601c202ec05500860174709829f03d600046b3405d8086015403f804900ba040e0008d7480bb0154323822d00a2012414f893d04521d948b591670aee040c08a81110b02017471982031c4504565848af8822300046b94103809213bc6b681071c5501fe02a8049000235a202ec05d00e306ec323872d048e0a3408e405d8376098a02ac05500e2015402e8103022234b403f81650b8634c203fccd300fe003401f8cea80ff34cc697807f1a72183c02284c91a610446081805500ba0454088816508ad0456081805500ba04440218cdd022a04c466c411580fe338c1098cdf03da0124028804d1992336c667800909fe0fbc66641118086335a081c05500ba040c08885c302a234c2088c055022a010c672829f03d633242e1804d19b60444667411580aa017408a8043026301240068cc8822b040c0218cd919ca337414f807f127a338c0a98cdf14d60b5a081ccd7008634b206cc04900cb010c6b2405580ca015402e82f7034901960d0805580ca015406c810302ca09b4098410382060454095c56121850456081833e81b30364081c06500aa017408a810302560594098c3a702620d1422a83510abe47dc35b849907b606da07ec04d01f904ae02e806500aa0454081816504d9040e237805d00ca015408a81ad036617940818009154a083409584be835b148c0d9800900a2010c0a98e251b362a94095c23704a210cc2b3411581ea120408a812b2199067e0208fd882573c6c86a8237031a0afc09590d0822b04540c5c04d056504562dd818d09fe0efc20a80431c0e382c1b0848c81db0024777405580ba01540768115217d03b602a805d01da010c0a88df881db015419f40cb83a206b40ed832303ed0156032805d039201540a890d5219a43646f48f1b090200fc02082371fb200247bf8251155e032c2b390d1044210cc26f838b21ad01560e4806500ba060c1ef80ff0012040c076820d097e094411885e5046e03842b38433068a015431185cd0c2209ac48640cb84a21964070876523c6459c49b80cb0316062429282e7033e07d43b841c980ca07240288043039e054471482e31c45073e16b804300a2054c2378d871c2a00246cd82dd01c21c9434285fd0a7d0726032805d008612040f88e131b06383c14f823704521d948b38107127a3832083c9eb07c6280453c82b103ca14c433786550775019602e8065020e069417b800d07bd06960068480820f041c17b81a1801a11ba083c043009200346b3410387be041c004855d008a37ac6f781031b25064e2018ea882af09441634155879235d20a9c051008611bc70a8d871c4200246cd814b84a211840d283d105b904962dc8316822b04946f34065822a01940a58de700923594260826d09c9052e08a80650086049602281512185045603280d980ba14e2032c05d01b216cc33e812505ca019408a8deb1bde01fc257406585ca0064219804900a2010c0a88e151ad638840048d9b00ca0b72092c019086604946f48e07009a12040f88dad031a13fc7058009077e12dc6cb4125803210cc3058043219a01140208481219e049422990d1045a04ae00480771efd036602e80d9025637ac6f4815107be00246c982dd0f2a326402f84c11bdd04ae095805102a238a414f81c9127a07940a541518b6a0e9c190414b80a238542378e23001216c45708ae31b3614fc35e846709d904ae709829f0092359c0f88a231c2232740f281ed14f2383208ac0450982045206cc16d0c2e01742be8043008a010406c860d0982049686786031fb1036606c8115876a041e87383df21b63c7c0048f8302070944230831905b9036606c90cd21b2434486785b51446435c22f825304220b7c634876d0fee1c2c0c5919d0ca6067c0d08297039d01c627a8d2a80bb017403840f98082)))) (q (q (q (ReplayFast.packedGroup 6 0x15e40edc025026d07562b8856f0bd5074683d81cf809a3f2a0e4c255126d070602180511bba0ef485941b7804a412c010912e836b0094816802121c906667b58f710092003472a417d8092012c840417788b20e4a09dc02b027642ca0b3cdd7007e3a520afc21906660b620a6c14d1cca00fc6d3414d8082093206cc14d0af6036412c805501b2057c02880832201057e0ec80d980aa175c06c800d00a9053601285f5004a015406b85de8283035c01585a6826f0034072405580aa15ec0128123207904d60248ece824701542bd802501ca00cc0918051207e00742dc83e315c201340868fb6824700944e18054821701240268e78817f0db405f406588be0a4c1048123026a1eaa02ac05504b2012402a810b0e760192085c055018d01fe024819880ab015403f810b220643fc1788401144644242da802105be1d3408391050e720674203410b82162bc439d82488217042c09b800900861cec0e68d94826f010c39d8dfe821716640048051067e0b3c7c8407f804a40ec81e803300fe06142f740df804a006a059c4670d5e07e410f874b06b60efc18440938f2a32640b3405580aa009404980b3221243fc81d802122160bc409291050bb600247c740b3949e081422580a706ea0d0a053c52d0012121a049c025071a024c05385790b6a0e9c04a804d1fdd029e012801d05ae178a049c05500fe008419f80090af2045c89291210766444203fc0250bbd01b64f5853280ab01b4511805480db0154036861100fe01842b6407f874a137c2178443071d015602a82f080e30144295406d804a0e3202ec0332095015626085fd00aa037c1ec4055804a14cc2bc8398804b0094016805d00a901a618182f31571015602a80711bce000427d402580fe029c0128f1f00920034723402580fe029c7958f371e3e017405880d31e5e065c0dd8cf706ba009479d80b300923bac0048e46804b01fc0538f371e5601740588f2f01a606ec67b835d032e077c78f806d0c1a27ac79e81ed0e7200943a680930f2a091403483ad072e11743cd8338814f029c09b814d021504de03680a703be034c09b817d0ac904de09b807f014e077c0a080d3032e02c40da81770ad6213c0db80511e4233d425d815f06ba0cdc1a541b583be01b452f85b1038218bc4f54137814e077c069806d036a04dc2cb8564836b01fc036860d13d6042c05381df0282034c0cb80b102ee243c0da41b780a23c720dac06d07f2002403a80511e4e3c8c18e8e4082ef3ce479a8f291e8a11cc67d410b80fe2c12053c05d039101fe0bb80a7021601fc0da890f042906d60bb80a700fe042c024890f0022003472e417780fe042c861800d02ed042e053807f02160536487800d00a2103a085c07f001a150a053c1b700ff01b403f80a70162297c06981df045a073c88690db224e052c0dd8d4907aa451430485810ce206d40e8913f0872013401183851f4209840a681db0cbe02dc365837b021507462c0806d0bfa04dc03a83e0839f01fc0ef80a703a20f540ea81e503ce073c02480091dbd079e0f2807f0162029c036814b03aa074452f822d03be18242c0867104c206d40ed865f016e1b2c1bd82fd03ce008c02690cf21de206c87341e784c2042a0f2c07f03be07441ea80a703ca243c7d541e580fe034c0dd806d03aa07440ef80b1014e18242c08671121e08c47d28f991a0a093c21c835d0401076e30485b10b0e1b4432f86670ce618cc20541d580fe077c0e883d5014e01b430689eb03b643b40248edf07b2002418281d483b701b430689eb0b0204dc03a81d583a201fc05381d5121e3e0a0eac06d0c1a27ac03f80d3037607440cb80b1014e075414f890f127a3e9a0eac4271aa245547d682cb0e71074603f80d30162029c88081d103aa445422f84390ffe0d7457941d58162440486180d3032e01b430681bb13d634f488b8a5b0e723e443a680090f2a1f4427941d180fe02c4053910101a601b430b911b0aaa074488a84390296160433881bb1a7a0d741f48f9104c208020e8c06d014e446c03f80b12202430c06981970bfa445c39c874d0f2a16040dd81371a7a135c05f41cf814e439c876838915f210e486741b585ea108a053c07f00da029c2d986b301a6077c2e8817d8b2e2aca0a5ca5303aa05f40c081b504e1029e0a580a700a2012c754414b80fe0744053800900a2243c7c040a780fe277c0e8807f014e076c0a580510162073c0258eb4839f1a040258ea70872057a0a5c07f03a2029c0ed805102960d740e784390bda07940afc35d0976484416987ab0706057a0e7c90f0445052e05381d100a2073c87b90d9029607960048f8c839f029c03f81d103b601440e790d10976055c2c941db83b60144487800919fd029e0e8807f00da1834053804b03ca01440ef89eb07aa01d475941e5830600520edc051009633aa053c06d0c1a0024028804f121e3d340ef89eb08fe0f541188f8b049e160433880bf016e11ac1b782b5014e01a20e8c9cd00fe277c0e881db00a234ac862843900960fa475280091ef9076e0e8807f00a2076c7be80090c51076e695835d00da183406989eb032e431c01383c104f107461f981cf816201fa0e4c04509ca379a0d2c0b70665023e26f8095011e1df204fc0451bf101b6036809f005a017204fc06d005a027c0d241b7800e01520d6c5771c01) (ReplayFast.packedGroup 6 0x59e04881230149036e09180da82b3056400981fb156609242bb8159002600340bc812302cd07ee2c1815882f305642c18159002618dc04881fb0072048c559824902f2077c52f872f08da091a0fdc3dd02b3048c09881fb06fa08140ac85cb0272001409181058b0a06bc082840d0b510816318842883f7056409c81df05950706005817f03f60c4c123411f835e0374007811f02fd056638681388263048c84c867d058208140484123898a05640988139099a070404882350072048c160423582b204c409c81c1024616cc84781dd86020a120acc1c1024613140988139203605640fc41c1804204c414484cd02621314091810f0042415c2f481598c3a0d62091c4c502b204c409c84cd068e070401085330c3a048c0ee818f1e0e418c832843b046e117c14141dd838204c4010810f02470d1c0919028838313140988139099a02440ee82350492182c00c84330382039c14a892f08be0a4c3d587b322d61db412c9165057909661148233104d039e07383b104b107060988139046a09242d9920502b2070484142358af20776098813902b213141a3901701ca0974108861d02c6092411a8f011a3602f40048f5682b304c409c8131098200ac3e182870a6504c62668025058e09ec0988025059104c605891d50c16002c38681af001e07740bf826f02620d142e5827682630cec39a815902610b2e0288ac885931334163c0b10a29081685884ff09c616ec10292050afe0fec06442c180a241fa15fc76f0b510af654590948577014483d428b84a2172414585c2856f067408942b38a2a0cfc2b080d921850ac604880d921b50aae09c829d8086377214bc0431bad0a3e06c908e851b41fc83e8d251ed60fa4841428981b240a2143c021050905662a9850502b109d60068274850b15e412442818aee092213cc71304e10926843804d04f2408c8438fd305023de4124857b2142189c2ac843306b60da4856856921760d24138428180120914843427984f20244140802d1bc10a06021908684f30144843427180a20242124d08700863782048c21f203a0244138909b0492420213ac03f00f509c6234821f89a602c484d816d043e429c006812084c7014c28a42498492152a12cc3c70c0a039a124c2492166189c219855906b6175c85390810ad201247b9824d801201ea124c44b0c4d0916024807a843f40742bb90b50242087c28a4243809208fe006807a843f0d1c78990910296087c8598009000218342608f731a4e426c1ae803b216e03c422e846b069a0424121878c81e319c42c0866305f203c210fc0b12136087c0008d26843f3c4c21c83e900123dca108c0332035043e02881b4818f1694866407980f2031c0d780d30026043a063c21f046201e43fe80c7035e02d412f80c2818f01e410880c705023592063c02d018d084603c81af000a01e4069817f08de08b41858481001e11f4108835d047d031e0638ea4847f111c2588eb2843f01e410f830b016211ba10fc079127615dc240410f821e3aa2108c4a119d50536185846e80f7087c03d81511d29050e21c85dc80f701ec2da857701970fec118407b80f63a5c0a68e9b1d263a8471f84390286326445b80ca8287035c74e814d1d361fdc2bb823102863a8c2e380cb8022395203dc5b50196053474d83fb1d42117c71f8439083a01ec3d584c319d1032e2bb823080f7053474d857b01ca001c74b80031caa12dc1df89df072a032c10884b300f500ee2338255007508c615e822384463b72112c2550fa5088e758822300861cec6b842238292009474f81af01a635c40218eb0829b088c072821f044a00b40a64225843e137c11282071d29089610f8577092e3a7a111c21f0af23a7c17684ca844301fc754421f8e523a6210cc0250042039210bc29d0869085601590928423375401f8e92841b10cc00c82b6831f42cc012802120bd022e2bf852f09d214c404540fd87863f9a07cc18f01f1034607e80d0840b15dc856420380863f22100c025003907e620d902083eb0c443b2411d8772280426883e4806f474430791d1035e182c08e876f006d07ae364832e837b0634266909c82c7292c1bc80e9095206f2054cf830016122a03dc46108421eac8b58163009202a403d908482c7118421087b30eda1eac8b386e7077e058c0908e9100862ac46b04163804a09440728549044d0486394908100923a62077c1af02fe03bc137811d0ede18ac33d40b982724052040c0250066020481b80b90bfa40c205cc025010240dc0da903901ca060c05c80a706b6058c000812082c7009478180e5206a2abc0b140b988c23d6400480e4814f265c37f4081804a00cc053902b010216c42bf878f03d640c2053c02501ca029c2338162814f00940f59031006615fc0128f0304a6190c072834706221d941138659045a40d4306878f089602e4216842f0946029a0f5c253036a009481c80330976117c2bf842106221eaa0dac025004206d401981eb206215fc109903704a6117c4d78f030fbe40d20f5c021004a0eac0dac67d036a0094010813683cf0fdc57441e5804a057e2bd80e482530da40ed802502520e7c00381e502be15640f3803901b214a20f3cd5122b6122406c90ee82bf0e040af41e5804a04a41cf836903b615646c681e500723d0c01f82d51c9d079606c8f2882530da417b85590252)) (q (ReplayFast.packedGroup 6 0x9c030857904b215ec124804d092e3f32030c061004d018e015802700c600ac6ec802b00d3010c83f4027804e09c4034402780d2009c012805103f90206015841080d3009c015907f0056009430c902c804f01a404080271a4a000409040818132009c034808105d613040da810504a215ec86983cd21b234b412b90d7031e000404e4081820a15e469b83cb01aa0452034c027013209c40348025010200cc3e1809f1a4608f42fe816320a9027e0128081006615fc128829f23d6044c3b2819722d61fc424880510bfa4192040c579010206f4028823100023532040c02100a24562034c02505d600cc26080990af6014404f4027813202a405682eb00a21304013825101020674320854c804f130400b802b20fa42141ae83c1009e24d42798fc90f1a3c34380803b004e42240cb8069017d02b60548099015a009412481170aee0b1c83e411780a202a2056c0ad049215e406dc051040902b60568051020902b6128819d0af219040288123079502a604c81a90122094405480ad033a15e43208f3e815b16dc01585f7209a04143e1811706e102a604c84c105d600cc2bd809fa19e08640d691308133036c04c809f03523d842bc857b05123ea204fc0db01520266056809f00f2012404c409f815a027c0158014824b15dc0f34099815a04947bf815b0131049605681e51ed617fc3fd40ad801606540128125040602b47ce85791eb902b60568a0109a21fcc0e982fa832b04941018194815b0494056820386620a04012839a815b02b40cac1911edd02b60568025006609bc092857900863e740308d9e824b13040928f7f009a09da092c125015a06540ccc0250a69065609280ad0af600cc24b802d1e9601046c840ad815a06640158f810092002c72d40ad805606547d184c11f2e105c0564195882e098c01580db1f4206540168d98832b00ac0218f80813f036c0ca8203013e0bac7d485770bfa058c7cc409f84fa00041dc8125000a12543e1809e84fb107c092839a8407080c7b2857b0af23e6c2608fb0840700940028f76832b00ac2ec81951f02080c019826f8af609ba101c025000a3daa0cac27d032a00940028198832b09f420b820303290a262608f98850f0244141c18d02b109f6000827d00920094002807a84fb1764019857b04fa012426080db0af2088a13ec0491cb109de24b8f5081b7036c028804b0016395a06dc0db004a1f3a06dc37f0272014410280db04df3dfc26082a481b7036c2bb857b00660bac7b342038056080a06dc02b01b5098e2bc819483d707ac072425d8af203b411842598af6019483e42478af20bac86a423d8aee15ec83b4237804a3d1c2bc8f0a846b0364846421f81b2405a10cd04d004244d210ac02b041b0a3c860420580564054082902c840715e42bd8fa309823e5a0fec02b20ae15e42bd91430982449a0fdce5900023e7c2448d0083ef0e9c19e41f19c0201047f741eb8af208c20f3c125049106ae0d58585057d05ee2bc824909821cec6ee415982b205440bd90a4821b13fc086410b804a198207ec10b01f9070610c8e4e8317148c2f241038316040a078c60901e106f614c80d8835b215c06c41a9804a087a0d2c06f01c9063e30482a082f705642bd9027005a05ec6f2415982b202420bdc0432115059e2bf85b10f1e0a020b0c13920350566028908a8297013400e8fcc8287039450085328263010c6ea412389823c92087c0411ba50416012902f010240a207fc50f097d036e0288f808193189c3048671034902be7b680d91ef902b6012857b0329027e189832303ee079a042c0732132423c27c80732132021452f809120fe3c441168439061e3f3c09881fd216101ce39d82c101210196260828480c7018c5968fce806f080c6d3401d803a01cc01b814b0b66019404f8637160602bc1248577024613fc1df90a3015a3dbc0048480815b02b413e40af8b660074039803702962c0c27f84e3019100de032809f068e048c2d98585027224ec0828005006e481458180ff015e14fc29080db1aaa050c67c40db86ba082421c855c815f07c42c54073813e0d1c09185b3015e161409c893b020a481403940af803a048c2d9908d015e138c27f8b030aee032484b40af803a02bc1318dd4815f007431b82bb0121027e00e81230b66056404f908d02620c04140409f803a056409185b30b0a04e449d920500e6004c082407380e6027c8804073835a01140b04065803a048c2d9806502b201cc8e8827b0c1602bc881406581b6043c1a38065003a424c862893b020a13ba087c0650b66043c8e88037101a182c0b381af023e05e639681c0820b06bc00281230c6208f4082410f803a16cc0a5818d09c613fc0de8b030aee42ec064c61d0191019600e813900ca043c0a5857b0379043e09c8065003a048c2fc4073803a04c40ac821480cb04e400e901700e6056200ec18300ca009400e81790f86063c010810f208105e60128021003a01941ab80db0aa10156012805520510196012802100ca048c81d8025003a0084087904c80cb0094010801d02f216cc0bd90570bee16dc00c81eb08660194832417b804a00742e241798042009402881b5205101ce01980e5202e01cc0a5416783ae06a40bd414b812214540b38069850205e40348051029625820bcc12309c208340ac834700a21ca400080090519) (ReplayFast.packedGroup 6 0x7b464e912c811b010c66c857b0e7634fa043c02501ca01241b9408180f2060c012902d1a5e15e425c90e31e3a12241064079800201e4002824520fd01e6000802501ca01e4040857b08210206000802501ca01e4046407f87f6043203cc00115d60e9c09a90da80eb117c3ca8c9914ba0d3c149842109260fd428d84f106c501c60d3810c80db392c06b8e4680cb00343944063830a3752030c139035e003c09e80c307f6096c12f86bb048209a438640238a1a120c011405d80323c8201ac019086d00ae016809e804f01440d4401980c200ac0318019004a0854013808720fd0066030805d0056031c0308063042a009c060805d005601948259099003244b4040822f09123cb200cc06300c2017401582150032009c21584790bfa025c01a406580c2018c10a80270012057a031c13900ca16d4015806100c6017487f85fb063d0196015806300c2019449d8dfa80cb00ac0318061008a4432030c06500c60194030806d017e0394012809c80db0194013805d00da0094038808720f901c6012857704920bac04c406d80c2017410280330586014422d89ea80cb018402e806d00e204e40329105074201d2032c05d00c201b403881390aee01948908075835e161430085fd00fd019602e806100da01c409c80650c1a06bc2c280d305de0cfa038c02b00aa42340b3909480db0174030802b00aa01b4846857704920184015805500ca014404885b50496073a036c0610bb200cc032805d00da00b40ec857700c21764019806d005a163c2da807100f217ec01f8e0080e317ec08f808f015101b603085d9006601b40d780d31bfa00fc07c406d80a20196030802b00aa0174814907b217e15dc864860d035e161417780d30255018602e806100ca036428e406580ba0264032857b048d019604c805d003201242bc806513d60474306807080cb0bac118406182da04e402e85f90af20924306857b13d601d202ec06100ba05b426080fb0092012c28185b50e760e9c04a80d080c30184260805d017e040c142406180c2017602e81390362019402e8139098206bc38680ef01ba075c0bc406580ca017409c84c104762a4408f4065801e01760c8802b00ba009402a80bf01c9017616380db01210066015805d0f8614cc13d802100ca006202ec01904f600940b2809105760a440134019803201b42d9861300ba474401282808033131400c844500ba045417580a1018a033418d411589ba1bb429e8116814300740d9406d8b66184c8e8805d004a0074050405d80da15ec13d802120fa0174029829680bb0174010827b0242375c1578091003a013c08a405d8242184c01589eb00b904862bd806d8c2600ac0364117803211143598ab309ba0b140ea80c4822b006c1578da68207036458a40a98aee07c2052c1a1009a2c6a04cc075033201d40318535013206a405f809d80f600b40804099804e00243944075804e002404c803300c6009c05280210152040c07d809d1d9a0a7c64e843f00ea3b2a081cea701f713040f540a9813200cc07d80a5009202a42bc84c100920084025815d21d502a601080271a5a3c6c2bc848921aa01d486b40a580c602940c880a900f5029603180990066024403280a481f7000c0134099804a018c04c907d017e1ca40c881a8817f00240134099804a018c013808780920932031c00f004f009c09c893b00c501fe0d5844c80d7095409c8585035e05fc11682270eca45ac3f882550921018e03f8027005602fc081858f01f6021c2b9860d0efa0efc0c6803f0086018c01380990aee01e408e806b21f6151487c40fb81f6009a081c103004d02fe01380fb017e040e005846e81f7002c06840bf804e056c005848080ff040c0138063027202640158005035e334c08a84c10bf637a403f8d7f06ba00ec6fa810901f602fa08ac027027237cc2bb8de904f600ac077800b037e11ba077c1b101dd040e01380fd809203e6005807880ff002c2dc846e80c7009c005802b00c601fc6b4802b00c601fc0248dea80ff01fc01680f880ff009c01580fd001601fa07ec02b21b6002c025822081f304e4013406380a600ac0218adf06fe00ac021805300c603e408180fd21c5040e01590cd0c86021c2bb860d21c103f657281b880c700ac029815b01f1018600581fe804f0264013806100c603f430d8099004e018403180fd009a040c015803d0af216d41d380951ffd040e026802b098215ec24b8ff281fb0804012802b205a039482e81ad06a6280426f8450815b0394500803280c701840138201013200942da80630e760ebc04a809f020603f405680170af609cc2ce83d28207009c030809900c60004012809f0b6a0ebc04a873b040202b42bd85a2815b0094031809f0b6a0ebc04a873b0af60a9c15b84bc813f027c072406384020094031820102ba040c24b80ac820715e42bd8415079502b62bd810280d7010c02090fd092e3f9a031c0e5023a00ca030c06100c64214013806b024a41f2035c191004d018e0318061004e026414185b50cfa0bfc844854500d60efc10b877d1f910186030809900c6009c05685b500860dfc6ef8287053e01ac17f8de2815b009c0308191008604946eb406180c2000403d8027015a057c024819120f902b6016802680c3009c016802b00c20052054c04920f90186013806300c2027e105803280c3))) (q (q (ReplayFast.packedGroup 6 0x4c01e8031003a40a4082800903dd001600a8005006b00040724005804a004c01e8031003a00140018f6b0aee06ec3238249045a3c3483d84390ad225bc1ad85132111004e0098035004a003403d817d006a009401b802d1ba500de01a802504e900d600a81368063006400e88950032005481880252106001400c801520620094841800f0032005481880252106007469990c51f0a00c401e835d1e4200ec03090f48063006400a9031004a004c841401d803200c400a9031004a420c00e90d080630054018803520fa00948154035803200c400a8035006e00e405c807b016209b428a4039807a00540128055020a0394781800102863474259800902ae3d6201bc01503b608fa01ac015034a009405881008063008c09c8005035e34b401890d700260184007803d21aa3dfc0bf822d017a3c6a018d0bf000a34b409c81af1e36003c7bf846301c229bc1124023827200760d7800b01a6053200ac57b002a00e401e803702da04e400d8035006200842bd90d91a5a06741e5801d21ae117c0118592807300e42bd806f002b00d400a8480807300d42bd800d1d4d00de01b80350a3900de01a8015006e15ec07a4037806a001c01e854d006a00c40b68139003608cc2bd83cb0b6a288c03390d6806b00dc000816d0272005401a82b30036062c01b80391a62067410e800901fd00e60b68139002a00d4159801b031600dc022828b0012364a01bc035002a11ba01ac037144605b400a8579006a07ac01f8df2806f005401882f7007a12ac0cf803582da04e400d82f7007a00c400085b5012612ac3a1857903c200d40ce8037039605d411983d7020500de00c82f7007a05b409c801b006200842bc81cd040e0e9c2da816b0a1205dc004808d1f1100d669c8a231a6d00c60b68035003200dc0188ead002a37bc2bc804121e602347ef40378032005426740318032049c00ac16d0272006c010857b002a4364018803d006e435c01c8ea70096433c23a800715621afc0f98d2d077e03dc09740398af6005401b8031007a020c8678039217d00de00a8031007a05b41e5857b0272006c0088a231efe433c0258f1b07a6067410e90be806305b400a8035079615ec09c801b0042436401b8ea70062435c51185568063086c018403782da04e400d8015006a0f2c2bd80011a5a067400e90d71e360c3485f403187d6433a011c27f01661afc869401d82da04e400d8d2d033a008486c86090b0219c451190cf003a10cc31e822d00460d6c053845d0cc6093c8c190be804704e42898465027d007600c858102da04e400d819d068e48443d5916b22ce062412780090cc602dc22e820f01d2187a00ac55900d200c42bc8627086615641ad80150012008c39d81e9003900c600c8015001215641ad816d0272006c01883cf00ba3e1487a819d08ce0ca2018c015001215641ad8627086615a421e8f8a8047006487985691f1100762c0816d0272006c21980210666028c3388609016e093c00e85691f1a3e0c7c392112352046a00ec01902da04e400d83cf21ce43c40ce811b17de062200ac0190e7600dc00c873b0c4e10cc2ac835b00460de41a3816d02720054253812d03d20ad40a780310ffe117400e816d0272006c01080a3012e03c41f3403781563ab200ec019003a3ab439d80aa803b00742eb803c803b1cec21e863b21d9006e00d8047003a056401b857b0af241f4124805300f60c2c0be4053811a024428a84bb00ca00242ac803d06ca3daa023c2710086011c03c8083048900de00c816d2106011c09d82f70831006e00c801b0832006400d816d2106011c09d873b0539006e0b6805300fa0744040801b0e7600da040c04d021e189c2198f0d04660ae203ec307009a1622029c15900a601f404885890b760774023405380fa02440b68053050901f60b6858c80f315ec17b8dd680d30da401e405387da014a023c03d00a20244023806900f215ec03e814b02b101f614f857904923c3c54d85b50ed60b7c51190a280f301a42bd823480d3014404880690e7604c2034c03d00a2011c048873b00d201ce0218d7c80d31cec0b685790492014c0ac829f1536024c3b54053874e18c407381e31639011e048804700a600642bd817b2139011e00c816d055500f60238139007a01cc0348080807b011c09c80730102010c03982cb007a436a039c07906fe01cc03e80851e3a012c1108001032634bc0ce821d218101f603c804700f90216028807980f201ce0238161027215ec039909880f301e40238139007a415c6a490db056200840ce8049228e3b3c14f811300123e82040cdd9010200f470a408180a237aa023c0470102046400c8025127602148544081804a41fc02390db035e034c5644047804a0dfc03c8047010e023c040907f1a5e3f6c86085b5003a27d487290e31e3a06bc03890df05c2003c7c04081804a05b40218049005a02046b4408f8032009486e816d01020124768408782a200b40478577010d023e016863f21c1021e08890cc808f0094026907f001601340238ea88103058401680430016376201ec079004a0204043803d011e412c3898532811f006406c802506ce416201ec0870402036401e829f054608042bd8579036e453c046c5f3040e07dc32b403d81b202340ce81130086021c01e80091b3100f62bd80d90e76082c01e91291446) (ReplayFast.packedGroup 6 0x352a009c0050032002c00a8013008600046b64015800a002c024800f80220064000857b01aa3b12005c0050022003c005801f0002001c01e857b0092005416780030045005600a801103d615ec5118ec28047000472e83271cb1007e0028011003e01242bc80050086008c0018d9a803f004400d80050af2190c0248043003e06b40118e250146388a011c5b50002032a005c01100360074002804d001e190c00580230af60944016819d008600140088579009200ac24d8cc919ae0234670402d8022007400d82510af200c400f402b8042004400d8cdb1c5206740184023800a010c01182ad0789008e0028011008615e40118005009216d400480ca8047288c6cf401f800a008402184d5059a38e2005c01d000a006c0088049001e008c01e802b001600b40ce801f04661904127802f0452071c0e280ba803f006c01081c100123bca005c011000a007400d85790af60124026825108c2002c019819d0a22007c1af81130f56071c14d87d90e66151c27884410a3e051c09987be80670044010857b04ca351a015c01d000a004400d800f004600f414f803304a2044c8f5819d0eca1dac015916b07a100ce002801d0022006c0078049005a0674018824f053e15e40178a9b006a00cc0768222806b001400e8011053e08a41168a9b006a001400e8609053e16043388a63006e197c35387ad0d7a202c3434035802215e4133402f803600140088015001e0124016819d0eca1dac3b1916719321d040978739038605d41168035006e14ac017820b029100de2c086090ce21c541548662806b00d4019c1e9006500d600e801104660972019c581019100c600e80050812006a016c0110af200b40048d0714463412016c0110af208c45118cee805700442bc857b1a82288c6a24023800a012401580110af6008a015c011003a006c002829f009215ec015823302e205cc01681ed0cda1ce2016c00d00d900ae00e801b0022001414f82290eca1dac3b1916719321d040128187004f070c0ba4025800a004400d8049033a0094079800d19dd0096008801b033a3504041810a80470084011913501063b32011c01b0252008600d80210021007600d80d90009006e00e801b0021007609c801582da00460028011004600540138005002a00940088023048a00641368010802b00140088023002a07e400e816f04e100560028019002a0cb400c8005002a00442d3816f09ed0056002801101ca005400e80010012003401e8533042605bc028800501b2347c7b0906704a2118400f876523d500760028011083603941b880430e26372a00ac015007a04dc0088015007a0014012802304850056008801d0e36005200ec035002b0014016802b002a00740188051003200142bf905f20ca3c1c22f82530fbe418c30e906703ea47aa018c011005603943898014805b0044011802b002a003c04880e50e260042015c005002a00440118025048a0014008802304f1007600280110046036410f80510086091403181a8802b00440198019000a009401180152126014402182450352375400491a311e2068c0574015800a0064012834700460054116817f003a3c54694804900f6002402c826b090a3dd402b80eb0a15007600a822d0302009400e802b000a117c012802300a2010c11c8af70352002439383a919a236440e48d7c805700640028025068e008c0048059100e010c395816900a2378c0a281a8803b00140118244802b00140128023002a091400c8005004a0d1c011801d00120164403804300a2378c1d481a8803b0014012802304722bdc02880430eda06a41138009075209546c84015803200941a380231e2a34a485e801d001201647ba80e10449004600280fd000a00440128015005600b4138402b800a009414b4015802200540138004802b00440128577049200b400a8005004a01ca00ac015004a003400ec01300f500562da83fb007a0064002802d004a0a74012802d002601ec00080050872010c66881531bc5004e024800480230014008813904e2005409c80110026406200ac1390022406400a8139009e3eca00ac09101ca04e42bb800d049200f410880ad0fe6187430080190a0e022a009c1390aee09240728139001a288c10883e3021900460088019000a13dc0a0803d00560064196800480230014072800f0022413400980830bcd004e0028011001e413401e802b0bcd004600280130b6a036407180e50022003401e803307c615dc004807f1ecd004e0728001001e04dc01e80051a3e0d7406c80e51e0e17b41ce4011800a004401e804d000a00cc06c80df040202b47e384b3053e15dc8cf8fc314d63f12008c00501b2004c06f80e300223d22009c04d0009003e028800480170ddc1a64005802a00940078f0d003200c400a800b001e004c01e8005004a349400e835d066210e4104828d2112294c30485810ce202d41308a230cbe198c04886cb08ba029c0ac400f8016004c01e8031003a00dc007806100723b9c1db8f8a8073005400581af02fe08b40308039006e004c01e8031003a0fa421c8f19088e3c9a01cc0050072003c67f40398062001401b8013007a00742b4843919e900de00a800b000a004c01e801d06620d6c1ae8689001e06bc695810919fe01ac69c400b803a15dc00a802504921c340ef800b0959005600a80e50172)) (q (ReplayFast.packedGroup 4 0x44e479986e7001207ea001c011000a002c00085790086000c003809b1c6e02340524007803a001400880210036004c14f804300a2094c8ce8c9d006200ac3b281ed033a459c0838cde8007001400580110036007400080130086335c708819d04a600c2000c001000a012402180031ace0c2c1e240038022001400e800b00260a7c00a8a9b0ece202c54b82330ed61c742d08c990eca45ac00b804900a2001c0078003007a008c03a805f1d9500560028011003a006c00b8013053e15e40248051000200540038003007a008c12881130456003c0cd81710eca1184550807723c6033c25a805a802b05540024013802215ec002801b0042004c02481c1046e3cd40028021002601340288f43011a3bfa009c011000a0084005804d00a215e42bd80150002004c809915b22be023489e4015800a0044010857b00920144770830b1d99004e002801d003600440108489009a3464002801d0022006c010800b04a60c3411991bd22c2065c24480511aa201c46ab400b8022001400c80210af2002c028801322ba288c8a940138022001400e801b00320124009819d00160a7c08980151c9200247764015803a006c0088005053e004c0ce823315361d943b191670e82009c097401380220064005801309ce001400c80130016010c0288cdd0e76) (ReplayFast.packedGroup 3 0x442bd80050036007400580130092010c0288003000200c41298ecb1ae61cec76f4001800a004400d8003000201240218051033a042c664873b19dd000e002801d0022006c00c8001002615e40268049000e094c018819d000600246a98d43011a00a2004c01d000a006c009829f000e000c006803d233a1db404440038022001400e80190036004c14f8007233a1d9c4058a970ed632641298031033a000c00080511a962d2c01280750079001e0028011003a006c005800100260a7c02880071a9e067400481131f55001e00280190016004400e801b000601240418ab106561cec01e83bf0966))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29977 : (runProg 6 (evenMask 217) (s29977,get4 s29977 0) p29977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h85 h89 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29977 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3862,Z7460,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1206 32),Z5305,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),(R Z6357 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6989 u89 89),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R u67 Z331 67),Z4822,(R Z7570 u85 85),(R u67 Z331 67)⟩,⟨(R u96 Z1440 96),Z5564,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,Z6544,Z2237,Z2237⟩,⟨Z3109,Z7085,Z3109,Z3109⟩⟩,⟨⟨Z634,Z4980,(R Z7689 u89 89),Z634⟩,⟨(R u32 Z1629 32),Z5784,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6769,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R Z7202 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5141,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6906 u74 74) u89 89),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3618,(R Z7334 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3881,Z7497,(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z5362,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6413,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z7009,Z2962,Z2962⟩⟩,⟨⟨Z378,Z4885,Z7594,Z378⟩,⟨Z1485,Z5585,Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z6602,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3155,Z7105,Z3155,Z3155⟩⟩,⟨⟨Z681,Z5032,(R Z7727 u89 89),Z681⟩,⟨(R u96 Z1651 96),Z5848,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6802,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R (R Z7231 u74 74) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z997,Z5173,Z997,Z997⟩,⟨(R u118 Z1953 118),Z6156,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 Z2672 116),Z6930,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3665,Z7362,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4745,(R Z7515 u89 89),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1351,Z5406,Z1351,Z1351⟩,⟨Z2162,(R Z6456 u85 85),Z2162,Z2162⟩,⟨(R Z2998 u114 114),(R (R Z7041 u74 74) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z512,Z4917,(R (R Z7634 u85 85) u89 89),Z512⟩,⟨(R u32 Z1532 32),Z5671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z6704,Z2315,Z2315⟩,⟨Z3223,Z7128,Z3223,Z3223⟩⟩,⟨⟨Z740,Z5066,Z7772,Z740⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5968,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z6840,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,(R Z7270 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1044,Z5202,Z1044,Z1044⟩,⟨Z1989,Z6244,Z1989,Z1989⟩,⟨(R u118 Z2764 118),(R Z6948 u89 89),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3733,Z7407,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z289,Z4770,Z7542,Z289⟩,⟨Z1405,Z5528,Z1405,Z1405⟩,⟨Z2204,(R Z6489 u85 85),Z2204,Z2204⟩,⟨Z3048,Z7067,Z3048,Z3048⟩⟩,⟨⟨Z567,Z4946,(R Z7657 u85 85),Z567⟩,⟨(R u32 Z1577 32),Z5706,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z6728,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7151,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5091,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u52 52),(R Z6036 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2479 112),Z6888,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3542,Z7312,Z3542,Z3542⟩⟩,⟨⟨(R u118 Z1141 118),Z5259,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2018,(R Z6302 u85 85),Z2018,Z2018⟩,⟨Z2807,Z6968,Z2807,Z2807⟩,⟨Z3825,(R Z7430 u85 85),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3868,Z7466,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1216 32),Z5312,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z6372,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),Z6993,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u67 Z343 67),Z4843,(R Z7576 u85 85),(R u67 Z343 67)⟩,⟨(R u96 Z1450 96),Z5571,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,Z6560,Z2241,Z2241⟩,⟨(R Z3128 u57 57),Z7091,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z660,Z4997,(R Z7695 u89 89),Z660⟩,⟨(R u32 Z1638 32),Z5810,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),Z6779,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R Z7211 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5146,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6104 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),(R Z6914 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R Z7340 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3885,(R (R Z7501 u85 85) u89 89),(R Z166 u3 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5378,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2130 u97 97),Z6424,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2975,Z7015,Z2975,Z2975⟩⟩,⟨⟨Z391,Z4899,Z7598,Z391⟩,⟨Z1508,Z5603,Z1508,Z1508⟩,⟨(R u112 Z2280 112),Z6626,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3179 u54 54),(R Z7109 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z697,Z5052,Z7737,Z697⟩,⟨(R u96 Z1655 96),Z5859,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z6811,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R (R Z7237 u74 74) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z1016,Z5183,Z1016,Z1016⟩,⟨Z1957,(R Z6176 u74 74),Z1957,Z1957⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6934 u85 85),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3697,Z7374,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4751,(R Z7521 u89 89),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5417,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2168,(R Z6461 u85 85),Z2168,Z2168⟩,⟨Z3009,(R Z7046 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z531,Z4923,(R (R Z7640 u85 85) u89 89),Z531⟩,⟨(R u96 Z1546 96),Z5684,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z6713,Z2327,Z2327⟩,⟨Z3248,Z7134,Z3248,Z3248⟩⟩,⟨⟨Z749,Z5070,Z7791,Z749⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6848,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,Z7293,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5211,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1996,(R Z6252 u89 89),Z1996,Z1996⟩,⟨(R u118 Z2775 118),Z6952,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3758,(R Z7411 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4775,Z7548,(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1409 u89 89),Z5534,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2217,(R Z6500 u89 89),Z2217,Z2217⟩,⟨Z3052,(R Z7071 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z591,Z4957,(R Z7663 u85 85),Z591⟩,⟨(R u32 Z1581 32),Z5723,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z6735,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7179 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5108,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1847 116),Z6050,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2483 112),Z6892,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3559,Z7318,Z3559,Z3559⟩⟩,⟨⟨Z1155,Z5265,Z1155,Z1155⟩,⟨Z2022,Z6318,Z2022,Z2022⟩,⟨Z2816,(R Z6972 u85 85),Z2816,Z2816⟩,⟨Z3829,(R Z7434 u89 89),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3873,Z7487,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1229 96),Z5338,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z6392,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z6999,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4854,(R Z7580 u89 89),(R Z350 u69 69)⟩,⟨(R u96 Z1457 96),Z5576,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),Z6569,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3133,(R Z7095 u85 85),Z3133,Z3133⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5002,(R Z7702 u89 89),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z5817,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z6784,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R Z7218 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u67 Z970 67),Z5151,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6121 u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2617 113),Z6919,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,(R Z7345 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4736,(R Z7505 u85 85),(R u67 Z175 67)⟩,⟨Z1313,Z5393,Z1313,Z1313⟩,⟨(R (R Z2135 u73 73) u97 97),Z6442,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2984,Z7021,Z2984,Z2984⟩⟩,⟨⟨Z405,Z4906,Z7604,Z405⟩,⟨(R Z1516 u85 85),Z5655,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2287 112),Z6644,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u54 54),(R Z7115 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z719 u74 74),Z5058,Z7744,(R Z719 u74 74)⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R Z6821 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R Z7254 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u116 Z1024 116),Z5188,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u118 Z1962 118),(R Z6202 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6938,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3704,Z7392,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4758,Z7527,(R u5 (R u1 Z213 1) 5)⟩,⟨Z1374,Z5505,Z1374,Z1374⟩,⟨Z2183,(R Z6466 u85 85),Z2183,Z2183⟩,⟨(R (R Z3023 u51 51) u57 57),Z7053,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4929,(R Z7645 u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5691,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z6718,Z2332,Z2332⟩,⟨Z3255,Z7138,Z3255,Z3255⟩⟩,⟨⟨Z764,Z5077,Z7796,Z764⟩,⟨Z1796,Z6016,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6862,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,Z7297,Z3510,Z3510⟩⟩,⟨⟨(R Z1119 u54 54),Z5231,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2006,Z6280,Z2006,Z2006⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6958,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3762,Z7415,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z308,Z4782,Z7561,Z308⟩,⟨(R u32 Z1418 32),Z5540,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z6524 u89 89),Z2227,Z2227⟩,⟨(R u116 Z3080 116),Z7075,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z616,Z4967,(R Z7669 u85 85),Z616⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R Z6748 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z7186 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u50 Z898 50),Z5122,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1856 116),Z6066,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2512 113),Z6898,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7323,Z3579,Z3579⟩⟩,⟨⟨Z1165,Z5273,Z1165,Z1165⟩,⟨Z2028,Z6344,Z2028,Z2028⟩,⟨Z2835,(R Z6978 u85 85),Z2835,Z2835⟩,⟨Z3852,(R Z7443 u89 89),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3877,Z7491,Z158⟩,⟨(R u96 Z1238 96),Z5356,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,(R Z6402 u85 85),Z2084,Z2084⟩,⟨(R u50 Z2957 50),Z7005,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z359,Z4866,Z7588,Z359⟩,⟨Z1476,Z5580,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z6592,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,Z7099,Z3147,Z3147⟩⟩,⟨⟨Z677,Z5014,(R Z7709 u89 89),Z677⟩,⟨(R u96 Z1647 96),Z5833,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6792,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3413,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3413,Z3413⟩⟩,⟨⟨Z990,Z5164,Z990,Z990⟩,⟨Z1937,Z6133,Z1937,Z1937⟩,⟨(R u116 Z2662 116),Z6923,(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3656,Z7354,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z186,Z4741,(R Z7511 u85 85),Z186⟩,⟨Z1327,Z5399,Z1327,Z1327⟩,⟨Z2145,(R (R Z6450 u85 85) u89 89),Z2145,Z2145⟩,⟨(R Z2993 u114 114),Z7035,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4911,Z7611,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5661,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,Z6692,Z2311,Z2311⟩,⟨(R u118 Z3202 118),(R Z7119 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z724,Z5062,Z7752,Z724⟩,⟨(R (R Z1734 u2 2) u33 33),Z5956,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),(R Z6827 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R Z7264 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u116 Z1030 116),Z5196,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 Z1969 118),(R Z6224 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2719 113),Z6944,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,Z7401,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z262,Z4764,Z7532,Z262⟩,⟨Z1385,Z5524,Z1385,Z1385⟩,⟨(R Z2187 u74 74),(R Z6482 u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3032,Z7058,Z3032,Z3032⟩⟩,⟨⟨(R u67 Z547 67),Z4936,(R Z7651 u85 85),(R u67 Z547 67)⟩,⟨(R u96 Z1561 96),Z5702,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2336,Z6722,Z2336,Z2336⟩,⟨Z3262,Z7145,Z3262,Z3262⟩⟩,⟨⟨Z775,Z5082,Z7816,Z775⟩,⟨(R Z1812 u97 97),Z6028,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2475 112),(R Z6884 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3521,(R Z7308 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u118 Z1137 118),Z5248,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2014,Z6292,Z2014,Z2014⟩,⟨Z2787,Z6962,Z2787,Z2787⟩,⟨Z3820,(R Z7424 u85 85),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4793,Z7566,(R u5 Z315 5)⟩,⟨(R u32 Z1426 32),Z5558,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨(R u116 Z3092 116),Z7081,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z622,Z4973,(R Z7682 u85 85),Z622⟩,⟨(R u96 Z1605 96),Z5749,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R Z6761 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R Z7193 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5134,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u116 Z1860 116),Z6076,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6902 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3614,Z7329,Z3614,Z3614⟩⟩,⟨⟨(R Z1196 u85 85),Z5292,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6353 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2839,(R Z6982 u89 89),Z2839,Z2839⟩,⟨Z3858,Z7451,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3863,Z7461,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1209 32),Z5306,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6365,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2872 116),(R Z6990 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u67 Z332 67),Z4824,(R Z7571 u85 85),(R u67 Z332 67)⟩,⟨(R u96 Z1444 96),Z5565,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,Z6556,Z2238,Z2238⟩,⟨Z3115,Z7086,Z3115,Z3115⟩⟩,⟨⟨(R u5 Z638 5),Z4983,(R Z7690 u89 89),(R u5 Z638 5)⟩,⟨(R u32 Z1630 32),Z5785,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),Z6770,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R Z7203 u74 74) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨(R u5 Z1875 5),Z6094,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6907 u74 74),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3619,(R Z7335 u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3882,Z7498,(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z5368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z6414,Z2110,Z2110⟩,⟨(R u50 Z2963 50),Z7012,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z379,Z4887,Z7595,Z379⟩,⟨Z1486,Z5586,Z1486,Z1486⟩,⟨(R u112 Z2274 112),Z6616,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3156,Z7106,Z3156,Z3156⟩⟩,⟨⟨Z689,Z5034,(R Z7730 u89 89),Z689⟩,⟨(R u96 Z1652 96),Z5849,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6805,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,(R (R Z7234 u74 74) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z1010,Z5174,Z1010,Z1010⟩,⟨Z1954,Z6164,Z1954,Z1954⟩,⟨(R u116 Z2673 116),Z6931,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3672,Z7367,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4746,(R Z7518 u89 89),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5407,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2164,(R Z6457 u85 85),Z2164,Z2164⟩,⟨Z2999,(R Z7043 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z518,Z4920,(R (R Z7635 u85 85) u89 89),Z518⟩,⟨(R u32 Z1533 32),Z5679,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,Z6706,Z2319,Z2319⟩,⟨Z3234,Z7129,Z3234,Z3234⟩⟩,⟨⟨Z741,Z5067,Z7773,Z741⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5978,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z6841,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z7271 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u5 Z1045 5),Z5203,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1990,(R Z6245 u85 85),Z1990,Z1990⟩,⟨(R u118 Z2769 118),Z6949,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3735,Z7408,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z293,Z4771,Z7543,Z293⟩,⟨Z1406,Z5529,Z1406,Z1406⟩,⟨Z2205,(R Z6490 u85 85),Z2205,Z2205⟩,⟨Z3049,Z7068,Z3049,Z3049⟩⟩,⟨⟨Z568,Z4948,(R Z7658 u85 85),Z568⟩,⟨(R u32 Z1578 32),Z5707,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,Z6729,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7171,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5097,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u52 52),Z6038,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2480 112),(R Z6889 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3553,Z7313,Z3553,Z3553⟩⟩,⟨⟨(R Z1142 u85 85),Z5261,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2019,(R Z6304 u85 85),Z2019,Z2019⟩,⟨(R (R Z2810 u51 51) u53 53),Z6969,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3826,(R Z7431 u85 85),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3869,Z7467,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1218 32),Z5328,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6385,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),Z6994,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u67 Z344 67),Z4844,(R Z7577 u85 85),(R u67 Z344 67)⟩,⟨(R u96 Z1451 96),Z5573,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z6564,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7092,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4998,(R Z7696 u89 89),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1639 32),Z5813,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2378 112),(R Z6781 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,(R Z7214 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5147,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z6108,Z1899,Z1899⟩,⟨(R u113 Z2614 113),(R Z6915 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,(R Z7341 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3886,(R Z7502 u85 85),(R u67 Z172 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5380,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6436,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2976,Z7018,Z2976,Z2976⟩⟩,⟨⟨Z401,Z4900,Z7601,Z401⟩,⟨(R (R Z1513 u85 85) u89 89),Z5624,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6640,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3180 u54 54),(R Z7110 u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z705,Z5053,Z7738,Z705⟩,⟨(R u96 Z1656 96),Z5862,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R (R Z7240 u74 74) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z1017,Z5184,Z1017,Z1017⟩,⟨(R u118 Z1958 118),(R (R Z6185 u74 74) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6935 u89 89),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3699,Z7375,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4752,Z7522,(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5453,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2170,(R Z6462 u85 85),Z2170,Z2170⟩,⟨Z3018,(R Z7049 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4924,(R (R Z7641 u85 85) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5685,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,(R Z6714 u74 74),Z2328,Z2328⟩,⟨Z3250,Z7135,Z3250,Z3250⟩⟩,⟨⟨Z761,Z5071,Z7792,Z761⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5997,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2464 48),Z6856,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3503,Z7294,Z3503,Z3503⟩⟩,⟨⟨Z1095,Z5217,Z1095,Z1095⟩,⟨Z2001,Z6253,Z2001,Z2001⟩,⟨(R u118 Z2776 118),Z6955,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3759,(R Z7412 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4777,Z7549,(R Z297 u69 69)⟩,⟨(R Z1410 u89 89),Z5537,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2218,(R Z6508 u89 89),Z2218,Z2218⟩,⟨Z3075,Z7072,Z3075,Z3075⟩⟩,⟨⟨(R Z612 u74 74),Z4958,(R Z7664 u85 85),(R Z612 u74 74)⟩,⟨(R u32 Z1582 32),Z5724,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,(R Z6736 u85 85),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7180 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5111,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1850 116),(R Z6053 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2484 112),Z6893,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3560,(R Z7320 u85 85),Z3560,Z3560⟩⟩,⟨⟨Z1160,Z5266,Z1160,Z1160⟩,⟨Z2024,Z6320,Z2024,Z2024⟩,⟨Z2818,(R Z6973 u85 85),Z2818,Z2818⟩,⟨Z3830,(R Z7435 u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3874,Z7488,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1232 96),Z5339,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6398,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),Z7000,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4861,(R Z7581 u89 89),Z353⟩,⟨(R u96 Z1458 96),Z5577,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z6572,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3139,(R Z7096 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5004,(R Z7704 u89 89),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z5819,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6785,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R Z7219 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u67 Z979 67),Z5153,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6122 u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 Z2659 116),(R Z6920 u85 85),(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3647,(R Z7346 u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4737,(R Z7508 u85 85),(R u67 Z176 67)⟩,⟨Z1315,Z5395,Z1315,Z1315⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨Z2985,Z7031,Z2985,Z2985⟩⟩,⟨⟨Z471,Z4907,Z7605,Z471⟩,⟨(R (R Z1517 u85 85) u89 89),Z5657,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2295,Z6648,Z2295,Z2295⟩,⟨(R u118 Z3189 118),(R Z7116 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z720 u74 74),Z5059,Z7745,(R Z720 u74 74)⟩,⟨Z1723,Z5870,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R Z6822 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,(R Z7255 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1025 116),Z5189,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1963,(R Z6205 u74 74),Z1963,Z1963⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6939,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3706,Z7398,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z247,Z4760,Z7529,Z247⟩,⟨Z1375,Z5508,Z1375,Z1375⟩,⟨(R Z2184 u74 74),(R Z6468 u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7054,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u67 Z543 67),Z4932,(R Z7648 u85 85),(R u67 Z543 67)⟩,⟨(R u96 Z1558 96),Z5692,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z6719 u85 85),Z2333,Z2333⟩,⟨Z3256,Z7142,Z3256,Z3256⟩⟩,⟨⟨Z771,Z5078,Z7802,Z771⟩,⟨(R u67 Z1798 67),Z6020,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2472 112),Z6866,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3512,Z7299,Z3512,Z3512⟩⟩,⟨⟨(R Z1121 u54 54),Z5236,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2007,Z6284,Z2007,Z2007⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6959 u85 85),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3763,Z7420,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z309,Z4785,Z7562,Z309⟩,⟨(R u32 Z1419 32),Z5541,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z6528 u89 89),Z2228,Z2228⟩,⟨Z3081,Z7078,Z3081,Z3081⟩⟩,⟨⟨(R Z617 u74 74),Z4969,(R Z7670 u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1602 96),Z5744,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R Z6749 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R Z7187 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u50 Z901 50),Z5127,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1857,Z6070,Z1857,Z1857⟩,⟨(R u113 Z2515 113),Z6899,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7324,Z3589,Z3589⟩⟩,⟨⟨Z1167,Z5275,Z1167,Z1167⟩,⟨Z2030,Z6348,Z2030,Z2030⟩,⟨Z2836,(R Z6979 u85 85),Z2836,Z2836⟩,⟨Z3854,Z7444,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3878,Z7492,Z159⟩,⟨(R u96 Z1241 96),Z5357,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6404 u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2958,Z7006,Z2958,Z2958⟩⟩,⟨⟨Z366,Z4875,Z7589,Z366⟩,⟨Z1477,Z5581,Z1477,Z1477⟩,⟨(R u48 Z2260 48),Z6594,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3151,Z7100,Z3151,Z3151⟩⟩,⟨⟨Z678,Z5017,(R Z7710 u89 89),Z678⟩,⟨(R u96 Z1648 96),Z5834,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6793,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3417,(R (R Z7228 u74 74) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z991,Z5165,Z991,Z991⟩,⟨(R Z1948 u54 54),Z6136,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 Z2663 116),Z6924,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3658,Z7358,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z187,Z4742,(R Z7512 u89 89),Z187⟩,⟨Z1330,Z5401,Z1330,Z1330⟩,⟨Z2146,(R (R Z6452 u85 85) u89 89),Z2146,Z2146⟩,⟨(R Z2994 u114 114),Z7036,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4913,Z7615,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5662,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,Z6696,Z2312,Z2312⟩,⟨Z3207,(R Z7120 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z735,Z5063,Z7763,Z735⟩,⟨Z1749,Z5960,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z6829 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,(R Z7265 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1031 116),Z5198,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u118 Z1970 118),(R Z6230 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2724 113),Z6945,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3712,Z7402,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z263,Z4766,Z7535,Z263⟩,⟨Z1395,Z5525,Z1395,Z1395⟩,⟨(R Z2188 u74 74),(R Z6484 u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3041,Z7059,Z3041,Z3041⟩⟩,⟨⟨Z548,Z4938,(R Z7652 u85 85),Z548⟩,⟨Z1572,Z5703,Z1572,Z1572⟩,⟨Z2337,Z6723,Z2337,Z2337⟩,⟨Z3264,Z7148,Z3264,Z3264⟩⟩,⟨⟨Z777,Z5083,Z7817,Z777⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6885,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R Z7309 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1138,Z5251,Z1138,Z1138⟩,⟨Z2015,Z6293,Z2015,Z2015⟩,⟨Z2795,Z6963,Z2795,Z2795⟩,⟨Z3821,(R Z7425 u85 85),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4795,(R (R Z7567 u85 85) u89 89),(R u5 Z316 5)⟩,⟨(R u32 Z1430 32),Z5559,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2234,Z6538,Z2234,Z2234⟩,⟨Z3101,Z7082,Z3101,Z3101⟩⟩,⟨⟨Z628,Z4974,(R Z7685 u85 85),Z628⟩,⟨(R u96 Z1607 96),Z5766,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6763 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R Z7194 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5136,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1863 116),Z6085,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6903 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3615,Z7330,Z3615,Z3615⟩⟩,⟨⟨(R Z1198 u85 85),Z5294,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6354 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,(R Z6983 u89 89),Z2840,Z2840⟩,⟨Z3859,Z7452,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3864,Z7464,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1210 32),Z5308,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2058 112),Z6368,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6991 u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R u67 Z333 67),Z4839,(R Z7574 u85 85),(R u67 Z333 67)⟩,⟨(R u96 Z1445 96),Z5568,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,Z6557,Z2239,Z2239⟩,⟨Z3121,Z7087,Z3121,Z3121⟩⟩,⟨⟨Z647,Z4994,(R Z7693 u89 89),Z647⟩,⟨(R u32 Z1636 32),Z5788,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6771,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3355,(R Z7205 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z941,Z5144,Z941,Z941⟩,⟨(R u5 Z1880 5),Z6098,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6908 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3620,(R Z7336 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3883,Z7499,(R (R Z164 u2 2) u3 3)⟩,⟨Z1255,Z5374,Z1255,Z1255⟩,⟨Z2112,Z6416,Z2112,Z2112⟩,⟨(R u50 Z2964 50),Z7013,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z380,Z4888,Z7596,Z380⟩,⟨Z1490,Z5597,Z1490,Z1490⟩,⟨(R u112 Z2275 112),Z6618,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3157,(R (R Z7107 u85 85) u89 89),Z3157,Z3157⟩⟩,⟨⟨Z694,Z5035,(R Z7731 u89 89),Z694⟩,⟨(R u96 Z1653 96),Z5852,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R Z6806 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3428,(R (R Z7235 u74 74) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R Z1014 u52 52),Z5177,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1955,Z6168,Z1955,Z1955⟩,⟨(R u116 Z2674 116),Z6932,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3677,Z7370,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4749,(R Z7519 u89 89),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1355 u89 89),Z5413,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,(R Z6458 u85 85),Z2165,Z2165⟩,⟨Z3005,(R Z7044 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z519,Z4921,(R (R Z7636 u85 85) u89 89),Z519⟩,⟨(R u32 Z1534 32),Z5681,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2320,Z6708,Z2320,Z2320⟩,⟨Z3235,Z7130,Z3235,Z3235⟩⟩,⟨⟨Z742,Z5068,Z7774,Z742⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z5981 u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6845,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,(R Z7289 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u5 Z1050 5),Z5204,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1993,(R Z6246 u85 85),Z1993,Z1993⟩,⟨(R u118 Z2770 118),Z6950,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3739,Z7409,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4773,Z7544,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1407 u89 89),Z5530,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2208,(R Z6492 u85 85),Z2208,Z2208⟩,⟨Z3050,Z7069,Z3050,Z3050⟩⟩,⟨⟨Z588,Z4950,(R Z7659 u85 85),Z588⟩,⟨(R u32 Z1579 32),Z5712,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,Z6730,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7172,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5100,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,Z6040,Z1845,Z1845⟩,⟨(R u112 Z2481 112),(R Z6890 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3555,Z7316,Z3555,Z3555⟩⟩,⟨⟨Z1148,Z5263,Z1148,Z1148⟩,⟨Z2020,(R Z6308 u89 89),Z2020,Z2020⟩,⟨(R (R Z2813 u51 51) u53 53),Z6970,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3827,(R Z7432 u85 85),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3870,Z7471,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1219 32),Z5330,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z6388,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),Z6997,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u67 Z345 67),Z4847,(R Z7578 u89 89),(R u67 Z345 67)⟩,⟨(R u96 Z1452 96),Z5574,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z6566,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7093,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5000,(R Z7697 u89 89),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1640 32),Z5815,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),(R Z6782 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,(R (R Z7215 u74 74) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z967,Z5149,Z967,Z967⟩,⟨(R Z1918 u97 97),Z6113,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2615 113),(R Z6916 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,(R Z7342 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4733,(R Z7503 u85 85),(R u67 Z173 67)⟩,⟨Z1307,Z5390,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u97 97),Z6438,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2978,Z7019,Z2978,Z2978⟩⟩,⟨⟨Z403,Z4903,Z7602,Z403⟩,⟨(R (R Z1514 u85 85) u89 89),Z5649,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z6641,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R Z7111 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z706,Z5056,Z7739,Z706⟩,⟨(R u96 Z1657 96),Z5864,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R Z6819 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R Z7248 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1018,Z5185,Z1018,Z1018⟩,⟨Z1959,(R (R Z6192 u74 74) u89 89),Z1959,Z1959⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6936,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3701,Z7376,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4754,Z7523,(R u5 (R u1 Z211 1) 5)⟩,⟨(R Z1359 u74 74),Z5459,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,(R Z6464 u85 85),Z2176,Z2176⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7051 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4926,(R Z7643 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5687,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z6715,Z2329,Z2329⟩,⟨Z3252,Z7136,Z3252,Z3252⟩⟩,⟨⟨Z762,Z5072,Z7794,Z762⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6004,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6860,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3505,(R Z7295 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1101,Z5224,Z1101,Z1101⟩,⟨Z2002,Z6258,Z2002,Z2002⟩,⟨(R u118 Z2780 118),Z6956,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3760,Z7413,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4778,Z7550,(R (R Z298 u66 66) u69 69)⟩,⟨Z1411,Z5538,Z1411,Z1411⟩,⟨Z2219,(R Z6520 u89 89),Z2219,Z2219⟩,⟨(R Z3077 u52 52),Z7073,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z613 u74 74),Z4960,(R Z7665 u85 85),(R Z613 u74 74)⟩,⟨(R u96 Z1599 96),Z5731,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2346,Z6738,Z2346,Z2346⟩,⟨Z3320,(R Z7181 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z883,Z5113,Z883,Z883⟩,⟨(R u116 Z1852 116),(R Z6054 u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2487 112),Z6894,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3561,(R Z7321 u89 89),Z3561,Z3561⟩⟩,⟨⟨Z1161,Z5267,Z1161,Z1161⟩,⟨Z2025,Z6336,Z2025,Z2025⟩,⟨Z2822,(R Z6974 u85 85),Z2822,Z2822⟩,⟨Z3831,(R Z7436 u89 89),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3875,(R Z7489 u85 85),(R u67 Z139 67)⟩,⟨(R u96 Z1235 96),Z5341,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z6400,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2942 u89 89),Z7001,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z354,Z4863,(R Z7584 u89 89),Z354⟩,⟨Z1466,Z5578,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6576,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3143,Z7097,Z3143,Z3143⟩⟩,⟨⟨Z671,Z5006,(R Z7705 u89 89),Z671⟩,⟨(R u96 Z1645 96),Z5825,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6786,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7220 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R Z984 u81 81),Z5155,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6124 u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 Z2660 116),(R Z6921 u89 89),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3649,(R Z7350 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4739,(R Z7509 u85 85),(R u67 Z177 67)⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨Z2141,Z6448,Z2141,Z2141⟩,⟨Z2988,Z7032,Z2988,Z2988⟩⟩,⟨⟨Z472,Z4909,Z7609,Z472⟩,⟨(R (R Z1518 u85 85) u89 89),Z5658,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2301,Z6649,Z2301,Z2301⟩,⟨Z3191,(R Z7117 u85 85),Z3191,Z3191⟩⟩,⟨⟨Z721,Z5060,Z7747,Z721⟩,⟨(R u50 Z1726 50),Z5871,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2432 112),(R Z6825 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,(R Z7256 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u116 Z1028 116),Z5192,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u118 Z1966 118),(R Z6208 u74 74),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6942,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3707,(R Z7399 u85 85),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4761,Z7530,(R u5 Z249 5)⟩,⟨Z1376,Z5521,Z1376,Z1376⟩,⟨(R Z2185 u74 74),(R Z6480 u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3026,Z7055,Z3026,Z3026⟩⟩,⟨⟨Z544,Z4933,(R Z7649 u85 85),Z544⟩,⟨(R u96 Z1559 96),Z5694,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,(R Z6720 u89 89),Z2334,Z2334⟩,⟨Z3260,Z7143,Z3260,Z3260⟩⟩,⟨⟨Z773,Z5080,Z7814,Z773⟩,⟨(R u67 Z1800 67),Z6022,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2473 112),Z6878,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3515,Z7305,Z3515,Z3515⟩⟩,⟨⟨Z1133,Z5242,Z1133,Z1133⟩,⟨Z2009,Z6286,Z2009,Z2009⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6960 u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3764,Z7421,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z310,Z4789,Z7563,Z310⟩,⟨(R u32 Z1424 32),Z5547,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,(R Z6532 u89 89),Z2229,Z2229⟩,⟨(R u116 Z3086 116),Z7079,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z618,Z4970,(R Z7671 u85 85),Z618⟩,⟨(R u96 Z1603 96),Z5745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R (R Z6752 u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R Z7188 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5131,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u116 Z1858 116),Z6072,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6900,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3595,Z7325,Z3595,Z3595⟩⟩,⟨⟨Z1172,Z5280,Z1172,Z1172⟩,⟨(R u48 Z2035 48),Z6349,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2837,(R Z6980 u85 85),Z2837,Z2837⟩,⟨Z3855,Z7445,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3879,Z7493,Z160⟩,⟨(R u96 Z1242 96),Z5359,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6408 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z7007,Z2959,Z2959⟩⟩,⟨⟨Z374,Z4876,Z7590,Z374⟩,⟨Z1483,Z5582,Z1483,Z1483⟩,⟨(R u48 Z2261 48),Z6596,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,Z7103,Z3152,Z3152⟩⟩,⟨⟨Z679,Z5019,(R Z7711 u89 89),Z679⟩,⟨(R u96 Z1649 96),Z5836,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R Z6794 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R (R Z7229 u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z992,Z5168,Z992,Z992⟩,⟨(R Z1950 u54 54),Z6140,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u116 Z2664 116),Z6925,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3660,Z7359,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4743,(R Z7513 u89 89),(R Z193 u66 66)⟩,⟨Z1333,Z5402,Z1333,Z1333⟩,⟨Z2156,(R Z6453 u85 85),Z2156,Z2156⟩,⟨(R Z2996 u114 114),(R Z7039 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4915,Z7616,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5666,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,Z6700,Z2313,Z2313⟩,⟨Z3211,(R Z7124 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z737,Z5064,Z7768,Z737⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z5964 u74 74),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6831 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3465,(R Z7268 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u116 Z1035 116),Z5200,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1972,(R Z6232 u74 74),Z1972,Z1972⟩,⟨(R u118 Z2762 118),Z6946,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3713,Z7403,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z287,Z4768,Z7538,Z287⟩,⟨Z1396,Z5526,Z1396,Z1396⟩,⟨Z2189,(R Z6485 u85 85),Z2189,Z2189⟩,⟨Z3046,Z7060,Z3046,Z3046⟩⟩,⟨⟨Z557,Z4940,(R Z7653 u85 85),Z557⟩,⟨(R u32 Z1575 32),Z5704,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z6724,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7149,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5086,Z7831,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z6886,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,Z7310,Z3531,Z3531⟩⟩,⟨⟨(R u118 Z1139 118),Z5252,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2016,Z6300,Z2016,Z2016⟩,⟨Z2796,Z6964,Z2796,Z2796⟩,⟨Z3822,(R Z7426 u85 85),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z320,Z4797,(R Z7568 u85 85),Z320⟩,⟨(R u32 Z1431 32),Z5560,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,Z6540,Z2235,Z2235⟩,⟨Z3105,(R Z7083 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u5 Z632 5),Z4975,(R Z7686 u85 85),(R u5 Z632 5)⟩,⟨(R u96 Z1608 96),Z5770,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z6764,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R Z7199 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5137,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1866,Z6088,Z1866,Z1866⟩,⟨(R (R (R u50 Z2548 50) u52 52) u54 54),(R Z6904 u74 74),(R (R (R u50 Z2548 50) u52 52) u54 54),(R (R (R u50 Z2548 50) u52 52) u54 54)⟩,⟨Z3616,(R (R Z7332 u85 85) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z1199,Z5303,Z1199,Z1199⟩,⟨(R u48 Z2045 48),(R Z6355 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u52 52),(R Z6984 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3860,Z7453,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3866,Z7465,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1215 32),Z5309,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z6370,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6992,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z335,Z4842,(R Z7575 u85 85),Z335⟩,⟨(R u96 Z1446 96),Z5570,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z6558,Z2240,Z2240⟩,⟨(R (R Z3127 u53 53) u57 57),Z7088,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z654,Z4996,(R Z7694 u89 89),Z654⟩,⟨(R u32 Z1637 32),Z5795,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2376 112),Z6776,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,(R Z7207 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5145,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u5 Z1886 5),Z6100,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u113 Z2612 113),(R Z6909 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R Z7339 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3884,Z7500,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2115,Z6420,Z2115,Z2115⟩,⟨Z2965,Z7014,Z2965,Z2965⟩⟩,⟨⟨Z383,Z4892,Z7597,Z383⟩,⟨Z1502,Z5601,Z1502,Z1502⟩,⟨(R u112 Z2279 112),Z6624,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R Z7108 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z695,Z5043,Z7733,Z695⟩,⟨(R u96 Z1654 96),Z5858,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6810,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3430,(R (R Z7236 u74 74) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R Z1015 u52 52),Z5179,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u118 Z1956 118),(R Z6172 u74 74),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6933,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3680,Z7373,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4750,(R Z7520 u89 89),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5414,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2167,(R Z6460 u85 85),Z2167,Z2167⟩,⟨Z3006,(R Z7045 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z522,Z4922,(R (R Z7639 u85 85) u89 89),Z522⟩,⟨(R u32 Z1535 32),Z5683,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z6712,Z2326,Z2326⟩,⟨Z3236,Z7133,Z3236,Z3236⟩⟩,⟨⟨Z748,Z5069,Z7775,Z748⟩,⟨Z1765,(R Z5988 u89 89),Z1765,Z1765⟩,⟨(R u48 Z2460 48),Z6847,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3500,(R Z7291 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u5 Z1056 5),Z5206,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z1994,(R Z6248 u85 85),Z1994,Z1994⟩,⟨(R u118 Z2774 118),Z6951,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3756,Z7410,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4774,Z7545,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1408 u89 89),Z5531,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2209,(R Z6496 u89 89),Z2209,Z2209⟩,⟨Z3051,(R Z7070 u85 85),Z3051,Z3051⟩⟩,⟨⟨Z590,Z4956,(R Z7660 u85 85),Z590⟩,⟨(R u32 Z1580 32),Z5720,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,Z6734,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7176 u74 74) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5107,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z6042,Z1846,Z1846⟩,⟨(R u112 Z2482 112),Z6891,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3557,Z7317,Z3557,Z3557⟩⟩,⟨⟨Z1149,Z5264,Z1149,Z1149⟩,⟨Z2021,Z6316,Z2021,Z2021⟩,⟨Z2815,(R (R Z6971 u85 85) u89 89),Z2815,Z2815⟩,⟨Z3828,(R Z7433 u85 85),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3872,Z7486,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1221 32),Z5333,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z6390,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z6998,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z4848,(R Z7579 u89 89),Z346⟩,⟨(R u96 Z1456 96),Z5575,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),Z6568,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3132,Z7094,Z3132,Z3132⟩⟩,⟨⟨(R Z668 u69 69),Z5001,(R Z7701 u89 89),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),Z5816,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6783,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7217 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R u67 Z968 67),Z5150,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6120,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z6918,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,(R Z7343 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4734,(R Z7504 u85 85),(R u67 Z174 67)⟩,⟨Z1312,Z5391,Z1312,Z1312⟩,⟨(R (R Z2134 u73 73) u97 97),Z6440,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2979,Z7020,Z2979,Z2979⟩⟩,⟨⟨Z404,Z4904,Z7603,Z404⟩,⟨(R Z1515 u89 89),Z5652,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2286 112),Z6642,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3182 u54 54),(R Z7114 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z718 u74 74),Z5057,Z7740,(R Z718 u74 74)⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R Z6820 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R Z7249 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1019 116),Z5186,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u118 Z1960 118),(R Z6193 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6937,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3703,Z7381,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4757,Z7524,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨Z2179,(R Z6465 u85 85),Z2179,Z2179⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7052 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4927,(R Z7644 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5689,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,Z6716,Z2330,Z2330⟩,⟨Z3253,Z7137,Z3253,Z3253⟩⟩,⟨⟨Z763,Z5076,Z7795,Z763⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6014,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6861,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,(R Z7296 u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1116,Z5228,Z1116,Z1116⟩,⟨Z2004,Z6268,Z2004,Z2004⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6957,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3761,Z7414,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z300,Z4779,Z7551,Z300⟩,⟨(R Z1412 u89 89),Z5539,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2226,(R Z6522 u89 89),Z2226,Z2226⟩,⟨(R Z3078 u52 52),Z7074,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z614 u74 74),Z4961,(R Z7666 u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1600 96),Z5733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2347,Z6740,Z2347,Z2347⟩,⟨Z3324,(R Z7185 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z894,Z5116,Z894,Z894⟩,⟨(R u116 Z1854 116),(R Z6056 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2511 113),Z6897,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,Z7322,Z3564,Z3564⟩⟩,⟨⟨Z1164,Z5271,Z1164,Z1164⟩,⟨Z2027,Z6340,Z2027,Z2027⟩,⟨Z2834,(R Z6975 u85 85),Z2834,Z2834⟩,⟨Z3832,(R Z7441 u89 89),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,(R Z7490 u89 89),Z141⟩,⟨(R u96 Z1236 96),Z5353,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z6401 u85 85),Z2083,Z2083⟩,⟨Z2946,Z7002,Z2946,Z2946⟩⟩,⟨⟨Z356,Z4864,(R Z7585 u89 89),Z356⟩,⟨Z1473,Z5579,Z1473,Z1473⟩,⟨(R u48 Z2255 48),Z6588,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3145,Z7098,Z3145,Z3145⟩⟩,⟨⟨Z676,Z5007,(R Z7708 u89 89),Z676⟩,⟨(R u96 Z1646 96),Z5827,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,⟨Z3412,(R Z7224 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z989,Z5160,Z989,Z989⟩,⟨Z1924,(R Z6128 u89 89),Z1924,Z1924⟩,⟨(R u116 Z2661 116),Z6922,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3651,Z7353,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z185,Z4740,(R Z7510 u85 85),Z185⟩,⟨Z1317,Z5397,Z1317,Z1317⟩,⟨Z2144,(R (R Z6449 u85 85) u89 89),Z2144,Z2144⟩,⟨Z2991,Z7034,Z2991,Z2991⟩⟩,⟨⟨Z475,Z4910,Z7610,Z475⟩,⟨(R u32 Z1520 32),Z5659,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z6690,Z2305,Z2305⟩,⟨(R u118 Z3192 118),(R Z7118 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z723 u74 74),Z5061,Z7751,(R Z723 u74 74)⟩,⟨(R u50 Z1729 50),Z5872,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2433 112),(R Z6826 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R Z7257 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1029,Z5194,Z1029,Z1029⟩,⟨Z1968,(R Z6221 u74 74),Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z6943,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,(R Z7400 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z261,Z4763,Z7531,Z261⟩,⟨Z1380,Z5522,Z1380,Z1380⟩,⟨(R Z2186 u74 74),(R Z6481 u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3030,(R Z7056 u85 85),Z3030,Z3030⟩⟩,⟨⟨Z545,Z4935,(R Z7650 u85 85),Z545⟩,⟨(R u96 Z1560 96),Z5697,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2335,Z6721,Z2335,Z2335⟩,⟨Z3261,Z7144,Z3261,Z3261⟩⟩,⟨⟨Z774,Z5081,Z7815,Z774⟩,⟨(R u67 Z1809 67),Z6026,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2474 112),Z6880,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3519,Z7307,Z3519,Z3519⟩⟩,⟨⟨(R u118 Z1134 118),Z5247,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2010,Z6288,Z2010,Z2010⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6961,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3778,(R (R Z7423 u85 85) u89 89),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4791,Z7565,(R u5 Z314 5)⟩,⟨(R u32 Z1425 32),Z5549,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6533,Z2230,Z2230⟩,⟨(R u116 Z3087 116),Z7080,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z621,Z4971,(R Z7672 u85 85),Z621⟩,⟨(R u96 Z1604 96),Z5746,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z6756 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R (R Z7190 u74 74) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5132,Z920,Z920⟩,⟨Z1859,Z6074,Z1859,Z1859⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6901 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3613,Z7328,Z3613,Z3613⟩⟩,⟨⟨(R Z1195 u85 85),Z5285,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z6352,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2838,(R Z6981 u85 85),Z2838,Z2838⟩,⟨Z3856,Z7446,Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3880,Z7494,Z161⟩,⟨(R u96 Z1244 96),Z5361,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6412,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2961 50),Z7008,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z377,Z4881,Z7593,Z377⟩,⟨Z1484,Z5583,Z1484,Z1484⟩,⟨(R u112 Z2269 112),Z6600,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,Z7104,Z3153,Z3153⟩⟩,⟨⟨Z680,Z5030,(R Z7715 u89 89),Z680⟩,⟨(R u96 Z1650 96),Z5837,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6798,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3422,(R (R Z7230 u74 74) u85 85),Z3422,Z3422⟩⟩,⟨⟨Z995,Z5172,Z995,Z995⟩,⟨Z1951,Z6144,Z1951,Z1951⟩,⟨(R u116 Z2671 116),Z6929,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3663,Z7360,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4744,(R Z7514 u89 89),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1348,Z5404,Z1348,Z1348⟩,⟨Z2159,(R Z6454 u85 85),Z2159,Z2159⟩,⟨(R Z2997 u114 114),(R Z7040 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4916,(R (R Z7633 u85 85) u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5667,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z6702,Z2314,Z2314⟩,⟨Z3222,(R Z7125 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z739,Z5065,Z7769,Z739⟩,⟨(R (R Z1760 u66 66) u97 97),Z5966,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2437 112),Z6839,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3467,(R Z7269 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1036,Z5201,Z1036,Z1036⟩,⟨Z1977,Z6242,Z1977,Z1977⟩,⟨(R u118 Z2763 118),(R Z6947 u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3715,Z7404,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z288,Z4769,Z7539,Z288⟩,⟨Z1404,Z5527,Z1404,Z1404⟩,⟨Z2203,(R Z6488 u85 85),Z2203,Z2203⟩,⟨Z3047,Z7064,Z3047,Z3047⟩⟩,⟨⟨(R Z561 u73 73),Z4941,(R Z7656 u85 85),(R Z561 u73 73)⟩,⟨(R u32 Z1576 32),Z5705,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,Z6727,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7150,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5087,Z7852,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1827,(R Z6034 u74 74),Z1827,Z1827⟩,⟨(R u112 Z2478 112),Z6887,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,Z7311,Z3533,Z3533⟩⟩,⟨⟨(R u118 Z1140 118),Z5254,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2017,(R Z6301 u85 85),Z2017,Z2017⟩,⟨Z2797,Z6967,Z2797,Z2797⟩,⟨Z3823,(R Z7427 u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z4819,(R Z7569 u85 85),(R Z325 u3 3)⟩,⟨(R u32 Z1432 32),Z5563,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z6541,Z2236,Z2236⟩,⟨Z3108,(R Z7084 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u5 Z633 5),Z4977,(R Z7688 u89 89),(R u5 Z633 5)⟩,⟨Z1624,Z5772,Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R Z6767 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R Z7201 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5139,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z6905 u74 74) u85 85),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3617,(R Z7333 u85 85),Z3617,Z3617⟩⟩,⟨⟨Z1201,Z5304,Z1201,Z1201⟩,⟨(R u48 Z2047 48),(R Z6356 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6985 u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z3861,Z7458,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29977 ok29977)
