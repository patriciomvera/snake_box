import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23297 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9298086838244058185752) (lf 1204363) (lf 1204363)) (node (lf 131404458745999) (lf 115457848393736) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 130857722298476) (lf 121510330785989) (lf 121510330785989)) (lf 140204578693311)) (node (node (lf 114908697059465) (lf 9298239962830412316700) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 97866064740366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832853197) (lf 3260715)) (node (node (lf 155037179789340) (lf 9371900844932887904296) (lf 155037179789340) (lf 155037179789340)) (node (lf 12685107373) (lf 7748515298953851863062) (lf 12685107373) (lf 12685107373)) (lf 7449976939) (lf 3375473)) (node (node (lf 128104984289417) (lf 7896161339924160348238) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724033677) (lf 97867943788586) (lf 114912724033677) (lf 114912724033677)) (lf 1684412239320891446) (lf 9297942718657935556624))) (node (node (node (lf 110512261177481) (lf 7895918118056491204636) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686383) (lf 82472767504396) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834291348) (lf 137454926381166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 1243039680132481045) (lf 9371729702649489375262) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135801968418983) (lf 134149948997646) (lf 135801968418983) (lf 135801968418983)) (lf 8523603999) (lf 3408193)) (node (node (lf 105014031999119) (lf 7822239238048180518958) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 137449020801046) (lf 8523341855) (lf 8523341855)) (lf 132507057627309) (lf 3187075)) (node (node (lf 102816082649227) (lf 9372081028500401651824) (lf 102816082649227) (lf 102816082649227)) (node (lf 130856783569038) (lf 8781596028473365381162) (lf 130856783569038) (lf 130856783569038)) (lf 136905641238745) (lf 9371909838938003128336))) (node (node (node (lf 95118293049483) (lf 7895990175650529263644) (lf 95118293049483) (lf 95118293049483)) (node (lf 837769598330101906) (lf 130851279847436) (lf 837769598330101906) (lf 837769598330101906)) (lf 5973401625) (lf 3424537)) (node (node (lf 47830836387863) (lf 8855401012569777553438) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 91269397528596) (lf 12416639129) (lf 12416639129)) (lf 729169) (lf 3293523)) (node (node (lf 1368103) (lf 9371909855430677545006) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 8560172045895129923620) (lf 1564849) (lf 1564849)) (lf 16175194287) (lf 3539327)) (node (node (lf 130303739125925) (lf 6124985639985762959368) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948553) (lf 134152364916786) (lf 16174948553) (lf 16174948553)) (lf 139654890217658) (lf 7822131139562495524888))) (node (node (node (lf 87420906365067) (lf 9371846795140289593372) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996995733) (lf 9002677718788222386190) (lf 103915996995733) (lf 103915996995733)) (lf 6376087635) (lf 3522847)) (node (node (lf 10330573028832560988168) (lf 8855256902879259574312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001394393267) (lf 134150351650836) (lf 138001394393267) (lf 138001394393267)) (lf 135255904026790) (lf 3514795)) (node (node (lf 57727112241161) (lf 9150666024534118629430) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 107763280150566) (lf 57729796874309) (lf 57729796874309)) (lf 1085498367919390896) (lf 7895909104260166680592)) (node (node (lf 61026049810447) (lf 7231889363602151653384) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 1900648) (lf 1744981) (lf 1744981)) (lf 1139548161054703836) (lf 7895990173451506008088)))) (node (node (node (node (lf 319497) (lf 8855401009271242670104) (lf 319497) (lf 319497)) (node (lf 8781505959233624260750) (lf 134149546344456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 134156391448686) (lf 117112149942421) (lf 117112149942421)) (lf 1148555359906676926)) (node (node (lf 936845489248256140) (lf 6715371534432717832222) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 30239992635415) (lf 9002893891570336563214) (lf 30239992635415) (lf 30239992635415)) (lf 16980353237) (lf 3162419)) (node (node (lf 6241361941) (lf 9298239969427482083368) (lf 6241361941) (lf 6241361941)) (node (lf 12685058205) (lf 127553416003606) (lf 12685058205) (lf 12685058205)) (lf 7449960491) (lf 3506545)) (node (node (lf 8560118005452542083208) (lf 9298239990318203011150) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886822541) (lf 1392682) (lf 130305886822541) (lf 130305886822541)) (lf 16712130775) (lf 7600959357463881646096))) (node (node (node (lf 109962438246537) (lf 6420223628153316507676) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879653521) (lf 91268860657676) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748119) (lf 9224444009022999085138) (lf 119311441748119) (lf 119311441748119)) (lf 3457297)) (node (node (lf 99516339626131) (lf 8855256897381701435422) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 9002956941965119864846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967070879) (lf 3178821)) (node (node (lf 122058542669974) (lf 8855337970971087274030) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325179) (lf 9076743922658138800150) (lf 17114325179) (lf 17114325179)) (lf 131957301805228) (lf 3375485)) (node (node (lf 102266125508746) (lf 8559919828922833928200) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436465169) (lf 1458226) (lf 5436465169) (lf 5436465169)) (lf 1121531563521802424) (lf 6420169582758764707864))) (node (node (node (lf 112711552868493) (lf 9150395794262824747036) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266796662930) (lf 130851279847436) (lf 102266796662930) (lf 102266796662930)) (lf 14564384981) (lf 3162395)) (node (node (lf 5838921751) (lf 9372026940224896368670) (lf 5838921751) (lf 5838921751)) (node (lf 16711622837) (lf 97866467393556) (lf 16711622837) (lf 16711622837)) (lf 1827025) (lf 3424597)) (node (node (lf 3691372583) (lf 9372080992216517935150) (lf 3691372583) (lf 3691372583)) (node (lf 104466222612656) (lf 129753378816036) (lf 104466222612656) (lf 104466222612656)) (lf 1974385) (lf 6715299469142098378768)) (node (node (lf 97318390243469) (lf 6124994647185017716744) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 129755526299716) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 9371657641756916432920))) (node (node (node (lf 927828394321764490) (lf 7822347314543632957468) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702322573461) (lf 8781325797102559870990) (lf 134702322573461) (lf 134702322573461)) (lf 122060556427474) (lf 3260709)) (node (node (lf 101715094462601) (lf 7822320299542938452008) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001528610987) (lf 129752305074196) (lf 138001528610987) (lf 138001528610987)) (lf 1621361844068098088) (lf 3228003)) (node (node (lf 89464347826477860678565896) (lf 9371927876426256826426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 127554489745446) (lf 114912455598217) (lf 114912455598217)) (lf 1675405039931916340) (lf 7379409277394614468624)) (node (node (lf 97318524510351) (lf 107761266884616) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132995624981) (lf 2015350) (lf 51132995624981) (lf 51132995624981)) (lf 1139544861982818492) (lf 7600878297068635340824)))) (node (node (node (node (lf 1179963994568507400) (lf 9298239960631389061144) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 7583703087) (lf 9002956938666584981512) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771093) (lf 137455329034356) (lf 134704738771093) (lf 134704738771093)) (lf 3252619)) (node (node (lf 12013707411) (lf 7895963155152276619294) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 130851414065166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16980353181) (lf 3309875)) (node (node (lf 103364630315148) (lf 9297942734051098345516) (lf 103364630315148) (lf 103364630315148)) (node (lf 16980091037) (lf 135249997512726) (lf 16980091037) (lf 16980091037)) (lf 59930564993069) (lf 3309941)) (node (node (lf 32438747504683) (lf 9371909876321398472788) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027648652) (lf 130853293113386) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16577650871) (lf 9298059812248247402512))) (node (node (node (lf 11476770955) (lf 7822176177757792567324) (lf 11476770955) (lf 11476770955)) (node (lf 1378133375436881971) (lf 97865930522636) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1108007568621101266) (lf 3227925)) (node (node (lf 117110136348821) (lf 7896107270340352737310) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 82473304375316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587343) (lf 3539273)) (node (node (lf 160531650773029) (lf 9298086850338686091310) (lf 160531650773029) (lf 160531650773029)) (node (lf 12819226783) (lf 9224470997635414523926) (lf 12819226783) (lf 12819226783)) (lf 69826572574767) (lf 3473789)) (node (node (lf 59926403964965) (lf 7231763262812585050120) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 130853829984306) (lf 7583965201) (lf 7583965201)) (lf 69827243499579) (lf 7895909108658213191704))) (node (node (node (lf 918828891648401546) (lf 8855256896282189807644) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 6051198666989325418510) (lf 64324987412517) (lf 64324987412517)) (lf 14564368585) (lf 3326235)) (node (node (lf 819742003801809042) (lf 7527055300772736909352) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1531963) (lf 8560172037099036901396) (lf 1531963) (lf 1531963)) (lf 122060556402896) (lf 3359063)) (node (node (lf 12282306727) (lf 8855364996966898057270) (lf 12282306727) (lf 12282306727)) (node (lf 178126521434181) (lf 137449960325156) (lf 178126521434181) (lf 178126521434181)) (lf 13577312604388730732592) (lf 7895891089861657165840)) (node (node (lf 130304812884133) (lf 8559964864919107715080) (lf 130304812884133) (lf 130304812884133)) (node (lf 185823505596499) (lf 137452107808836) (lf 185823505596499) (lf 185823505596499)) (lf 14020088513050138345532) (lf 7895963151853741735960))) (node (node (node (lf 1187857) (lf 7896161312436369653788) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 8781388847497343172622) (lf 103915996881045) (lf 103915996881045)) (lf 8389369947) (lf 3211559)) (node (node (lf 828746454143238280) (lf 7822347321140702724136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004373065261226) (lf 90170020102166) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 16175145129) (lf 3178857)) (node (node (lf 128104447402149) (lf 7896161336625625464904) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249731208) (lf 135251071254566) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 138555110105300) (lf 7379454313390888255504)) (node (node (lf 105015105904807) (lf 1114120) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327135043605) (lf 134154512400466) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544902398014) (lf 9297978751853001097240)))) (node (node (node (node (lf 40133852274697) (lf 6641539521041959993372) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 7748272099076415275020) (lf 7583703057) (lf 7583703057)) (node (lf 8117540287063797563540) (lf 135255500439656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3514795)) (node (node (lf 14161436819) (lf 6715398556030482104350) (lf 14161436819) (lf 14161436819)) (node (lf 105015642841255) (lf 115458251046926) (lf 105015642841255) (lf 105015642841255)) (lf 8523604055) (lf 3424567)) (node (node (lf 990895282651824268) (lf 7896161321232462676012) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309023) (lf 129752439291926) (lf 4228309023) (lf 4228309023)) (lf 13429734148749316948012) (lf 3277175)) (node (node (lf 1342130966965370923) (lf 9372081013107238862932) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 131405666967695) (lf 115460130095146) (lf 131405666967695) (lf 131405666967695)) (lf 66528440295481) (lf 8855391997673941401616))) (node (node (node (lf 24740957921293) (lf 7895981168451274506268) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 1146892) (lf 102816619602099) (lf 102816619602099)) (lf 1777753) (lf 3277079)) (node (node (lf 954862087519248530) (lf 9371873817837565493278) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825541145) (lf 9224047658170929299476) (lf 3825541145) (lf 3825541145)) (lf 778333) (lf 3162451)) (node (node (lf 98967590600869) (lf 9298113871936450363438) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 93469494558756) (lf 466993) (lf 466993)) (lf 13503584177088541573166) (lf 3383707)) (node (node (lf 97318390292621) (lf 8781289765007005958152) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448465) (lf 115460666966066) (lf 14027448465) (lf 14027448465)) (lf 140204713140411) (lf 6198817661073102192664))) (node (node (node (lf 25840603766799) (lf 7822320292945868685340) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 81373390077966) (lf 101716973740197) (lf 101716973740197)) (lf 14564270233) (lf 3522845)) (node (node (lf 963870386419851410) (lf 9371729708147047514152) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 67623924949035) (lf 115458653700116) (lf 67623924949035) (lf 67623924949035)) (lf 1908903) (lf 3408225)) (node (node (lf 22542605918217) (lf 8855392018564662329398) (lf 22542605918217) (lf 22542605918217)) (node (lf 13691846853) (lf 93469628776486) (lf 13691846853) (lf 13691846853)) (lf 132507057856689) (lf 6420169578360718196752)) (node (node (lf 8707709976289488486540) (lf 7231862342004387381256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119861130461395) (lf 137452107808836) (lf 119861130461395) (lf 119861130461395)) (lf 139105067245757) (lf 7895981166252251250712))) (node (node (node (lf 10035389090457605734408) (lf 9371900838335818137628) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 6936804533563976614036) (lf 8781397854696597929998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8389369933) (lf 3522857)) (node (node (lf 6107160605) (lf 9371873823335123632168) (lf 6107160605) (lf 6107160605)) (node (lf 4094009373) (lf 97866601611286) (lf 4094009373) (lf 4094009373)) (lf 136905372803241) (lf 3244397)) (node (node (lf 128104984289445) (lf 9298122893429356281928) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 134151559610406) (lf 59928820162629) (lf 59928820162629)) (lf 1135043461982617780) (lf 9297915697060171284496)) (node (node (lf 131404458746027) (lf 130851011411976) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400518164) (lf 130857453863016) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204578889951) (lf 8855337958876459368472))))) (node (node (node (node (node (lf 1196170) (lf 9371873814539030609944) (lf 1196170) (lf 1196170)) (node (lf 8781505959783715651750) (lf 127552476479496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206611) (lf 134156257230956) (lf 134705007206611) (lf 134705007206611)) (lf 140203773386943)) (node (node (lf 97316510998665) (lf 9372026939125384740892) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424645268) (lf 107761669537806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980353243) (lf 3309867)) (node (node (lf 155037179789342) (lf 8855401018067335692328) (lf 155037179789342) (lf 155037179789342)) (node (lf 12685107357) (lf 9002893895968383074326) (lf 12685107357) (lf 12685107357)) (lf 8255283307) (lf 3408241)) (node (node (lf 128105521160329) (lf 8855392031758801862734) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 97867943788586) (lf 130306155323533) (lf 130306155323533)) (lf 1684415537855774774) (lf 7379517363785671557136))) (node (node (node (lf 110512261243017) (lf 8855148809891132719132) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686313) (lf 82472767504396) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 137455329034356) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 1243039680132513813) (lf 7379517371482252951582) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 135801968418967) (lf 135249460641806) (lf 135801968418967) (lf 135801968418967)) (lf 14967070935) (lf 3440961)) (node (node (lf 122608365592727) (lf 8855256906177794457646) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819325111) (lf 8560235088593331830806) (lf 12819325111) (lf 12819325111)) (lf 139104127393965) (lf 3219847)) (node (node (lf 837765199746654346) (lf 5534653800828964536328) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712209) (lf 9224317886243199926314) (lf 1712209) (lf 1712209)) (lf 136905641238713) (lf 9298239956233342550032))) (node (node (node (lf 112710479093899) (lf 8855220867485170778140) (lf 112710479093899) (lf 112710479093899)) (node (lf 102266796671155) (lf 134149814779916) (lf 102266796671155) (lf 102266796671155)) (lf 5973385289) (lf 3473689)) (node (node (lf 47832447000599) (lf 9298122870339612098590) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 91269397528596) (lf 16711622839) (lf 16711622839)) (lf 1585318752055656528) (lf 3342675)) (node (node (lf 30239724216359) (lf 9298239972726016966702) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 1343524) (lf 1548473) (lf 1548473)) (lf 17114718415) (lf 5756068777307456864272)) (node (node (lf 103915460059277) (lf 81372987424776) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399313) (lf 137450899849266) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666) (lf 7895918115857467949080))) (node (node (node (lf 96216999387275) (lf 7822338307344378200092) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460787) (lf 7231799294908138962958) (lf 134702859460787) (lf 134702859460787)) (lf 8255135827) (lf 3178789)) (node (node (lf 10330573028832560971784) (lf 9297978760649094119464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001394393259) (lf 135249863294996) (lf 138001394393259) (lf 138001394393259)) (lf 1908841) (lf 3539297)) (node (node (lf 57727649128485) (lf 9298239977124063477814) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 107763280150566) (lf 57729259970569) (lf 57729259970569)) (lf 1085498367650955440) (lf 8855139796094808195088)) (node (node (lf 61026049777679) (lf 93467615510536) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 1933420) (lf 48933972369477) (lf 48933972369477)) (lf 1139548161054703804) (lf 8855220865286147522584)))) (node (node (node (node (lf 188431) (lf 9298122867041077215256) (lf 188431) (lf 188431)) (node (lf 1450033) (lf 135249057988616) (lf 1450033) (lf 1450033)) (node (lf 134704470319253) (lf 135255903092846) (lf 134704470319253) (lf 134704470319253)) (lf 1148553160883421374)) (node (node (lf 936845489248256136) (lf 7379454321087469649950) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424633258023) (lf 1163278) (lf 65424633258023) (lf 65424633258023)) (lf 14832803997) (lf 3195187)) (node (node (lf 33537050976269) (lf 9372026945722454507560) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 129752439291926) (lf 16980091061) (lf 16980091061)) (lf 8255266859) (lf 3539313)) (node (node (lf 8560118009301034123400) (lf 9372081009808703979598) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629901) (lf 115460130095146) (lf 130306960629901) (lf 130306960629901)) (lf 16712130743) (lf 7822320286348798918672))) (node (node (node (lf 109962438312073) (lf 6715371533333206204444) (lf 109962438312073) (lf 109962438312073)) (node (lf 16174686377) (lf 93467883945996) (lf 16174686377) (lf 16174686377)) (lf 135804653068499) (lf 3490065)) (node (node (lf 117108525670547) (lf 9297978755151535980574) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 9224317870850037137422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967038159) (lf 3293509)) (node (node (lf 122058542669966) (lf 9298059828740921819182) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292335) (lf 9224416954439885979670) (lf 12819292335) (lf 12819292335)) (lf 138554371571884) (lf 3391869)) (node (node (lf 102266259726474) (lf 6051171642093026263048) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436448841) (lf 115460666966066) (lf 5436448841) (lf 5436448841)) (lf 1121531562716496056) (lf 6715317487938654404632))) (node (node (node (lf 112711552966797) (lf 7379517370382741323804) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 134149814779916) (lf 1482805) (lf 1482805)) (lf 14564384969) (lf 3244315)) (node (node (lf 10256777044239291973655) (lf 9372080983420424912926) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12416524441) (lf 9224173758960495902740) (lf 12416524441) (lf 12416524441)) (lf 1810649) (lf 3473749)) (node (node (lf 1324087980348211239) (lf 7896107283534492270646) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1613893) (lf 130852890460196) (lf 1613893) (lf 1613893)) (lf 62129856946281) (lf 7379382255796850196496)) (node (node (lf 130304007577765) (lf 7231799291609604079624) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033618231379) (lf 130855037943876) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084845) (lf 6420223625954293252120))) (node (node (node (lf 927837190414786698) (lf 7896134290838605381660) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 101716973625493) (lf 9002686725987477143566) (lf 101716973625493) (lf 101716973625493)) (lf 137453853442267) (lf 3309861)) (node (node (lf 119307280507017) (lf 7896107275837910876200) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001260109995) (lf 130851816718356) (lf 138001260109995) (lf 138001260109995)) (lf 1621357445551554600) (lf 3260771)) (node (node (lf 97318121824421) (lf 8855365006862502707272) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 129753513033766) (lf 119310502109321) (lf 119310502109321)) (lf 1675407238955171892) (lf 7822131135164449013776)) (node (node (lf 131403519221931) (lf 7748515291257270468616) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135158341) (lf 2048122) (lf 64327135158341) (lf 64327135158341)) (lf 2089087) (lf 7822239225953552613400)))) (node (node (node (node (lf 1122313) (lf 9372026936926361485336) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 9076743914961557405704) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206597) (lf 137455463252086) (lf 134705007206597) (lf 134705007206597)) (lf 3318163)) (node (node (lf 14161191059) (lf 8855193846986918133790) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 134149948997646) (lf 101717107957927) (lf 101717107957927)) (lf 1826911) (lf 3326259)) (node (node (lf 120956816359564) (lf 9297978762848117375020) (lf 120956816359564) (lf 120956816359564)) (node (lf 9298010295745849426076) (lf 137449020801046) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68726792233005) (lf 3342709)) (node (node (lf 1342104577880981547) (lf 8855419056655101018196) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1062970472298815628) (lf 134151828045866) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1144050661371592886) (lf 7822347307946563190800))) (node (node (node (lf 11476787339) (lf 7895963154052764991516) (lf 11476787339) (lf 11476787339)) (node (lf 168228903354419) (lf 97865930522636) (lf 168228903354419) (lf 168228903354419)) (lf 1108004270019068054) (lf 3277077)) (node (node (lf 810733705035423890) (lf 8855337962174994251806) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655849) (lf 82473304375316) (lf 3825655849) (lf 3825655849)) (lf 14966972575) (lf 3391821)) (node (node (lf 160532187643941) (lf 9371873826633658515502) (lf 160532187643941) (lf 160532187643941)) (node (lf 17114325167) (lf 7231871364596804927524) (lf 17114325167) (lf 17114325167)) (lf 62129856700463) (lf 3506557)) (node (node (lf 59926403964941) (lf 78074452492296) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448525) (lf 134152364916786) (lf 14027448525) (lf 14027448525)) (lf 13946306041455445884986) (lf 8855139800492854706200))) (node (node (node (lf 918828892453707914) (lf 9297978754052024352796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987412501) (lf 6124985643284297842702) (lf 64324987412501) (lf 64324987412501)) (lf 16711885013) (lf 3391773)) (node (node (lf 963857191877664914) (lf 7822203205952626606120) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124083) (lf 9002893894868871446548) (lf 4094124083) (lf 4094124083)) (lf 2900074) (lf 3424599)) (node (node (lf 12282355879) (lf 9298086854736732602422) (lf 12282355879) (lf 12282355879)) (node (lf 178126521466949) (lf 115459727441956) (lf 178126521466949) (lf 178126521466949)) (lf 132507192107241) (lf 8855121781696298680336)) (node (node (lf 130303739076749) (lf 8707538817509052563464) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410953392339) (lf 115461874925636) (lf 120410953392339) (lf 120410953392339)) (lf 14020088509751603462204) (lf 8855193843688383250456))) (node (node (node (lf 44531361898505) (lf 8043735265026314502172) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 91268994875406) (lf 134702859460773) (lf 134702859460773)) (lf 6241820749) (lf 3227943)) (node (node (lf 972878684850667668) (lf 7896134297435675148328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126003273486450858) (lf 91269531746326) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16712016073) (lf 3211625)) (node (node (lf 97318121824393) (lf 8855392028460266979400) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044953874296242312) (lf 137450094542886) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 138555110105268) (lf 7600815242275805528080)) (node (node (lf 96218744414351) (lf 115457848393736) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 135254024044626) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544365527102) (lf 9371765728147973521432)))) (node (node (node (node (lf 40134926016521) (lf 6715326497336932417564) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 8559928838321111941132) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 137454523727976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 945853788350218387) (lf 7379481342685233922078) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642841239) (lf 127552879132686) (lf 105015642841239) (lf 105015642841239)) (lf 6376054815) (lf 3522871)) (node (node (lf 1302559) (lf 9298122878036193493036) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 130851950936086) (lf 8523341879) (lf 8523341879)) (lf 13429788191944845393964) (lf 3309943)) (node (node (lf 102816082665643) (lf 9298239994716249522262) (lf 102816082665643) (lf 102816082665643)) (node (lf 131406606491791) (lf 129753781469226) (lf 131406606491791) (lf 131406606491791)) (lf 13872496542763149099064) (lf 9298113855443775946768))) (node (node (node (lf 42333143965709) (lf 6715398554930970476572) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617462112403) (lf 115458116829196) (lf 100617462112403) (lf 100617462112403)) (lf 5973401685) (lf 3293463)) (node (node (lf 954862087519273109) (lf 7896161313535881281566) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639513) (lf 6125057704176870785044) (lf 8120639513) (lf 8120639513)) (lf 778329) (lf 3195219)) (node (node (lf 11544101029) (lf 9371900848231422787630) (lf 11544101029) (lf 11544101029)) (node (lf 1441185969646010416) (lf 7231925407792333471780) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 13503521126143666798638) (lf 3408255)) (node (node (lf 130304007577771) (lf 9076437670186895654920) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432137) (lf 127555295051826) (lf 14027432137) (lf 14027432137)) (lf 139105067032763) (lf 6420178589958019465240))) (node (node (node (lf 43432789811215) (lf 7896107269240841109532) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740181) (lf 7748299121773691174926) (lf 101716973740181) (lf 101716973740181)) (lf 16711884953) (lf 3359007)) (node (node (lf 1253401) (lf 7379517376979811090472) (lf 1253401) (lf 1253401)) (node (lf 8254873651) (lf 127553281785876) (lf 8254873651) (lf 8254873651)) (lf 2023663) (lf 3440993)) (node (node (lf 57727112241189) (lf 9298113876334496874550) (lf 57727112241189) (lf 57727112241189)) (node (lf 14228717765) (lf 7748398214159633039398) (lf 14228717765) (lf 14228717765)) (lf 132507057660081) (lf 7379400270195359711248)) (node (node (lf 1433647) (lf 90169080578056) (lf 1433647) (lf 1433647)) (node (lf 117661972979858) (lf 9224416979728653418564) (lf 117661972979858) (lf 117661972979858)) (lf 139105067180253) (lf 6715398552731947221016))) (node (node (node (lf 79724190736521) (lf 8855401011470265925660) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 93468018163726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241755165) (lf 3162411)) (node (node (lf 6107389981) (lf 7896161319033439420456) (lf 6107389981) (lf 6107389981)) (node (lf 8389107757) (lf 97866601611286) (lf 8389107757) (lf 8389107757)) (lf 132506789159081) (lf 3309933)) (node (node (lf 101716168319113) (lf 9298239987019668127816) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 137450094542886) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 7379481334988652527632)) (node (node (lf 131403384971407) (lf 134149546344456) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 134155988795496) (lf 119311307530437) (lf 119311307530437)) (lf 140204578889919) (lf 9298059816646293913624))))) (node (node (node (node (node (lf 122889) (lf 7896161310237346398232) (lf 122889) (lf 122889)) (node (lf 8781442908838841073806) (lf 129751499767816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330785941) (lf 135255768875116) (lf 121510330785941) (lf 121510330785941)) (lf 1148555360443678910)) (node (node (lf 792713258540826760) (lf 9372080982320913285148) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1499191) (lf 107761669537806) (lf 1499191) (lf 1499191)) (lf 14832853149) (lf 3326251)) (node (node (lf 1286173) (lf 9298122875837170237480) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 1228822) (lf 16980091067) (lf 16980091067)) (lf 7315742763) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 9298122896727891165262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629957) (lf 107763548586026) (lf 130306960629957) (lf 130306960629957)) (lf 17114800375) (lf 7822239221555506102288))) (node (node (node (lf 92369178460297) (lf 9297870667660967264284) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686289) (lf 90169349013516) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 8781713144053909782610) (lf 65426781003799) (lf 65426781003799)) (lf 3326221)) (node (node (lf 99516071190675) (lf 7600878300367170224158) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 137448483930126) (lf 105015642742935) (lf 105015642742935)) (lf 14967070927) (lf 3522881)) (node (node (lf 104464276177038) (lf 9150404811357684154414) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819325103) (lf 8781596017478249103382) (lf 12819325103) (lf 12819325103)) (lf 138554573168844) (lf 3244411)) (node (node (lf 102266259734699) (lf 76974940848136) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436465225) (lf 107764085456946) (lf 5436465225) (lf 5436465225)) (lf 1121531563521933528) (lf 9372080975723843518480))) (node (node (node (lf 112711552835723) (lf 9297942725255005323292) (lf 112711552835723) (lf 112711552835723)) (node (lf 100067639189650) (lf 135249326424076) (lf 100067639189650) (lf 100067639189650)) (lf 5973385241) (lf 3490073)) (node (node (lf 3691241495) (lf 9371909846634584522782) (lf 3691241495) (lf 3691241495)) (node (lf 12416622761) (lf 8560036929110215540756) (lf 12416622761) (lf 12416622761)) (lf 1827037) (lf 3375445)) (node (node (lf 3154452519) (lf 9372026949020989390894) (lf 3154452519) (lf 3154452519)) (node (lf 1548465) (lf 115459727441956) (lf 1548465) (lf 1548465)) (lf 17114718383) (lf 5829855753602429288464)) (node (node (lf 130304812884139) (lf 8559955857719852957704) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948497) (lf 9076743938051301589042) (lf 16174948497) (lf 16174948497)) (lf 138555311210682) (lf 8855148807692109463576))) (node (node (node (lf 96217938911371) (lf 8855355975473992138780) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 82472901722126) (lf 99517816152213) (lf 99517816152213)) (lf 138003542139091) (lf 3195173)) (node (node (lf 84122774184073) (lf 9371765736944066543656) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 137448886583316) (lf 105015911276715) (lf 105015911276715)) (lf 62129453998121) (lf 3162467)) (node (node (lf 57727112224777) (lf 9372026953419035902006) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098593320968) (lf 1359910) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1085497268139327664) (lf 9297861653864642740240)) (node (node (lf 91277957943850287122137102) (lf 97865662087176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972369429) (lf 1949806) (lf 48933972369429) (lf 48933972369429)) (lf 1139548161054572732) (lf 9297942723055982067736)))) (node (node (node (node (lf 319503) (lf 9371909843336049639448) (lf 319503) (lf 319503)) (node (lf 3288719405) (lf 137448081276936) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 137454926381166) (lf 134704738771141) (lf 134704738771141)) (lf 3187075)) (node (node (lf 936845489248239752) (lf 7600815249972386922526) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424633258007) (lf 115458251046926) (lf 65424633258007) (lf 65424633258007)) (lf 16980353229) (lf 3227955)) (node (node (lf 10478164998020038557708) (lf 9372080988917983051816) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12684992669) (lf 130851950936086) (lf 12684992669) (lf 12684992669)) (lf 1941613) (lf 3178869)) (node (node (lf 8560118009301034107016) (lf 8855401042256591503444) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1062970472298815684) (lf 127554758180906) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 17114783959) (lf 7896107262643771342864))) (node (node (node (lf 900812294652559497) (lf 7379454319987958022172) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686353) (lf 93467883945996) (lf 16174686353) (lf 16174686353)) (lf 122609976631447) (lf 3522833)) (node (node (lf 99516339658901) (lf 9371765731446508404766) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 8781695092272004923406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587351) (lf 3342661)) (node (node (lf 999903581552427150) (lf 9371846805035894243374) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 9224434968838395494422) (lf 12819292319) (lf 12819292319)) (lf 1957999) (lf 3416479)) (node (node (lf 1417261) (lf 6124958618387998687240) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 127555295051826) (lf 7583965257) (lf 7583965257)) (lf 1121530463204868280) (lf 7600761203478323494936))) (node (node (node (lf 774704907479523466) (lf 7822239228152575868956) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339638579237) (lf 135249326424076) (lf 31339638579237) (lf 31339638579237)) (lf 16711885015) (lf 3277083)) (node (node (lf 118208171548823) (lf 6715398561528040243240) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 107762072190996) (lf 16711622825) (lf 16711622825)) (lf 1810641) (lf 3490133)) (node (node (lf 100617059377319) (lf 9298059833138968330294) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 134151425392676) (lf 46734412161093) (lf 46734412161093)) (lf 13577312605488510795824) (lf 7600743184681767469072)) (node (node (lf 130304007577741) (lf 82472499068936) (lf 130304007577741) (lf 130304007577741)) (node (lf 185823237144659) (lf 134153572876356) (lf 185823237144659) (lf 185823237144659)) (lf 14020088513050675347548) (lf 6715371531134182948888))) (node (node (node (lf 927837191354318991) (lf 8855364982673246896156) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702591025317) (lf 6125057700878335901710) (lf 134702591025317) (lf 134702591025317)) (lf 137453719216338) (lf 3326245)) (node (node (lf 101715094446217) (lf 8855337967672552390696) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844221098) (lf 134150351650836) (lf 855787295844221098) (lf 855787295844221098)) (lf 1621361843598065704) (lf 3309923)) (node (node (lf 101716168335525) (lf 9298086864632337252424) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 130853024677926) (lf 128106595131529) (lf 128106595131529)) (lf 136905641074869) (lf 7895918111459421437968)) (node (node (lf 97318524477583) (lf 8560172030501967134728) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 127557442535506) (lf 46734814781461) (lf 46734814781461)) (lf 69827243729007) (lf 7896026202248525037592)))) (node (node (node (node (lf 4899151881) (lf 9372080980121890029592) (lf 4899151881) (lf 4899151881)) (node (lf 3288670225) (lf 5534662810227242549260) (lf 3288670225) (lf 3288670225)) (node (lf 121510330671253) (lf 129756465823826) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 12013723795) (lf 9297915704756752678942) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 135249460641806) (lf 101717107957911) (lf 101717107957911)) (lf 6376087639) (lf 3506485)) (node (node (lf 120958896808084) (lf 7896134299634698403884) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564735) (lf 115458787917846) (lf 1564735) (lf 1564735)) (lf 13429788193594314408012) (lf 3211639)) (node (node (lf 1342130966160048171) (lf 9298239993616737894484) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1062970472097415308) (lf 135251339690026) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2039929) (lf 9298086833846011674640))) (node (node (node (lf 93468018966667) (lf 9297915703657241051164) (lf 93468018966667) (lf 93468018966667)) (node (lf 168229171789875) (lf 107761535320076) (lf 168229171789875) (lf 168229171789875)) (lf 1108007568621101206) (lf 3293461)) (node (node (lf 954848893111279762) (lf 9298059819944828796958) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655833) (lf 7748308132271480815636) (lf 3825655833) (lf 3825655833)) (lf 17114587295) (lf 3457357)) (node (node (lf 160532187676709) (lf 7896161322331974303790) (lf 160532187676709) (lf 160532187676709)) (node (lf 17114325151) (lf 91270471270436) (lf 17114325151) (lf 17114325151)) (lf 69826438324271) (lf 3539325)) (node (node (lf 59926403915789) (lf 7748272096877392019464) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 135251876560946) (lf 14027448521) (lf 14027448521)) (lf 13946297033705294348346) (lf 9297861658262689251352))) (node (node (node (lf 918828892453732493) (lf 9371765730346996776988) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987297813) (lf 7231790287708884205582) (lf 64324987297813) (lf 64324987297813)) (lf 14564368537) (lf 3473693)) (node (node (lf 963870386017198226) (lf 7895990182247599030312) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341803) (lf 9224254823753788719124) (lf 4228341803) (lf 4228341803)) (lf 1958121) (lf 3318163)) (node (node (lf 100067236446375) (lf 9371873831031705026614) (lf 100067236446375) (lf 100067236446375)) (node (lf 117111747322053) (lf 137449960325156) (lf 117111747322053) (lf 117111747322053)) (lf 132507192107217) (lf 9297843639466133225488)) (node (node (lf 130304812884109) (lf 8781325793804024987656) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410819158163) (lf 129755526299716) (lf 120410819158163) (lf 120410819158163)) (lf 139105067245805) (lf 9297915701458217795608))) (node (node (node (lf 10035389090457605750796) (lf 8855392004271011168284) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702859460757) (lf 91268994875406) (lf 134702859460757) (lf 134702859460757)) (lf 8389369941) (lf 3260711)) (node (node (lf 972878684850667656) (lf 8855364989270316662824) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 93468555034646) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16712016041) (lf 3309929)) (node (node (lf 101716168335497) (lf 9298113886230101524552) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874766045320) (lf 115459861659686) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 136355885252788) (lf 7895963147455695224848)) (node (node (lf 131403384971431) (lf 127552476479496) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974708232082422267924) (lf 137453047332946) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 14093884494345342271550) (lf 7822320290746845429784)))) (node (node (node (node (lf 40134926082057) (lf 7600770212876601507868) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 81373255860236) (lf 11879702697) (lf 11879702697)) (node (lf 9002984002601856041108) (lf 137454792163436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3358983)) (node (node (lf 1220629) (lf 7822203200455068467230) (lf 1220629) (lf 1220629)) (node (lf 135802505322675) (lf 129751902421006) (lf 135802505322675) (lf 135802505322675)) (lf 8523604047) (lf 3350935)) (node (node (lf 2080563215) (lf 9372080991117006307372) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 134150485868566) (lf 4228243487) (lf 4228243487)) (lf 139104396091597) (lf 3449251)) (node (node (lf 96218878664843) (lf 9372081014206750490710) (lf 96218878664843) (lf 96218878664843)) (node (lf 130856783577295) (lf 134151828045866) (lf 130856783577295) (lf 130856783577295)) (lf 136905775554793) (lf 9371900831738748370960))) (node (node (node (lf 1206988891270283277) (lf 7600842270470639566876) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 102816485367955) (lf 127552744914956) (lf 102816485367955) (lf 102816485367955)) (lf 5973401673) (lf 3375385)) (node (node (lf 1237015) (lf 8855392005370522796062) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 90169885884436) (lf 12416639157) (lf 12416639157)) (lf 761945) (lf 3227987)) (node (node (lf 12080971941) (lf 9150548926545760272430) (lf 12080971941) (lf 12080971941)) (node (lf 1564861) (lf 97867541135396) (lf 1564861) (lf 1564861)) (lf 17114734831) (lf 3441023)) (node (node (lf 103915460059301) (lf 5534689829625983565832) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174948557) (lf 129754318340146) (lf 16174948557) (lf 16174948557)) (lf 140204578660539) (lf 7379409281792660979736))) (node (node (node (lf 43433863553039) (lf 8855337961075482624028) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025331) (lf 8559955861018387841038) (lf 134702591025331) (lf 134702591025331)) (lf 1794139) (lf 3440927)) (node (node (lf 13745439023113) (lf 7822239234749645635624) (lf 13745439023113) (lf 13745439023113)) (node (lf 8254873643) (lf 129752305074196) (lf 8254873643) (lf 8254873643)) (lf 1958055) (lf 3473761)) (node (node (lf 26940786663433) (lf 9371900852629469298742) (lf 26940786663433) (lf 26940786663433)) (node (lf 14228750533) (lf 97867675353126) (lf 14228750533) (lf 14228750533)) (lf 1085498367919587536) (lf 7600761199080276983824)) (node (node (lf 25841409253391) (lf 91268592222216) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860996235410) (lf 9224444001326417690692) (lf 119860996235410) (lf 119860996235410)) (lf 139105067180221) (lf 7600842268271616311320))) (node (node (node (lf 97316511015053) (lf 9298122869240100470812) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 93468018163726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8389369885) (lf 3195179)) (node (node (lf 6107389983) (lf 8855392010868080934952) (lf 6107389983) (lf 6107389983)) (node (lf 8389107741) (lf 9224173760060007530518) (lf 8389107741) (lf 8389107741)) (lf 136904835670185) (lf 3211631)) (node (node (lf 128105521160357) (lf 9372026963314640552008) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504204) (lf 8781596026274342125606) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 69826975031351) (lf 7822203192758487072784)) (node (node (lf 105015105872015) (lf 135249057988616) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771155) (lf 135255500439656) (lf 134704738771155) (lf 134704738771155)) (lf 140204578824415) (lf 7896134288639582126104))))) (node (node (node (node (node (lf 188425) (lf 9371900836136794882072) (lf 188425) (lf 188425)) (node (lf 8781505959783715618958) (lf 130851011411976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470319301) (lf 137454792163436) (lf 134704470319301) (lf 134704470319301)) (lf 1148555360443547838)) (node (node (lf 936828446616682632) (lf 6420223629252828135454) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 7748515294555805351950) (lf 31339772796967) (lf 31339772796967)) (lf 14832804045) (lf 3522863)) (node (node (lf 1946329101) (lf 9371909852132142661672) (lf 1946329101) (lf 1946329101)) (node (lf 12685058221) (lf 115458787917846) (lf 12685058221) (lf 12685058221)) (lf 8255299691) (lf 3482023)) (node (node (lf 8560081976655523119240) (lf 9371909873022863589454) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793800333) (lf 9224254835848416624682) (lf 121509793800333) (lf 121509793800333)) (lf 140204444672183) (lf 9297978747454954586128))) (node (node (node (lf 109961364504713) (lf 9371657643955939688476) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686381) (lf 91268860657676) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822102) (lf 9224435001823744327762) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3440913)) (node (node (lf 117108257235091) (lf 7822239229252087496734) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322647) (lf 8707809036785230168078) (lf 135802505322647) (lf 135802505322647)) (lf 17114587355) (lf 3547567)) (node (node (lf 122056462221454) (lf 7600959373956556062766) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819325087) (lf 9002956946363166375958) (lf 12819325087) (lf 12819325087)) (lf 138554573168812) (lf 3277179)) (node (node (lf 95669055742090) (lf 76974940848136) (lf 95669055742090) (lf 95669055742090)) (node (lf 7583965263) (lf 9224254840246463135794) (lf 7583965263) (lf 7583965263)) (lf 1121531563521933496) (lf 5829873772398985314328))) (node (node (node (lf 112710479126669) (lf 9371729701549977747484) (lf 112710479126669) (lf 112710479126669)) (node (lf 102266662445202) (lf 137448349712396) (lf 102266662445202) (lf 102266662445202)) (lf 5973286937) (lf 3522841)) (node (node (lf 47832447049751) (lf 9298239963929923944478) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 93468420816916) (lf 12416622745) (lf 12416622745)) (lf 1827033) (lf 3391829)) (node (node (lf 3691323431) (lf 9372062977818008420398) (lf 3691323431) (lf 3691323431)) (node (lf 1515697) (lf 127554355527716) (lf 1515697) (lf 1515697)) (lf 1144046262788145326) (lf 6420151563962208682000)) (node (node (lf 130303739125901) (lf 6051207670890045292552) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855378520966094717072) (lf 1605700) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139654822838458) (lf 9297870665461944008728))) (node (node (node (lf 783713206245908618) (lf 9298077833243826683932) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573477) (lf 7748308128972945932302) (lf 134702322573477) (lf 134702322573477)) (lf 138003676356819) (lf 3227941)) (node (node (lf 119307280507029) (lf 7600959370658021179432) (lf 119307280507029) (lf 119307280507029)) (node (lf 138001528610995) (lf 127553281785876) (lf 138001528610995) (lf 138001528610995)) (lf 1621361844068098120) (lf 3195235)) (node (node (lf 89464347826477860678582280) (lf 9372080996614564446262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 115459861659686) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 9371648630159615164432)) (node (node (lf 97318524510375) (lf 97865662087176) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132995625029) (lf 1998964) (lf 51132995625029) (lf 51132995625029)) (lf 1139548160517701820) (lf 7379517368183718068248)))) (node (node (node (node (lf 319511) (lf 9298140881439586730008) (lf 319511) (lf 319511)) (node (lf 3288719401) (lf 8560235080896750436360) (lf 3288719401) (lf 3288719401)) (node (lf 119311307415701) (lf 135256305746036) (lf 119311307415701) (lf 119311307415701)) (lf 3219847)) (node (node (lf 10134659219) (lf 7822176178857304195102) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 129751902421006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832738461) (lf 3277107)) (node (node (lf 103914386137229) (lf 7895990184446622285868) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 134150485868566) (lf 16980091053) (lf 16980091053)) (lf 68726792478797) (lf 3277173)) (node (node (lf 1400875) (lf 9298122900026426048596) (lf 1400875) (lf 1400875)) (node (lf 990906280989720716) (lf 129753781469226) (lf 990906280989720716) (lf 990906280989720716)) (lf 17114783927) (lf 8855337954478412857360))) (node (node (node (lf 9597722763) (lf 7600815248872875294748) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 7231925394598193938444) (lf 1466419) (lf 1466419)) (lf 135804116164759) (lf 3178773)) (node (node (lf 117110136316053) (lf 7600959365160463040542) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 7231799298206673846292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14967038111) (lf 3490121)) (node (node (lf 1351717) (lf 7822347324439237607470) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9224443976037650251798) (lf 17114325175) (lf 17114325175)) (lf 69826572574799) (lf 3441021)) (node (node (lf 24741897609229) (lf 6567680476157833232392) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 129754318340146) (lf 5436416017) (lf 5436416017)) (lf 2056315) (lf 7822122132363240767512))) (node (node (node (lf 918820095555379338) (lf 7896026204447548293148) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 29140480991253) (lf 137448349712396) (lf 29140480991253) (lf 29140480991253)) (lf 14564384921) (lf 3293467)) (node (node (lf 118209782210711) (lf 7379481348182792060968) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 107762072190996) (lf 16711622809) (lf 16711622809)) (lf 1777873) (lf 3539285)) (node (node (lf 11745435815) (lf 7822347328837284118582) (lf 11745435815) (lf 11745435815)) (node (lf 178125984563269) (lf 135250937036836) (lf 178125984563269) (lf 178125984563269)) (lf 13577312605488242360368) (lf 7822104113566684741648)) (node (node (lf 103915460010125) (lf 82472499068936) (lf 103915460010125) (lf 103915460010125)) (node (lf 185823505580115) (lf 135253084520516) (lf 185823505580115) (lf 185823505580115)) (lf 14020088513050675216444) (lf 7600815246673852039192))) (node (node (node (lf 927837191354310794) (lf 9298086840443081441308) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702591025301) (lf 90169483231246) (lf 134702591025301) (lf 134702591025301)) (lf 137453853434066) (lf 3162407)) (node (node (lf 119307280490633) (lf 9298059825442386935848) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004373065261234) (lf 137448886583316) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16712081641) (lf 3342691)) (node (node (lf 92919941079177) (lf 9371873840927309676616) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874766045380) (lf 134151559610406) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 139104664330421) (lf 6420223621556246741008)) (node (node (lf 131403519221903) (lf 8781532959386884407304) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158293) (lf 130855977467986) (lf 64327135158293) (lf 64327135158293)) (lf 14093884496544902529086) (lf 8855256894083166552088)))) (node (node (node (node (lf 22541666230281) (lf 6420178592157042720796) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 78074720927756) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 137453047332946) (lf 134704470204565) (lf 134704470204565)) (lf 3482023)) (node (node (lf 14161207443) (lf 9297933719155262193694) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 137448483930126) (lf 101717107859607) (lf 101717107859607)) (lf 6376054863) (lf 3359031)) (node (node (lf 120958896808076) (lf 9298086849239174463532) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228309039) (lf 127553416003606) (lf 4228309039) (lf 4228309039)) (lf 13429788193594314407980) (lf 3252619)) (node (node (lf 1342130966965354539) (lf 9372026969911710318676) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12322920488879407095822) (lf 137450362978346) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 66528440393833) (lf 7896161305839299887120))) (node (node (node (lf 1155085) (lf 9371702679952213475356) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 8781532961585907662860) (lf 168229171806259) (lf 168229171806259)) (lf 1108007568553951382) (lf 3326229)) (node (node (lf 954862087250813074) (lf 7822347315643144585246) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639465) (lf 9002686729286012026900) (lf 3825639465) (lf 3825639465)) (lf 9371950412022486253726) (lf 3359055)) (node (node (lf 99517413531813) (lf 8855392014166615818286) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371806279240076607646) (lf 91270471270436) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 69826438094895) (lf 3359103)) (node (node (lf 97318390292645) (lf 8559928836122088685576) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 137450899849266) (lf 16174948559) (lf 16174948559)) (lf 13946306040904549089338) (lf 9371648634557661675544))) (node (node (node (lf 1171471) (lf 7600959364060951412764) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 81373390077966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16711885001) (lf 3490077)) (node (node (lf 963870386419859607) (lf 9297942731852075089960) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3959840811) (lf 1212436) (lf 3959840811) (lf 3959840811)) (lf 2023657) (lf 3375457)) (node (node (lf 1384489) (lf 7896161326730020814902) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 93469628776486) (lf 116561924391109) (lf 116561924391109)) (lf 132507192107185) (lf 5829873768000938803216)) (node (node (lf 6936768500368374268044) (lf 9224047651573859532808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410953375891) (lf 134153572876356) (lf 120410953375891) (lf 120410953375891)) (lf 139105067245789) (lf 9371702677753190219800))) (node (node (node (lf 10035389090457605750792) (lf 9298113862040845713436) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 7748380186566983991310) (lf 134702322458773) (lf 134702322458773)) (lf 6241820701) (lf 3424553)) (node (node (lf 972878684850651272) (lf 9298086847040151207976) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094124085) (lf 7748398205363540017174) (lf 4094124085) (lf 4094124085)) (lf 136905372803273) (lf 3178861)) (node (node (lf 97318121808009) (lf 8855401035659521736776) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 130853024677926) (lf 1679437) (lf 1679437)) (lf 138554908508340) (lf 8855193839290336739344)) (node (node (lf 105015105904783) (lf 129751499767816) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762974726246480931749908) (lf 129757942218856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204578889967) (lf 7896107267041817853976)))) (node (node (node (node (lf 110511187435657) (lf 7822131141761518780444) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 6124994649384040972300) (lf 11879702673) (lf 11879702673)) (node (lf 9003002017000365523092) (lf 134156391448686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765)) (node (node (lf 46731190542357) (lf 9297942726354516951070) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 130851414065166) (lf 100617327796375) (lf 100617327796375)) (lf 6375989279) (lf 3375425)) (node (node (lf 10551960982613777367054) (lf 7379517380278345973806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341871) (lf 135249997512726) (lf 8523341871) (lf 8523341871)) (lf 139104396091565) (lf 3506553)) (node (node (lf 102815948431499) (lf 9298239996915272777818) (lf 102815948431499) (lf 102815948431499)) (node (lf 130855844044942) (lf 137450362978346) (lf 130855844044942) (lf 130855844044942)) (lf 136905775554777) (lf 9298122862643030704144))) (node (node (node (lf 1207006484530167821) (lf 7822203199355556839452) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 102816619585683) (lf 129751768203276) (lf 102816619585683) (lf 102816619585683)) (lf 8120901719) (lf 3408153)) (node (node (lf 30238650343447) (lf 9298113863140357341214) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 8560027921910960783380) (lf 12416639145) (lf 12416639145)) (lf 761937) (lf 3277139)) (node (node (lf 12081004709) (lf 9298122879135705120814) (lf 12081004709) (lf 12081004709)) (node (lf 1564857) (lf 107763145932836) (lf 1564857) (lf 1564857)) (lf 16175194319) (lf 3506559)) (node (node (lf 95119232770189) (lf 6051198663690790535176) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 130853829984306) (lf 14027432081) (lf 14027432081)) (lf 139654890217690) (lf 7600770210677578252312))) (node (node (node (lf 43433863667727) (lf 9298059818845317169180) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995749) (lf 8781316789903305113614) (lf 103915996995749) (lf 103915996995749)) (lf 6241869907) (lf 3490079)) (node (node (lf 10330573028832560988180) (lf 7896026211044618059816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399648939) (lf 130851816718356) (lf 103916399648939) (lf 103916399648939)) (lf 2023591) (lf 3490145)) (node (node (lf 31338833174537) (lf 9150548930943806783542) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 97867675353126) (lf 1646665) (lf 1646665)) (lf 1085498367919587504) (lf 7822122127965194256400)) (node (node (lf 61026049810471) (lf 91268592222216) (lf 61026049810471) (lf 61026049810471)) (node (lf 119861130453138) (lf 1720402) (lf 119861130453138) (lf 119861130453138)) (lf 139104664527037) (lf 7822203197156533583896))) (node (node (node (lf 97316511015049) (lf 9371909845535072895004) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002839869819446395028) (lf 97866064740366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832853205) (lf 3244331)) (node (node (lf 155037179559964) (lf 9298113868637915480104) (lf 155037179559964) (lf 155037179559964)) (node (lf 12685107381) (lf 107762206408726) (lf 12685107381) (lf 12685107381)) (lf 1117024664621220008) (lf 3285391)) (node (node (lf 128104447385737) (lf 9298113888429124780108) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 7231925411090868355114) (lf 130306155323589) (lf 130306155323589)) (lf 1684415537923154006) (lf 8855220860888101011472)) (node (node (lf 131404458746023) (lf 137448081276936) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311307530389) (lf 137454523727976) (lf 119311307530389) (lf 119311307530389)) (lf 140204578824383) (lf 8855364980474223640600))))))
set_option maxRecDepth 524288 in
private def p23297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a664c597197f1b9c38a858099570c040ec4c7f87d60f3239cc0e501691cb60ed82d103311c8e11a81970e43092c38ec1ad027d1c5e63b83cc8e1f0d7c1bb83588e1b31fc1e64707849604d237fc24b048d1be62a686e18e0a1b6a36accc9197d1abe2228d2a86e702541b946a7858a32aa343c6a70d0d196635386588d3b1b84357465f8dc2197a349c69d0d25194634e86508c6f1a7431b46258d3a1892327c6d50c9d18ee36a863a8c6b1b5431a46238daa188a35ac7070d691b4e38e86d28d931c7436446998e3a1a62359c72d0d65004639c80108de71bfc387464d8dfe1932319c6ff0c651bc638b86f88c431c5c31046ed8e461bca371c7210e191b7639086f089a71bb426944c38dc6130a36dc6dd09851b6636d84c28c3b1b6426140118c3a0042694c3ad1a51066e180819a9a8b00c46a24cbb890a02a2472c30d197519de38e86768d4b08dc347819686770cec26188e50d4934be20b835c8d3f1a7c19d4ca186761a9c3524725846e0664347cca10d1d1ba62f585c68dcb00bc03d80508cff01ec03446638362134c37486e50e2e1c8433f8663028b06540a281308d83134c62586ed0dd21b5438b86c10e4a34bc1e843a18a16140c5cd439f83c607845ab4209874213241cf4205840a0d041044d4799ae04c2672c03319c935160e381a89a87165c2c047198dfe1c62393c6ff0e4d350602e805f0ed934fe0d8819698af315c11a4cd789a6335c3314d3d8a02316a69dc5070bda34ea2dbc5ed0b6d34ee2db8c37986e1c9269cc1af032d34de14f80d8992716dc64983d09a6b1bac1e84d338a1630ea698c28918951bf639186fc8ddf1bbc2694d2f8afa16da696c505185525be0b7813a924f249c4b7853112d534ae04f82b901c534a610b84e50aa1349e1128088928f129c305493d895a10c2492c925128e24f2076c0ed016d0dce14d8249064e03421b8c371099e0dca692c3bb09021342691c3c3011134862b78cc7891217920cdc19b198d347e11281d89a3b02641ef45d185fa174268dc4b5066a135c3054d19898a13241c94d17889612ac1da84d08daf130c36b811e821b0be401c810c9a2b094412a8ac89a27024c20583dc8c53130c31480de99cb07cc0d546b199ca0d42316c62d0d4e1ac2688c7090c571b843154d0f849615ca686c41706b5198623e8d050ba61ccc32bc6e10cad186e30d86609a170b740cb4d0984720bba366c0330005190638e86408d471a8c19d46278c821c7431346198c321b3234dc61b0d351a5e39c86968c8b1b843224d0784221542682c2fd0219340e04983da9a03186432280e28daf196c36b46298c821c7436d46178c2e18a267fc7010cb71ce432d4cdb99b61b22329c0e30ca6043267ec58319f71a2c38ac7230e2933e616d8c4a99ef05bc09e4cf5879a31a41194cf381ca023c06a4cf186da0d62677c35319bb33740994ced8c3618b261ec4d305a21ba4308c611187933ae04c800299d31aa41a94ce78dca134a672ccdd0261194e329872d0c7d1c1630b870499c700c400146798c3619e2670c17f02750116022800299bf08641d885508e571cb4395460d89a618343724cdd8cd61aae36a86aa99b71c7439746478c36191a66cc13703091aa626986a919af1c843724cd598721af2669c255026912c625884d099a3121408b4ccf864e04aa666c4c30be21cdc36b40a9861202a408a4ccb87b611a2664c05d00b61eea663c21b03b13316228841a99870f042b24cc188fe12041ae4cbf8f7e01643ee46a18d420cea618c4d318620652457c0c70fd1226e457805d00b6226a457c8af00b2249a65cccb9067532f609b818c91cb186c37148cd91ca0c7c4664cbb891e012c08b46c78e5a1b1a36fc6190dbe130a65cc69f0e6f1ce439b4cb788ae16aa325c7170c952dfe16d8b7e996b0b9c659c299048532c61738299049132be1118307026e075a656c30704f532ae1838ca984460d22653c48d0bd132961358ca382da04f2650c6ff0d01327e22a80f4993b116407a4c9b864e049264ac2fd1929326624c85f4992f0bac0d54c9588fa0cec08686a10e5a194a649c6bd19231c5c39246d18e721b4235bc7010e721ada309c6c10ad6184c38846f78e421bda647c277027d1b9e37384d28c731bfc31c468598aa19ba30ac6150d09323633f81310c22199a645c3eb18e919b630a866c9913142461d4c8786ee0d4a306c60d0cc604d2642c1351907315433d4c8187d60f3c63fc353188e1ae2324c1070202028c324862f8e4218ba63ec107020131ee29b853112a131e611a8c69079d31de36a86c08dd71bac2694c7589a60f3c375c6eb0d7f1bfc35f4c7383be0652638c50918df0b5c6254c6d811e000a635c3d1046e31a636086d50d21319e1458c4b89a6312c11b4c65812e0f6a631c003033e04fa630c1070145317e049800298bb0a2c11b4c5b8dd6134a627c251189e316609a8c578d123156390866298a7313c628cc4b09a5313e12882348c3f1c8430f4c4d89a608d4625c6eb18931bfc3474c2b9866065a4a3c57d128d19c62848c2a8c1f183c338814a988f1c843544c45805e01ec0354c43812a000a620c107007d30fe0178002987b19fc0cb4c3b89a630c40cc4c398e2e19fa61bc611186b1ba42694c2b985630ce2698c318cfe1c5c3744c2f8e4619c2616c1df0a120662615c1df0331) (q (ReplayFast.packedGroup 6 0x6bc63081351dc318cc3344edf8baa17142e083330a8a251a76ecb6b0a022db276dc42519253b66133813c9daf0b4411a4ed58a02363a769c42518d5324e2838c9298b3316411a4ed1849e08d2767c6350d56028400a83508deb0d8c2cb83510dea13b2766c1d3027d0e560bd8349037a0e540d44e2f88fe128c7174ecb88c60f42764c02500560f0c6934ec7857a04f2313c2190762153a21bc62700ed10ce21b84c708653b1622584309d87016418e811e9d830afc10e814d031504b625a812c9b5f00346d74e73813239cc1248ebf99360c9c095842d1d7d39ce04c832d1ce604ac75fc4a907bd3af623183ce9d7707440e58348839307240e783489a430c2c69046f58d561bd275cc5d50b813ade31b86ac9d6b3ad4163813c9d6b00946918e0e9d67178c2f484c50906182c2e34eb1866a12d40954eaf8906179a756c1a9035606f40db8eab83e20d22721c1bf1c853aa60e085289c87069c0d48e431c253a9e25385bd0c0d3a9622b845306b53a8e25184d1089611241ad4d179a2e12ac1ad844909a134962518d249d3707042954e91895e379a709c1bf1c263a4474d813e9d43076c0d34e9f8352069c74ec13b027e3a6417f8e9c9d370bfc74d4e9d864a3a6e10e83488233123c08c4e99827e0b1409d4e979c7235c274ac17b02793a4e1b1834e9d2306fc70982c5027d3a3e1e085629d1b0c2c7324e8b82de3a2609d830702793a1e0de8345067a06940d48033027e04ec103830b02e239921cac2ff027d0e461ca84cd07213a16184813e9d0711342d64e8182ea055273fc3e10ae939f618783489cf706ac18081a69a4b112c69241c5838a39e617181a89cef0afc7384e75835639c40d34e73865a033c257812c9ce3088c18083489cdf0f3c31b86c29cdb055419181aa9cd706dc0d34e6986161474690835c9ccf149c294830b091a1792732c52b1cc7149c730c3bd0ac515761e0855c9cbf12bc0934e5d889212ac2684dfd8a1637f272dc327095204a272cc2670485395e017807b0dca013c1868114810f0234043821f1c3d395622685aa9ca7025c21783da9ca30c3c29185e69c9f116c16780f69c9b112c22c80d49c97098c1214e4988b603ca723c4af199d39161c483589c8700c40d3832503510bd6240848707b90bce2a9852885030bcc19e82f484ff0a041a1827e9c8303ac7164e3f8ac615741108e3d8376069a71dc1b50c1934ce16c8d329c7331dc3884e3785b2313266eccdd06a138d61f78c74999b12841908ccc9c670c842f9433b89420c8419d4e3184a63142275c6e70dda13aa40dc821017e1ec23d5c81b01821eaa717c3d308d138b603d80269c5710946b746558c2e1952714c2dd0331389e44888f300b61dd2712c2890465388e0d8813118aa14146734e2198aa04ca70fc033034d387662482329c3713940984d37812a34da649c5ed192534d62128d349c33078461d4e178dda1b9a70ac3e106a1384e0df813a997f0a3465f4e118c2a0662707c16f005538363718ce69c170954099457f8b2e15fa704c5090329381e0ab81ad02611a0639386809c0b108c63f4e03838e00c40d34e018e5618726ffc6a906a137ee6fd85829bfb0b646254dfb8e32316a628cc51046537e616c850b18cd37de37386ed09d937d60ef8c309a8f06bc6a34df3858616aa6f8c6db0db2185c32080770672038a6f7c089010e08a40154ded8226045c18480b69bd7122c18181169bd311fc2354de7866204aa6f2c023059603da6c7c54b1b1e14624e5c009001e272a6f1c59709d137862ca85809bbf002400789cc9bbb02541234ddb827604f40d6824b05611c9616b87249bb3113c07b46a18e561a826ebc4250799375602e80769ba713f42ba4dd188460f841ed471d8e3a065a6e7c22303b1373614682369b97025c61f4dc9858e0af409580d09b8f0c1c10d83489b8b171c2e084831b35370e2cb84ec9b8315bc2e24dbf801227926dec28b029536ee14582329b731c841194cc3998608ac1ac83bd0ac9183e307867c9b6f097c6b6468f827a04ec12581ad04661a3c0ca4db5801227ca65cccb90be536ce162818a9b63099c1224cc3998608ac113813a9b5f00144ee4dad82fa09ac09e4dab82fa09b409e4da9877e349a6d3c6830d2234aa6d2c4230799368e2ca85709b43026412447078e0e36626cfc6ab06a536762e285c1065e251a6cdc30b0bd1366604c82468c23184433342b1832e1a3c11a42ad85620cfc1564d9785ae31726cac28d189531be1468c6e880b024c20283dc9b270ddc1ae4d9188ca119c2684d8f8dee339a6c6c40706b9362e1af83569b1317ac2c14d878b92145a275c54b09d536161f783cc9aef0a346bb4d8386da0d6a312c6250d5936060f081948e4b0a2c39247178e2e1c6a6bfc00d14dd35f61f08d6e9af711342d44d7981ca00aa6bbc251046535d61af83e106b535ce03d8028994f0c2c6534d718b2e15a26b7c71709a535b617082469ad730d462d8c39189234aa651c26d194535a612982329acf09c409f4d658dc61a221c3c38706b9356e0d88d5a9ac7092c11a4d6187c2357e12585749abb10945784d5b82ca04c26acc1971aaf04d437fc2d10dfd1a8e10886a29aab0c3c2f44d53849e3532646cc8d032935462eb85c49a9f0fb43864d4d98b208ca6a5c2d11a93025414f82488d4b0b5c3524d2b85ae) (ReplayFast.packedGroup 6 0x9f2613cc25184d40362808c2886070c0c08849fb800e27ea7c8c3831f210de60d8819486c30fc4630434f86c20de41a74f5b86ee3d6a805c2d70a12312c0648d6ea013118c63a5007836a18961bd81070c4a0d4a802c37b03663b52801cabd01222cf2800cac701222e02027c07b009d3ffe5d9809115c13ff60488bac8e2f109414687171a851c6e63b871a9ff7003c5b24ff98b2e109465f4ff78016295a7fac36309d53fce1258c509fe3002c5454fef83c206627f5c3771da90d361f08ee70dee1b7462a854b09d613a4099834d0b2a092c7f585149fdb0b6c5cb4feb8b9215e27f4c50106f606d46c74fe783623ef27f2c00f15810e3626584cf071a395a2aec55f0aba08b411580289fc72bec04b8bb8896701ec0008c4500ce06ac259832702513f267e486ee993701ec7d4412d9ec6326c09685c69d6f0dec75b8c608c4b189401f4fe1896604a27efc621007d3f760ad8f109fb7318411a862f0d113f661bd8ce89faf0444181830d03513dfe23182db186f140c61b8f7e9fab0094691802a9fa7191c39a4fd182ce19e43854fcf87de31827e6c45108aa38b27e5c505032d3f263368fc7849e04ca67cc50319f113b62ca84ec9eb319b47ac4ba78a0a06c416b8c2a970f2e1c16b8ba69f8b093c6424fc3851208da7b4c5051ed13f0603d80249f7f01ec0264fbd85ae065a7ddc0db0141184e1f586129c37003c53946f189a630d467386ab0de2315470d834e9367001c4d94cfd851a33f27dccee101413ede12980a09f6b3e9c5834fb393e2001c5824fb18cda382a7d6c07b1f593ebe17581a89f5b38b479fcf3f00513eae26284cd07393ade75b83529f5303c40124fa7800e27ca4f5cb01000e27aa612c5030a0e30927d2c00713f93e8e56f8d3b15c53e862818f9f8a0e30027cec4630a0e31d27cdcf99180214245c74f998a0214145c84069800201a270dce1b0a313e5e1f583ed15c1367e1bb8d9e80d301ec6228069066204a27caceb31b3911661f78d6e81e303c4079845900513e4e0268051091e04527c8c38b09a13e3e2528de89f1b0ddc6744f8b84f60c2405a4f89859216b253ecaa50a1629f27c3c16519b93e162858ce69f07041408044218892108278fc5cb0a063c7a7c0c15702653dfe2e585b498d331a41e64f7d8656371a7bdc5090ddd3de616b8693019208da7bbccfb1a853dd64a385c09ee72a4c1f58a8c9ee3133c21a4a6186460d2252dca6114b53dbe18181149edb16ec18285e49ed70a346284f6985ae314a54fca9f0a1229f27b3c7131ae13d9616b82349ec712a40934f6187b60f7c23f8420838700c40e14f5f8266387670e86689ebb120c2f04f5b820a014a0eac1d5039a0d227abc0991ead35966b2856a8c2709441e686130d72315462381350a260d4a7acc6931ddd3d5e15082449eab0a7c7974a69801e29a27a9c09904893d4616e8c2c9e9f0b446cc4f4d85d635124dac00913693d2e00489b29e9310a41ed4ea185d63662712c1ad1d41107e1288e24883b107c265841c9a7f024c6714a9d954a140c54e4c8585b206c46428d3e9e8f0b440ed81aa95572aac2818aa69cf331546248eec8387070c73c4f3785b6118c6354f3184a22aa271cce390ad12aa616d846318f1296e52d83f11551327e0598c9f017129861f583ed14c13cb615f8f3088df11bc0d2463f888a18fa275c50109d53ad60b78eb49c270c94709466185fa1982795c3b31e6d3b1e10c8f2c8a9f08442a74e6d857e3b1a735c1f11cd9021e78480868a9b079c735418987621532053c455014d061e0c48347030d174623e85d09a0b11f46824f0b812a3caa304c3290c110466196811880970c340254f0788a63c2a25ac0331e0d0cd619a84b4825b0cd40964f4581320f6a724c2cf1c913a9e1948ea69ca312347284de588b2379238ec2671cb20b4438e4f43838204fa7a0c36306a13cfe16580f29e7b0c3c79dc4890bcd3ce613981389e6f0ed41ac4f35880e0d6a799c2df1de53cc6195821d0406081c15782a9069200cc04a82df048e1a9c0d44f2f812a0912796c3b100ea34442a6446f834e00cc723446d88de13142364e47800203946798e4701a13cae15182449e53120c2f24f27858e02bc13e4f2583a604ea2a7c5330a9d1b1e0a180e105221a5c31e46098b7a129c304463f813e038c1fc86c70c7d174e23e85d288e311c42e646e187621b8466f4f2389b6158a790c1c10349184e128861307993c7e6738f1d8dc615aa78dc1af0c1937d62848df48a9b08642a646f984320ec437c4f198bda160a32ac65500f13c5e12585768acb1bf429c45618ac213542b24e33894238ca053c0a701e51c960ef87249e2b0af41574d5189023542789c2df048e00040d44f11835e04c2787c45501ed14ee0f085090a753c3626a860a8233033c25781288097012c08c4f0b859215b42d64f09844a023269fc5051a7d3c1e0fd81aa9e0b0c1c13c4f038baa1712780c48107253bfe29f83b70ac53bf60e98ecd07123bee2948e690a5503ee07d82348d1b1a3435e8235079e092c1f080b8896b12d43034ef987d635c277bc50909a53bd613385769de707dc0f483489de3091c15e82489ddf093c776c135046a06b416881a89cef0c8c09f8e77027939761d982f507be39741ee4eeb87f60d6a774c3ed079d3b9e2808ce69dcb0b9c14e8da09dc7))) (q (ReplayFast.packedGroup 6 0x319c26d8ae28e4f136c16d846315be3b4c5858af30a06319a360c6850d7a118c5598fa10d821c9c5648b3d175e2ec45548bad1dce152c37b8c8b18ea2ecc1f08c8f04ee06b46c34aa9811e2be469a8bb5191631d473f8bb28e4f1b043428fa10d7a118c55982db15521c9c0478c8b18ea316c57083e10b691c9e16d8fa108c60f2404d8eb71d3e363c69845b598921c9c2da82349b1f000426f8b4f207a302c6478e43035a363c5224d31a0120fac6984e9f88c60b6c7d08c8b18ea316c1f08c490e4e08d42da8fc295bf2c440078b7095531af45598aa9011e415c56d46c18d0a3e8435e846315662b7c5648baf1762023c57c8d35176a3a7c5d68c8b18ea2ecc81986c09d3f118c564808f15f234d426b8bb495bf1a147d086bd08c62acc74f8f17011e2b745708adf1e322b8c82b8adb18ea40cc26f8ac0a0133e84804502982ae055278bce9f05b61a147d0846318ea316c37783e11a621c9c30985b59e2e16d2554c46305b63adc3428aa909be2ff626c8bfc9d6f34ec7698b0c9553415426b8bf7161240a45b446858d7a2acc2868e1d01921a1459e9053011e2bc482e84db20791a165598ba901922aa435e846305b63adc04784db15c61a1426e8ac09d6f136c26e8eb7001e3b4c5b84eb796222bcc342c15b0d09032635e8463156603245648bb1011e141c57c8d35176a003c360c4df16b9032635e905f05b6118c75b84df2086316c62586c10d7e03245884eb7960a0b6c0078eb716d934c616d8c09161e141c78c8d31181e137c5b7505f811e2b5a554caa90d7a118c559905f175a2b6c16d808f09b62c247698bfca0bf1354554cab30d7a2aa482b808f09ae136482a8ba8a0bb357479bc28d1e6d3b4e1468ed2a0b7002c54a505795922b7c26b8f1915c5415623182db20aa2c4469d8b0ca0ab0b6c231800f16e234ec5b64fc39ffe2dbc7e18b0e9553118c5d68adb17f20b6c0478d3b16122ff426f800f16d11af635e84631dd21afc82d46bd9566417455484631dd21af432580011c86415c5d79055147d41765598e1d15532ea45548b42a0b7412462d505985b60b745c0505787da118c77486b9188e0d4c000837b175228e45548e431685415616d8c7ca0a72af470e8adca0a32dac70e8b34a09f2fdc70e8b46a07b40f4602504d89ae302a825c50b201141265f5850b17113f967f28c0d0a122e5a7f2c50b0a0e2e427cecaf50a162c4a559cf9d1566137c7f24f9d9566136c1f68be51f3a2faa7f2c091012a3f94558504581222b8a559cab317d140f670e8b4e95df1c845224ab3a07a13748228ab3084a02441178aef1d961bac2838bbea08b40f404a83ed208a2c12823c46317d541162128d6f17d6410e283904189ba2f9281fc00f156140f65b2903b812a40e60078b04a06f17542925035884a2262813c2671db204fc0bd81c905ce3ee614e8e58811708a40454f9f8baa3c0c2e08e650682251a776c2671d9930a62b98e9518513b7e1f08c6094270fc46b846d9800e284a342c0010db2317416881a9035606b40ed81310d0a36f236cc68b0d1230bc62a86d91b793626643852a98d310941f58c691aed31ae212828d0baa34041688dcd18d61a2c22e87151b1216fa75bc5071dd934060008edf035516de28385b699eb0a342128cf49133141c75b47259c560a3421290348d2b17548138f028c770f842ccc5d50aed0f8e2848d6a85a7142439242579ace32941a440fd823a078c44c40cb884a0a347158ff91b2a134c65f8c5107c60b4c31d8c770b320f4412b80fd0d2a001c68080ca9853114c2d54ba382e204ea5d0cc291746141c5d04c298a1614246144c1d9f3e3072798c50b18393bb662d8c4b0c9a031408140518002074c792802100a113b612584ed0ae93a7e1f58f309c4b0b6411a4aa9849e0fb45544e1d8002368e0e08e9e98432c842838b1a978b399c09f49d7800a275a594cbc5012a2ca238fcfb9026514566d185148db33894098437983be0de2322c00f15ed18e62808c208c27000433686931dd9166e70e8fc687cf2d7c0488ac2869f1404715424d884a184c14685011c5634f465f84d318a2312c1f383e30c721afc355824d07a2118407e80070196038c32286410e3e1b641a7859a8d4b14140d886a4a06b314465f8d5f87c2357a064c0c91d9532161288c84a067056c1a64d879b0e15da5dfcaeb01222efa5acca291c862d626c7c37b1b1d357e2ca8d5ea03f0a3467c4f1988c6407a75bcc5b0e323c6238bc3eb0e2d359e0de8d669ac7358c2bb4afd8a0a35aa565c42518d2373230dc5f5023e186c3a04ab9957202540478aca95732bf40488ab88e433adc3908624956702540488ab29cff09dc2ce8e7ea06306fc09f502f801a2a62816c13f1e7b15d479e8572a05715d42b985d7083140a61448cf8a04f16fc812c3290c15368e2e48da2a0470b2472a4b15801e2c52810c00f16353c5e2e48f169bc337842ba501f85b634ea80ec5950ae5406e80d808f012e2b6280dcb0701262ac280ccaf3202f00345325015801a29fa809c2531699404634486e31ae13b3e0068a8a991b077c64649cf800a273a35acafb01322c52321c15b1f8d0aee1f88253046a1a4434486350d563b3c3718c610142028c1a883530ad2042422383ab057603841be86b50c85384616b8c4b0dde052470846f186f606d4378500f85fe) (q (ReplayFast.packedGroup 6 0x545d44353838e14aa15dcee118c103265c080c5812a2bd200ac41d07da0054062872115fa00045c48e4314710316062801508be0f8c82040c5802a10741f68001018a1c8451c8e4315fa2e22062c45f05ae005420e83ed018a03242888be91ad614245b28be305762f946cb8be70d2217543558c7706a63ba41bb845d0a4a14f42df451189b6130e6b584618a122f9222fcb89002a38745f143cd8baa39921d5c1c106fb1754293435184da3a5200ac01516860d4420e824f17120b5c11a86931ef641021a8c41d049e0eac7e38b6506fa056c1a843ab87da19ac334863518ee312405180fb1dd10df620e824f07da00041458dbb1aa61a440d686350d56318405183531eb628e21a8cbe10143135c5f44015968610741f680c50002093c30986c30d5a3ba41e6835306a2118422f83ab087a130c30e86470d661bbc2b78c6101420df400a851101c20ad46a9456f8c6618d4334854d8d223bba28ac57717fa1a9c28a413199ce312c62a8285205204c229ac2971d01145614281548967417c582441da0be0d3e0628b04869b3a2c0b7896f036e361a126c24b1f0104962a5851509cd032e2ea8bfc818b032c06283ed1752024456b40c59ff613747fd84df17d22f9421283cd0d7e316c062850917110316065800f017a410c126834d024a13740624125819200041e483ed07d6400c7ff8ca3024a0bac7564125800215346f0809a818b032c821824d069e1094007834d079202f421980c900020d2c38684b301220bac64b8ce503e2054c0928243018a10742b78f751b81031645d80c512ad12ce0008af9167a0dec70e8bae869f00047ce903d169e0fb47218aee869b063c0008b5d16e20d3c74f8091084a0dec6a78ac0849b032c007824d09ba03245ae82eb096a002c539424d879202f48218433019603240008ffb049a109429a83ed07d62efc7ff84d91ffa0d3404882eb192e339468081e703e2295c0928add0abe04742a588c0869b0f8405e809b20a62ebc28086f1069a28c40b2800b13ca29fc0f984b28a6b09342128ffb079202f482184330196032400083cd0d761ae435f871518aa311c00584d91ade14d42f58bb10b062a422f5cd3d17520bac6728d01151d14d6000863b0bd614d45d845eb800202447d782eb035a33946698a568a6b29fc5d681f31a863d042bf8597050a27942f58535124a3a042d3463b97662a4c2c1c1f3192d09367fd9043019603245da82eb19ca416a065c00f16ca137435283eb07c20934065863b0192160c212828d14de2ff42ea8c6b05ae312c2828c6898d72e3c7cc87248d4b003c5b284dd049a032c31d858315961a2e16b8b888b07302c5a783e3172909360078b6509ba18ec06580c90b060f841f5868b084a0a345378bfd0baa093416b86a5189631a62848c00849b02f41e4822f013602745c8824d171d2ff62bb857104961654119858199f61602537cb9318e23022345cc0b172a303c28482d7174e316c6028c490baa358a2c1c0cb017a0f24117809b013a0324345842518d20a3456583cd05a20b5c35d8b9117261c541268583171e17ac75c468b819618ec605900b172918ee06580bd079208bc04d809d001e032426d84df16ae2db416b850907c6316c3778b35189218547f38c531f8608d47bc8b6b049618ec6b7434f966a390c51340cb801e2fdc00780bd079208bc04d868b206a063c04e80c900020d3c1f59055208a002c5fe84d918d629bc0659033194a09dc647813d029e06ac1748e7094df413c5378bf897fb2d347b9854d17fa339282ace9f16da2dc45b78a6f8a021c921a7c18f017a0f24117809b00020d3c8228acb00160b440d58ce503ce07c412b8a6ea08b2d3c652854d1bc33ab45fec2e904ad0d3e74f8b6d069e2dc2345c00f0d162fde26e8b648d1700045fb84e320862ff4270904507c237846058425051a002c3458a909bc341141f0904317ee138c0648bfd09c202f41e4822f013602740008be9084a0a34635824d00162a3c345c1f319ca069c16881ad1b9a3534345824b0e2a3782829c0011a0207142ea82e90aee09bc1a4905183ce38f2822d04317ee138c270904518162b2c00582d119ca2a42822d04317ee138c0648bfd09c202f41e4822f013602748228acb18d6093400582d119ca2a3a822d04317d12ff68218bfd07d62f9a821c00f206b137c5b24bf7801e40d45fb905117fb003c822904297ef032481a80bd079208bc04d809d17fa31ac82984d917f209345fb5053817a0f24117809b013a2dac1268b6ca0a30fac5b784d917f52ff65fe8b70a08b31a45f4504396de303c565800b05a23394549503589ae137c5b44ffd9ffa2b6a819cb4b0a022d22804c1ad1f4317542954f9da08a2ed278cc13d027e05b40e44f17800e27da75bc5031fb13a7e8288b569cff0a3481a4d8f851a2e526c3ce6b069134c60c78c8ba09235aa559c00d152d1af626e8fe48d0b092c05140c997d62acc35e80c90d0a2b2464584dd16b91a1606484dd0d092aa657a86c1800e278a342c0c915661a1482c86bd08c61b042858ac709b6023c5ca8ed31f391b06360808f15522b02360c6c115e6319c393c4db16211b062318ed3001e136c5b8459d8b3a15c2342c6bd15661a1436084dd0e4e2d745648c8b811e2b7a57cca311c862cf256fc00f15f11c9e16d8727011e2b7456085031553) (ReplayFast.packedGroup 6 0xd561aa8e56a12f094c8088dbaa12b0e246784f4987fe3d22849c2c30b1632da4e4c5770122091c4e480b8996f13cc65b4df78b2e37da704c1df1c11424611c8d9c8483025414d82e5048132a66b3813d195204fa847c13d0056361c1ad508d8596062a845c3551a114036472848f000604fc0218309022d3e2e072802b004a0f0c1b74f879f1602da613c3631f0e2d0a13dc345068e09ea612cc25201a309a7e8c36313e515a670685689bdb2fa42178b049a1337b405a49c9860a1d0235bc2bf06911a1e17f83231a11195608680390ca913e611584f91e4518a615981430521186e23b809f0c5117d6694801b09ca3f42250c4a100be14dc30d41e58bea1a1c0f2454f8a9e017c18e89c8872f0e9c299854f0d6e0e5a844c2e70b8e0cbc1244d118632127c08f444780320ad422380e095f310041ae4a25860a0d22313c6271a22289221bcaf91b61038e21b80e28db7185c36d41d986020d2417481d8a10f102c68145d385fa174a841c49d074a1b7a700c47d1c02174227dc22b09f63a3a798c4f7196d1a261168f308c3f187c3444d41811e30fa48ac4a90255243e48a8d41121d37761548ddd055d41d61d4805b11bf127c36b40f5859e116c07a4889877613423e6c3bf20b91ee63dc88890fa2031c3e64889817e030446f47b991221ee406188888b730ca42dc4a25876241d20daca2521062e3c0da8a2a944b2d2451281b3167142165c68b8f0a962e42841c1b1035e28fa5adc31b0be129de21583de830f16b40c3818b0446323a0eeca7703ba2d6a840c2ff064a0d226e6cffd027933fe1fd84d099fb33f46e649c999fe047a4e3c9d1138e056c4e44abf87a615da55dcabb02c22afa83fc15b13b927060ad89c0959b2bfc584836313992b265668ad91562032c564507d895e03442194bc187120d72093c12702552bb6576824f178141ee341864f020141e600d8078a0ef149411381d6a0eb086403b5073868a0d1c13e4409812610244924111800203940598041061a0442838c1af026941be25484af1a3915962a585650dcd41b604780e501a541ae0b98175069112462488311022941a61b383589f1f0f6c7c783dea0cf101c4924b9f86860b142454715889210c21d0c71507422e7a832c00d14f5249649283daa0c70bfc1a45061844e3a3a82fc2a3049141760248f088adb04ec09e835906b6148427f84d708a615b416485a8a0b7072c82cc22b027503de06982c101ed3c4640d884e8c2306bc3088f10a0af193c63e4e699cd204fa82ac1c10275414e1288f5ea09f0bac124504585d636823e5c8cf0ede00643e5494b91ae23dc02f88948b37093c2cd41258a020492458c8b11296030445148b1818602fc4584d818a123602821c01d0e9d40f60738411016940ce16690298446062a805c4870835400e0b68259027939f609e813f02d639f27ffcea50b553ff60a882449ff7105c2ba4fe784ce15d27f0c1771d3e00b2638c099064e31c2227c44f01e53f0e09e8e71027d3e7668e8d4f089212ac21a4f618bc617a423284891a9d3d5e21a8f609d0702647c08f571e0e099c7418f449f0316ac72a845307b53abe2f18eaf1cde179a7bec60b128e12b468e444f889e11541ed4d8788aa361a7bcc17102793dd6114808c9ee704dc2bb432d889212242684127865a03540934f5b8616179267dccfb0c0f035409445b98b72181a7a0d04717bd3cc610f85469e5b17542b941118916044278dc3bd071d3c561df838e9ddf08940eb469f86460aba023c0470d3d3ba60008246976b0f145da4ee1806206fc0d14eb9836e3ad60bb813a95f3099c57c4e9f844a04ea737c40307b9298615e8a609c870b5c1584e2987de39bc6304e07857a3ebc7be8c969bc3175478185c1094e11fc2344dc181ca3b22245c0b3016e122c08b4d89801228326c3c0af01e503ee07d83ce83d707e40f54b5597a6118c5ec4b5396aa118c5a94d6385320a7c0944d53853205526a7c09907b93536240846a9a7b099c09c4d2589b23992685cda11e2a3662680c2c701a133ee04a8128998f000464b4c71865a09225bec4cb086906a60de81a885ef05ac5be406b80ce3f8403542b785ee0ada635c3c50ac51d0624881168d371a6c3a0469f891e045a15bc2b70d3d2efe14f8154815b02b408a46878d0e1d025dac22d01112df60db813a95f339dc1234aef88ae1692565c5770ae2115c16485aa9523154c187c5290a4a0c3c6634a6f880e0f6a492c92506b50f061e0852494af0354069832d0551279615e82c30ae524961ae8d2507b907760ee81e116f9230613b813c872b05dc1ca43798a0a0de231fc4770c7d1c960a98f2c8e430d1c75a47178a16342a38ac5051e611c362858e288a9f0e9c2a746c39c0e1b92356c50517c507ae0f583488d4b088c18781d88a2b0c0417640cb9ff6410c3528be10d5a2fa4212828d0e2e002c5f38a8b0a2a2e2416b8d95159614141f080cb17c51456212803303e6137467281a717ca0b441748725159614041f08be30baa145235dc5d50b7d1ae600489f08d67070464746ada08e2fa45f582db1da51a9626c8ffa8cf700c4721464781ea132c08b463b82fe04f22f5c0330351160e2808be28adf08cc6a68691035a1aac6c44511861609f222fcba9083b025458243e38c5e19ea1a7c5091e35005600a8095069d0d4e2ea8352802b)))) (q (q (ReplayFast.packedGroup 6 0x2bdc0f087db1242027c41d40699f4216642ea85710a4e084c2408f6f05fe13bc01c8423077a0b2428685af04f2011c263843908b6115c752820d0aae14fc26e834914c20c9c06b813b03160bec1ed838f00d2406418fc31f018e030c3df87bd0f4e0cec3e3431f8f560fd424d80c10fce1fa418f87f087eb229445188ab0677125c18fc3a51c010bee2408468841b0ef482c8562808f3e842cc85d50ae2149c27783bd059216ac27c813a80733e842ea8527077a15c42cc82c90a1a011c1098481007242646c884d1094e12a425185c105fe3dbc27785ab0af6137c26d8f2309f2162c1058221045a083409d8278841b01b42d7823d05d60364079827515b2083404f887f108221ac4278821063e206c250420d8fc21fb43e881dd8286077201ccfa10baa149c1de85710b32168401c834505fe158c29e85c0807316642ea85710a4e011c10985d50ae2167c226845708b6168421c8fa10902149c1de8599059214342b385af1d4e17047b7803906923bfc53090810ac60c9c29682fb131e264448c893512e22014438898112ae22ec17e820d08fa0cea17dd0cb20f60be443e887f10b61ec441c884110d6213c41082fb041a0cee1d282b506750be604f87f7101a202c3fe85cd21061cca01cc20b04560884116827521960fd44bc891b101624143cf887d0572007401c82f9013e194a1fac5cd0e5e1cc439a86c90c2e0fcc1fa87b1107220cc42082fb0572328418f887e87eb027c3fb87d90ea21f4401c83af20f109d64c78991123223ec49a880510e20bec15c831f0d421742109c2c90d763c0c19482ff069215642ab80ad8b0a16ac2638694808f175429385710b320b2413a83f50872011c35d8f0306520d242ac85850b55011e1fa84bd097610e42cc8275013a3e842ea8527077a15c4164850d0ace16bc24084d1094e12a42518047131e22ec4c885cd0e5213bc39b85ab0af6431a023c3bd0872120426884a30952426426084bd0ace16bc2218445003e173439787310e661b2430b865707ee0d2c1c780371a0a12fc05680470fb21f0c3fe875100b6084c03a44bf90b613dc1b7401f859225e448d880b1e6242f4056801f002621f432a879e87eb166413b826904ea02747d085d50a4e0ef42b882c90a1a159c2d78f07092635941a58d0d07123cc427b857b0bf2137c35d89d90952128c2528cd11e46424c1058221097e433c1fa86c50c321cdc39985cd1186431c4ce50cf92ae24d44c78981132223ec48c831b0a6e0bec65cc2b3197112fe25f90cb131e38044384f079f42175429383bd0ae23c1c24084d1089a43366818468a19711dc23a887ca0f70fcc719c6c50c321cdc39985cd118638cc4ce4f9f8ac60d0471f82ec9d4f17542938ea70a7a3e7a783c59904ea1754293857105921aec78183290692155c2c2860a9acb3e842ea8527077a15c42cc82c9098e359435d8601155a15641a44d65898e13147d085d50a4e0ef42b885990592129c2e0838f09de16ac79183410442380c1764d1d9aca08d2057c36d1b0618ec0bf80af005911561b5835b08aa009a304c2a3085e3d4c68e8f450c12135c7835061894610d4265846aa08741147038ea084c70974131834899f712a467d4f758e2e0b7483d4ee999e2360c1b68ce10c7605fc0248e13805a361e1638d8680a339141c480509a8b35147098e029d530ba41a44dd5a0aa13ec7544c998f9a3dd41e1835896830874195814d04052c0e8508bbe8adb05fc1b6856c959b0bac7748c96958b17542eb8392956f17541ac8fa120c21492557c0e5004d25fe00090668fe705640b28ac48f931fcc06387c890ef21dc55b8b0307da2c9a43bc877156a0fc458048e9959a23a243bc3ef07d62aba433c6d10c790a462be831b056a030c433869b0521219e2be8c9890c70ebc30e447b8182030c4534479909a21c42be887888e711cc23c847508ee219a23cc47310c611f44bf447388e611e423d8876966708040374aad8bf217f42d583470ac527b618e84a093b308ac0c249c19382276c1b18b46938b083c00b8dd4938327645a08161166526fe4e289c1137d26e64f68015141d126624b849911f10b3e22d82cf0b55236629e860a919b233418d831711b11fd63fa90430f151fd600d80170fe91e76865878500ba14dc3ce8aad1372058444750cb9202050c4ae479d863a14dc2508aad137205843dc47858f3a1dac3a78785063e02fc25040df813e037a64cc31b193107960a181e4a193126447950c7864217c22b0c3c5045a15827d8c2551ae2056c7d88712a18b31842b590c38c6e1c4a775c1070c6a094c0514aef8baa17042c285708b4b2bbc77585a4a183114c7838df3048918266d0859309b61822819c277191e2304819857484c309846b650bf88021342706ce0d1ae1195610986548707074c1c18fa0957f0eec1c945bb8b762afa85ec4d706e942ee07280d0a173023c67980e509be41f4762835aa16f0c9c7e150b5861235b2859c269048942c613290af848e39dc12250ad84ca3d52855c50b1c6d124602a84910a5542a604c8436a14f05e409d50a5855e05ac1a450a386820a640c542ab85560cf413e50a184b2371a84fc11b0846036284ec4cf0996426e1ad838e81bf0ad406180de9d1b0d2475d8e8d027d173e2e78cdb07e5298617f8a60a13312941d984d09caf08741a383411ce9) (q (ReplayFast.packedGroup 6 0x11042228934817f02fc3d387a90f5a27b43db40bf88f602fc3ef880713da1f0205fc477017e0fe40f2843b101a27b43f0447b9002200c3ee87e90ffe0bf4298820f19710fe61d3881313da1f8a0f2c3bd199a205205fc47b0f85011e2cc85d50ae2007c18382c90a4a167c0b083490bf61aec23385c10946124c264908111ca120484c832714c20ba418a84df0af614342b385af0186011c82e80490112004c657838f00ae1ee41a580b5017e07941fc847b8f8e1f143df8211874e12f20f2c80d10121fb43f087fd042214cc0f243f9818e10ec3f487f10fde084e1d383bc817f1fac40280c70f8102d615c863f08f622ec05f8956808f007c2cc83070baa15c416483490b8223941938a6101861aec240909921020ba42b380b5021a011c7b98f250f720e3c1ad834b06ea004c109404783ae06141c487b9008e00b445889c1003a41fc4fa40b58b3217542b882c90b82420400f830706920c9c03688e514c20ba417d827703ae0e2405a8a85002a2a6217dc06d01ae0f9402c8a5882c3007c10d84db044a088c0dd81cb039a0d042ea85710b3e137c2bd85250b32159c1fc834b070a0dfc26885f90b821aec84c80690952239428a806d047209a411e80d905f605841ba801300b22ac43dc80c30426294c528815b14b9084e0868213057218fa02cc06d0a762994086821300b2027c29c85588a7701b4061853b09f3041c50b416180da00b427c816100b229941fbc0c307ee1ff445787be87ef0fdc04f898080b30434109809f103a1d7402c883c82c301b40b0854914ca0434109809f0ab3205c02d87588a9301b40618e1b0a77043404f821282c301b429c8a6502c21ee229cc10d0426017c02e809f0ead058603680c302c227d406e810d020e286a0b0c06d02c227743ce815b013e04344d5416180da03740b28161021a29b227ccab10f7212fe4df87f315750fe62ea857107f216142e044bd88760ef21fcc5d50ae214942c483f88943110c700445b8e7a1b4c213445788ea17321dec47507790fe600f81bb039a0d042ea85710a2a3d141f485850d750fd626584cf071d0f062e285c1094e11a426584cd090216ac29285f7044e158a023c04707760f021f4c48108d213241c743e5860e074c0ea82e704f10ef630e872b0b990be621e886281bf10ec06f42ed898a120434a4275818e153a110c2b302860c5c14741dd8666371a056c2b3028617d2039c6bb090212a423440698902128c268404788ae0dba01cc6bb1e061804831401f8baa149c2b884ef1f4201a435d84810b3217542e080390a4e0ef42b882c90a1a159c2d781dd0b564264268857b1e4613e42c58589092612a41058221045a01b400f8269047a3dbc17d80d9015a011c532810d04260f941f4809f089a1734394872f0e661cdc32086df00e61d5c863876680e701cc1d480e1057220ba109c20d042622dc02c892e8427016c02e889c841b1e4c3c2877c821b1b543a6874500be1d1a023c04707ca0fa4061809f041a202c3fe810d0ea108363e4820d018e33343a483a90fd108363a287c70f7e04361d48e0081873c443d580c701861e9a056c06d1fee2ac2023c27508f61f0406387ea803f3e8403486bb0902077484c85d50a4e0ef426884a90ae2166416485ab1e460884116820b0682124c2c4858b09b615ec22e85c105fe0b4401c824b0a1a159c2d780471f3e0bb413c80011c06027405680d919a20e3c06d80f506963434009835f0426007c106845b089a11dc1fc86c50d9e1cdc32c82f9021a244c48e8897122e0fd4488445b88ea0fe466d85cc889b21bc4428825108a214c1fac31b0941007e26884930b5e12f4260843b003e173439487310e661cdc30b8657089a0fd443f8b5b109d11363b690c70f410fd6086890f00ed084e63c8ba8841b0834865847708ea20940638852841b0fe436286cf0c321cdc32c87330b9a083410982f9021a22145ad885285f31e945ad87868427244c0638896841b246c3cf810d10f907767d080690d7600e42638481079211a2084d0cb05f103f61e48ac880d33e842ea8527077a15c42cc80690902129c26885a10b3e3a9a034cfa10baa149c1de82c91e060bfc19483490ab2155c03485850d2901a62638aac80731754293857109de00e42e285c10b0a3a9a01cc5d50ae2149c277803908463e841de859900d209a4681810908b60b3c05284df0b0a136c791858b0d760884116848121321344254806d01b22c1c5f78bab151a2d9c14480fc821300e421180691a0616642ea85710a4e13bc7d083bd059202b41a083291e461aec2d58481098e11a2056c59904d20bfc2ea85710a4e13bc7d082c90692155c1108109015a1aea084c3bd09020bb47cf8e0300023422034c59905fe0b442ea85710a4e13bc01c84231f420ef42a48595059214342d7821308ba12047b780691e8a08e411e82eb05ce0d242ab822b044208b417d8cfb01ae0fd4036820d03ba2ad45928b2315ee299c2848fef03c219f434186ed0dfa193c273853b0a72040c080843d074a15f40848ccc83bb108c3dc831f018e030c2d587bb09be0772106c42319f63d142ea85710a1a16bc10687ab063e13442498ad907ee1fac3a487e90fe20ea421d8e0087ef027c23d431f8872115c18f43f58902129423442fb88b6392406c84a909a108367a28cfb00da035c5338ab5164a) (ReplayFast.packedGroup 6 0xe5a108c8dd111e234c478827511f9083606083a3008a135403985d50b3215c4164859d09b2047c292801f0a1a159c2d785c103c6239446684410932084419d820d0afa20ac46d84a111b908361068900888323cc48388eb11f6241424e82a988860ef2060c04509aa01cc06082a90baa14942ce82ed0b3215c416484d9023e1684271801f0a1a159c2d784d10926129c2e088e503c62334108838f006e07541f282e7013a1104479889111aa240c5d481610a9d110619d8661106e15f4415433b921a15f447140c18baa16642b882c9008a167426c84d5023e149400f8d831a1a1f3406042a9808a135403985d50a4a167417685990ae20b2426c811f003e1aec78186950652132401c81d5044a0e3c6c18d0d0183393c3dc80c080e701142ea85251a36170435d807318ca396a08fd0911b3a0c8c15440c1808a13642ea8525003e15c42cc82c90a1a16bc06b811f0b821aec24088e503c603040368a648183159c7138af3093204344a580c108820e8c700855883c70c946e340c19c4e159c086894b0182110404e8d0d0ab219840c4c037071d047e06b802d008a17542b885a10a4a007c2cc82c90a1a159c2d781dd00da047c1ec8d0311ca129c7c88a65021a389c2208559000a113208fc5990baa15c4164801f0a4a0c1c08f8349065218042e28d5108d1047e2ea80450b3a007c2928341039a3c3426284c9213503060868e2708822ac42ac833b013e078c46940458baa14942cc8571059201142d590231596047c0c480c0889b268c08389bc8783088c65e40e390da038c4c44239892e0ef4440894308ee027c02e8df081c71abc7e985d0818316642ea85710592007c1ad84cf099611ec1c7832903a9017e23b809f00be1e3c4bb896b125222cc18e80c120e9017e071877b0f121da41d3831d00be1e3424b80c10dad038e10b82b9002e226c1d880e283130f042cc85d50ae20b2400f811f03ba01142d58439098e2b2c81182cf0a4a0c1c28685670b5e09a477a804b089a0ca42de8239047a0bac1f286a70c16181c777852d09ba00b419d84bf09ca06242a4c75b10ba215c42d885f10b20ec424b84bc89cb035c2a4801d09ca030c4e344e5803a027c272810713511396272899301f222f22a4c06d08b6043400d89ad136e056c4d5444d8baa16642b8804520460b242d584c7099611342e241898a62174c0c485430e9514c63fd809f12e9062639787310c821c140c487f912e6005c357433b8ab20cec3b888ef11d623b4473847d0a610cee19d8549075e174c70087310e0a0624481849711e90cee3ba877306761de22acc82f105a20c44198835092e0e941de454991fe241447b890908ee14c210cc4970431150e04f87970f261e6c19d878a8a771d8c04f87988a73174404f89948a63125c37c445b8ea21d0c3a6874b06761d521e0c5d5008a2b2c2cc857120460b242d58525003e116c23d8f45078111ee2cc801f060e17542b882c906b60fd40e982791a060f0222dc11f0baa15c42cc82c9008a16ac26383290a86182a226cf4508d10bee425857d10c108661d284bc823f16642ea85710592007c2928045204616ac26584c70b821aec565811f213905861468bfc823f43341f240458baa14942cc801f060e15c4164857b0b3e05841a485fb0b821aec1748a6121020c9c240909911ca01142348f9109a2394c0eb83bf04ee1624724804780b20bec0058ab0808b16642ea85710592007c26f85250b3e058466c8307069217ec2e088e50d76120484c83272102298417483150af614342b385af0926128c02382110426029405f811f017a011208fc43b089a11dc08f8219119625244d0805f074e237a10cc45b0be1047e4a9898b126217c434d8628817f10ec22b87290e6e1b442f8811f017e031c21340bf904e232405f88b8823f255442a80bf12c9029618382c906920c542b380a5017a086422b87290e6e196c2f88987118a250402f811e843324fc461899d13da2612052c307008b392413b80a5008a075a056c219015901d622b86610e6221ac42087611042216c30b805f041e0ebc03a4213860e0b241a483150ace0fe4109898f131a255c43885d3042e0acc17e86a087f30fe4159847b0be221e449d8999132e0bf431486990d4511ee39d873d0e561a64314883f0ba224e21fcc95d114e24844f6894e84270c1c1648349062a159c05e8e49013a09dc0eb80370092084c426866112b5084e06382b30ed6207c45f88bd04323252108c21111f6237444780c703c9084610685f10e761cfc395865f08ae24144718895129623dc0638d10841b241c48688f9121620dc21d80bf874e3802023c5990baa15c400f8307059214942cf8161069217ec35d85c10946124c26484df19b223942409099064e420453083150af614342b385af008e02fc0f280df0be2241c3eb890d11f2242c220821281bf1cec39e872b0c82115c482844d0faa037c47141e59202223c46989ed11e102fe2bd85af017e0794009801d002e42f43e6878d0f121e443c782110419079615c81e507f2038431e87370be222b436388a087f3110422288ba83cb0ae40f283f9218e1cf432080e1088211144c043f98572261c499895508821b1a0f2c2b903ca0fe402f811f0cba190434c80e10c521104222895687f3211c49d8945088a0e9c30d41e5a18e27b439e864101c2))) (q (ReplayFast.packedGroup 6 0x1142d0859d042208340f1839709b2135408f84f309ea0304271850d0ace16bc07a86bb00d2128c1d18431086a0f5c05e80ad1d760d24782820b045e01e40668ebf00ae02fc0ac810b0e521a5c0c4815f0fde027c4ac415f8566057c0a1828e831324dc04f87e282bf0c5c18d894482b321b4440888310ba1d8c43a88430f6611d424e84430db62712085c5390ba6204205fc159014a1c24381872b0ba60d940dd85310396027c23b9083102901e604e806d00ea01cc04f847703120d9427c815f021a09d472787010e121c2c00986970c56073405f82b3051e050c6508781021601e20e6c94d12ce110c841418985fa174439487310e6a1cdc38280a503123284159896512a2248c24e8c7b0be5062605f8965064222a205fc31706320c6c45040ad83c60ba4193806d006a000a039c1bb0ba21ca4398865b0e0a0294039407580ea02fc42f876511022114056885281eb12b48124039808a13542ea859d007203d40aec6bb095a1a5207ac0390baa15c42cc82c9003e0c1c29280450b421674108820d03c60e5c26c84d5023e13cc27a80c109c614342b385af00d2128c2de88e5074610c421a83c907ae02f407a815d06ca06ec23b8189019a072c1f986cf0d9633b438280a50f46250c4e288108397111422187fa831301b40c441bb92ea26544ad879b015a24e20c4c56708ee057c10b82750e1218641f9844312560cec3c8415f918e25ec3d18943063a016c22188de82bb02f4286847d0ba21ca439787310cb61a5c364870502ba029403983f30976110c3c789291d8622ca039c983117a2564039879882bb02f428680cd064e0d2410581bb0aa21454117815d126e08844ac415d87e6111422187f881eb02f42b380f5019a0c9c75f834900ae082c0ac886d1102220c42e876310ea1ecc24e8443003611d46f841598aa21c0438487030e6e18ac395815d08ae05641b2415d8ebe1fd403b4159910a214c18d849d0a5e17ca07ac56700da01d405f83650eca220419d8844817f173422b84b910ea21a441f854f103d01d639487310cb61c1403a80a5842e154203ac86d10a2208c3b1807380b6344201cc5d50ae21664164801f0a4a01142ce8211072e136426a811f09e613d401c84c90d2a01cc472807508d2332c6818097005203d40618ab080eb17542928571008a16842ce8211041a1664164801f072e135401c84c90d2a062427984d909ea030428685af05fa174439a84691e8a340c78280291d76270c18a8ac102be057465040398baa15c42cc82c9003e149402285a10b3a084410681e3072e062426c84d5023e13cc27a80c10a1a159c2d784d109260e9c01c84a711ca02946c1802d071e00dc0e381d5039a0c540ac8213017e01d20acc6610395029600f85d50a4a00e447280450b3a08442b885a109a2129c1d384930b320b2410681e3072e062426c84d5023e13cc27a80c10a1a159c2d781591a1a0e3c01b81c703aa07343308315014a27f40e5c47908ae11d403a87310e560bec3828d2905f21d8a052c567039602f406b83e907f202fc05243e98cc211e422b80750e620bec3828d2900361d8a0e5c66100da03d406187f514ca01d405f810d003a0bea0acc01f0baa149401c80450ae216846c88599059213cc1f2835b07d100e62ea85250ae201142d0859d042208342cc82c9003e134426c84f309ea030401c81cd03960e3c6c18d0d1582270c0ac8abc887b11c422b85d310e50ef670084bd087a25ca1d3c4d51a3612a435d4397877e41740248d83071d06262cc85d50ae20b2400f81e3008a167426c84d5023e13cc29285a10422083427a80c10a1a0d940c4850d0baa14942b880450b421674108820d0b32007c27a80c109e60b2426c84d5023e078c1b284e30746132434a80730b7a01b415a899b1286258c46389a1018e15f44f642b5842e0bb42a887090d3a0ad419dc53300ba0cec3138a7904ee0564538436592da254c4988795015a26220c4c0450baa15c427985250b421674108820d09ea0304271818912f61e8c4ca894308860e9400d821500ba0d943168076831317542cc8571059201142ce84d909aa047c27985250b42084410684f50182138c28682ed06b6062219dc53300ba297a176c7870f02050c2998b6c8313085c13a87090d3a0e9c0c482b5927224fc495843b00360d920c4c53300ba062476342a98b8a129c2e04275874e1542108c4d505d908361d9909909621aea060c5d50ae201142d0859d09c614942cc801f060e0b2428685670b5e030426a84d909e6047c17682110b821aec0f188e500d2128c1d183bf086a02f410680cd064e0d241058275055223fc48688ef11c620d43ea8443056a23dc24e861a8553115c2e9883084eb1cbc39886410e0a154447687d30eee111c470421189c614342d78d1b03ba12b4268843507460efc05e88e5041b083425c82110e061cac2e688f7093e2252108c211093e1dcc66f88f48423224c6838886841b083441788e70ee623d447888f708fa110c370420d8422083448488d70a9e2252108c88f11a6153c47e420d88ae0ef439484430cb6222c4678ec30ee1030602285d50ae213cc2ea85990ae20b24022859d09b2135408f84e3003e14342b385af00e603041d1820d03ba0844479889111d623ec482849f05510846108849709362232108c211097a23dc48488d71296) (q (ReplayFast.packedGroup 6 0x350a030c0e5155e00ac1148061030a0cfc09541dd84c605a2031c02b004a018c10f8d2283ab02647b0830b1ad902b613480ac839b39d41728ce4839701e47c541bb864a2892024c0491b5106a615f82c51ea506262bb852b07c2321a0c3c00513e5022e045824482d335b412282930691059e12485c5048e0c2c15e834882c301cc1a4825b052a09120afc5c9203905660079016828714042b2411f8b2e109414685811aed0436145859a82170a2c8294109849e315c7e340fd800e2bfa07dc00f15fd028e07d80a28177239405d40f98ae615dc2298df281c700bc0d581c31de5037e2aa852481bb024485840d79bc2005a066c2bf2149031e15e82aa81870fbc84b40c1859a061a05fcefb027d02d619f90a2815b105c4e440a5811e40f204fd0031d05022e16283c080f3024c7a4407784d23fea03ac2df035101ce048826080d3120c7b6405f812a417a02ec2f704ad016e722838903a63c9427d852880430f0c010808a80b33dec30a8d80809737541ac4047894a3532022c33106560342020c1af1be9006e00d8bb31a2a2cf201dc22d18d500e61a28202803f2bcc5b8842516cd006e00d824f04a22b8200dd013157900666c883de802f17542b8801f002e089c00c84ef1dfd00662cc801f002e089c2ea857105920c1c1a4804114c20c9c19486bb003600641e284ef1e46158c2d582cf2046137426584c719b243341f2802b1e11006e00f85d50ae2005c11384f71596136c7474019803e005c29083570b320c1c2ea85710592089c1a4804106521aec00e850d0ace16bc00d806d008a00e426d84dd0b560b3c8118cd90996131c21c87b9005a035c86688e907ca3dbc2ac844d0f9600645328e271296017410c87708033239c3b980190f9d00e62ea8599003e0c1c2b882c9002e089c1a4801d00360114036804106521aec18a85210a1a159c2d78563007213341d184c90af6137c66c8589219a0f947b7815f0f72035c0f280df008e00ec02585ef0be214dc864404b920e243424c84bc80772344414803b0edd011e50a800d143d01162ea857109de005a020c5d50b8217ec2ff84ef0073158c26785aa803b0ccc19285c08037007c00b852106ae166418385d50ae20b2411383490a1a159c2d7801d0a5a154c2ff85c10d760b9c26d84dd0b560b3c81184cb098e10e406b90cd1ede11cc01c87f500820c7c00d8e33021203f41f9404180122bca01cc01f0b320c1c2ea85710592005c1138349003a17fc2e082e70aa6136c2d584cb0d76408c26390cd02ae0b3c0168f6f01ae14342d789cd02ae15c4167802d00da0c7c00589bb02c226ba00ec157003e005c2cc83070baa15c41648227069213bc2b184cd0992133c2d5857b0bf616242e086bb219a0f947b7815f01ae011a00dc307018632ec66880410005005e2cc801f0baa15c4164850d0ace16bc292804509c616742d08211041a13d406084d509b213cc08f80170b8a17041548d1b03ba251c2688397062a0e8c00e893d086a0f2405e88e500ea01cc01c809d013e057c086804b00d2174419c82b30e62006c3a4404b86ca1f1c408804b0fc900e623b803906ca01641f986c50d96196c38280a5118e258c688805b0f45016625d8443116a25ec2a7892a807311dc03482fd0ba20acc2e787290976110c32d878311463b0c48f401d8baa16642b882c9008a167426c84d5023e149410885a1002e0aa426885c5074617044a38315003e08340ee83971a3613cc27a80c109c614342d7801d219a057a00ec06d0ace239401c82b900b201a41b281bb0396027c02f82b5003a1e8c11c899a80d30bf42e887310e6a1c1465080a5041e08543bf4059818601d201cc10d00b200e410a801b0e62115c2e987ae80b30d943e388110fe2202c3f280c70097127c2a7403988b61d4421d874e802f17542cc8571059201142ce84d909aa047c27985250b420844106801f09ea030427183070a1a159c2d781e3072e00e404e804b00d2005c68d83290b7a3aec1a48f05041608f406c8e49005a016403c810d00ee1c1400d80a50ea501de398843d101e1ed407c87c68037185c3828077014a006c3fc407980b201e405a80ad06ca10f43988705014a038c4c140ad93ba02fc05280ad0286042a05fc7090e0618ac3958077138a10f402d889e816b14ec05287030e5610f4176836480b3130402c845b0a8601e405f875e80b30ebc1d883a912d5005e03485990baa15c4164801f007202741f28525009601142d0859d042208340f1839709b2135408f84f309ea0304271850d0ace16bc35d815f005a005c1d184c109a20e9c03680d7071e0d2c02c80b5021a116c53283a907ed02d606b809d00f202fc23c80b5089902fe04f8549075a0e9407140798fea007404f8548802f027402582c903c60c1c28685af019a085c05280bf0e161c0c02b86790e56056408682b900f209e409781690fea007400b84570f2101e617385af0a1a0b240f1809d0096033410b80bf00ae056408683e51d763c14117823d199613241c780790696030c06e80b4819b033410a820f0a761d1a0afc0291c9d05662548cce819b02b4066810b8312210a066c2b30286033443d886d11061ecc29b8290819b042c397867702ce1fd404f880910221ffc24b83bc815b1fbc4ac809f10a101a62cc85d50ae20b2400f8039013a0f94292804b060e) (ReplayFast.packedGroup 6 0xd7c06d42a382b6351a039cbc7001200ac7678073055e174c0e18be1160a16f40ad82a30a12077c2c442af975216f45c4810b8a121262039cad700e6038e0c18ece80e72ea45828037005605040398b8917c23f7433486f317d227c407282af09162f9c1258ef881432fbc04b8b0c81073f347d6402b8106038c2fa85f70142185c1e48be704a2042c004815713e2360c1b683e1005633d45824617802a2f1a303cfe3012a1ad22fcc00f1639038e04180e30bef2f7c169c0972071038e76780830bea1ae400a82d3178e135c5f48d8307c2105c56b824f1b7633d43488b050c6a038c6308a388beb020c2f9c00f08bd17c661f8a408bdf121c20c40db9c5a35cc06d81570e3d17a60078b008bc731843198c5a828b19b430a81448bc3013485a8f9281073b3c366808305a72e2426a82d281073b3c041859d816e2ea2041cb8909aa2f940508df5036219c4168857b1752091c12482bd17c616746ce80830bba0a0a2ecc6cd1d9d174e61f8a2c85a72f9416980a08ba33b3c2e7c6cd1711124e5038501140911e6125902a81d3313c5f340e381c603a20e1cc3f1461020e039800f00122c144f8808301ca28e423c848a8373003c58f4183987e28e2027c02f009d038e01980e500f6009472b818301c503a60e1803300f63e4c0dc80e301d2124a071c1c31d52038a05bc033016d17365f485bd89b62f922ddc6ef0b7631420a3c24f1f92051c62845bb8cda051c09945a19726005c5c7459d8baa135c6ce459b85f60be42ccc92507f60ae22c5cd13210e098413485ba8b130914124824b05a204cc6418198830b06147ea427b868a09ec245407780ee42cc8498d0c8a9f017c2a780028907170424185e88b0b30e43464581979633c44fc447b86be370c5f3437388f631b20b0c285213d020e0728373010605822b2cdc5048d154e2a980d68147093c05145538baa154c7d0455985d6091a2a9c2e105d641da2a8ca3b00822fba1e5c00513c507160e283491de638f2190c3e107960c822a7c2a31c8d153650c837b154d11e612584788583002400689b0824f003c09342af80e609a413090b309160b9c16082ae8a930a2c54a454386be370a29dc58f048514e6335854c8a63003c064449988f206bc12584991e162c22296c5d50505145600489e289f7003454744f9801227a227bc00d1e9513d6284849889e7003454144ef801a26d223cc509035e11e409a44ed8a0a3f62275c00f15e9139601981fb034d138e20b8016898306b47f544bf835e356225ec389156d09367aa824d177d12ee205801689730504270443181b610c218cc3191ba2425a15cc097057112c60198c42816702cc63644a787121b92052c30b0bc5010e6868417011e000c224835d07760dd426580e7014a3424087804288ff11fc2e1449781ae0b4424b44658542413a202c465080912861688706893f07547509091208912767ac86ee816f02dc82740ad882e2f04056449b86da00aa24cc15b1919125e00b83e1186a33a461c83772012065a249c1830049123e3618d7288fb023c366447b845242ec67984af00c111e66418c7288ef338c0728def155d11d60188c4288e7092c7a740b785d6381c12340b38062039408880b3016e37ac0d2447181a23a4406a445b84ee323c6868c9d0175115e8018ebb1a79077665881dc88a31bbc6738dff0cda1b741f084ed026511360198da2804709dc6478d0d004602ea224c0e518da023c20b835d0e7202dc1848042805735e401580eb044109061328241195102ee20b80bb06b9082e799818185ca082a041c08303020092114caaf1af208a415f8184855f0394157444784ca1102222c4a920d9078e0b7896f03c60552221c97f19d511067a98e771b3103361338db101f202d414f80cd060a091a21ec26b1d2910ee2328e6e863f0dac18f443983c23222218c24f0e3d009e79f80268087123c0218116885b020c0b9802488370d8c51a43f989563dc2093c00d14c5034e09380d287ef00544f443f39daa1c3c27543e9838217aa179c1d305e502fe0e080be87cb17847ae84011a9d0c46188874080730c9401c82f087af0c1479d43c585b608d21e0c45108963d121dec4c5098e106a07bc0f701b10ece51c838917c50ec658f8b170b2e2c721d7c48719fd0eb66c883d8875339442f3830b027d0e9e56e8ae50b962b821d2c3a51fda2e021d2c36505ba2eda1d1c1071ee90e5e20383d8872b04fc74c900e870f0eec1b7436585b60b5c5cb4357889242fa19dc22319550ce61b48081004d0cc62038d8d066222241ad433188020e1a07ac5c501ea16fa190cf8301710c7e1b484d0863b363455f8f348637056c08642fb86fe0bea18ccf771ad10c5e212825507de3a5c6c24315860e075a17ec407002d0bee1b4835885f30e1457c42ed86fe41a215cc4d11b2210b41ef42b58a523aec195832f0a8d0ace12482ff04890aae28281b31f790a465c382dd16fd0a3e853834884f30034543427582d605b41a44263961e0fac583426184d2091a12bc51d194d08e62ec8572845b0014504422186b6402c1ac421f857e3b0410e832b168206141038033072908661728348842f3074281863883ef07a40fb8dc7210217aa10ac2df060e06920f3c1e704270b7c1a4421187d638e463f420f88a63d12106c3b3071d082e16f80331c7a0d220f2cc7f0e36))))) (q (q (q (ReplayFast.packedGroup 6 0x33940d38e0303020b9411f806b02aa3a0464c442b89ba04041d98f4117d62e24117845f17ca10ac2c243b387662ea22c5c4df18150ece1d98b4317d61374080800117ca141c24e84b31e8234d42c243b3820200545e38b8917d62d0c080904717520b7482583e106ba0ecc2598ed30b0b137c5f443b39f8a0e8c1d94543836234b229bc4df179d0cd675e8cd50e2d0a0626f8b9482031b34080833509ba2e2c5fa8543187e0b7426f8bef14763d041408bf2866b04045a24321972a34ec5c8429385b234e2080c10109ba022c5f58b8908c6137c16e8536850334e434085b682031b3426e8100820b32bc08841018b160a4c61f828106423f940808b8108da137c16d846317222e5464985ed1db6108c4b4833515e904065d484d305ba118c3278101020a28e42c28d3886431b345cb858b052630fc26e8bb71fca0b5c2698a470562092c63b864f208e0f4419083ce85271b3426f828116722d4416e846d16a6137459e8b4b169e17b4649829312d2108c19ac3350c0a0a9406c454389ba2e82161c50b00ed0a4e5a88b4f15e235742a141cd859a0b0c0aa408b806607cc0e684d919ca069c73d82e500d608941a482931d02022c0aa41cd806607cc5df8ffd058a07322c5c6cd0b15163612782b08b17137c5c484dd16862fac7a082dd1f460e8c16e858b1a7617c22c5cc3f148914de5f28d3b17d114d66b1806c8a67364c62043a3835e0e8a297c1b10b1512262448929125a14bc493448983b6249c29b853312f9119675d8528831b0b140c686a7050608ac1be40ff820e03fa215c2dd1db50cc62038d8d06b60da41b58d91075a10ac2c68331158a16fa1dcc0970c55085605b833d068a0854185820708ca4242043c3b9010d10861f58fd882c333940f982e90a6a07120aec3df07ba057407a84890841040e0b081028c5710bc1ef462988561342086c29f09be03940868cf320fa1c52313c35b196e15d21c3c3870a5118761fd8018856306bc15845f787de17da2a7c1df0a9d186e77980728c330fbc7b345f784a638322facc7508c62aca1c5c00d153902a60078c20809b000403d81d31d9a1b94026838b0151178600b85d5049630a20a4cd33029237f22e9c00d14f9173e766813f038200d20c2c18506e63f522e6c033170516f660c8fdd149916766c890888b37003c590458b986a1bbc61c866d1aae3f2a2c4cce71cf2316a2a9cb770a0e2dea2a7c28b0d1e055c6de86730cea30e46248db91c11150e2f68cfc8a730c2413e451f9642140c58c44f58a062f52276c005141912662838498878b093c1e244bf849e0b6c626449985b23862242c50705b6365223dce5f1ec60f7a23cc13d205204fa228c1c100964154293822b1cc110c6149829902d20d24185909088533c94766825f04e90f9617b834904be0b7c6cc4363849611020b2c16506c611420b8c6910d060b6439140cd82e203321d4c0950a9d059e844816686e70b2c5cf41c58066071210fc0970b3507560ea83e4817702ec647414d829a087a0f3c1f103cd0ce624683a882d332c40b442618a3e39a2011c023118108c604790ba832712140894191812242ca0a5c09104c100ae097802a821b0a7c85c410b80562d0a071c02b1afd028e2178e5301aa0f847dd4073806606aa015c02b17c201cc76785cf021a028c039800f00563b3c5828ad7080a01e415c80091a82050451c89f11fba03941b9866b067234241af86ab1c2a2f1a06fc15b18ce1b9c3778c2f028a06446de40a380e6003c0ad80a31d9e093c7e3831b0cca19ac3348c2f0c6a312406f810d207237b4085828501c608c40a580331e8d042e1ed80d507c210c2071cb95187e394c76f8a2a80e701cc2fb40df82b6028c1278fc70cd231247b240a3801e01cc76786070216028c5d480b7171204340718009021a056c0158ecf02822c145f289f1187e28e47ee81af0cca19ac33486ed0c46193c379819315ae31041bb84790852037c5f382551f62284c6e183e11b162f1a06fc37708760ae406f8be306f6110c5e340df8baa037a23cc3df07b611741f08c7d08e63b8a0c9c58b08f60dca086c07317bd038e582860917d1028e08580731d9e181c2ce86071712056c0ef84f50a1206bc0e18589050a052c337867318aa30e409986ff033101ce039802b01c6064c007800117c2056c259824f1f923f1c29c810d0cd218d463b8c49046a0b445f485cd014614041f083ef17c62bbc5f3419381c601cc085800f02b612cc1278fc70cd23124345823481c717cc039c5d901c6042c0398b89035e3f7433386691872312416b82370292064a085c02b17c101ce0078ecf0d9a01cc5c48ba91d9e00ac61f84db1472042c5f2407380e62ea203bcc3519ce30e462a84be80e701cc5c4807700560f247678be917c2056c61f8e2314722f8c0d78fdd0cca19ac376862318820ddc1ac855308f501de0158ecf02822b5c5f48be1160a350403b815b14722f9c7ee80090cca27c4376854306e501ce0398bc6855f30fc51740db87c20fbc00b8bd680e701cc06d8ba917120fb40158ecf17c22c140ad8f0b049600247718cdd13e20abc51c40db80e62ea40158b8907da0f247678be917c22c147d88be709321ae451c802f17c22fa47d88be702b6027403d85e1035a1ac41af8e2d01b639041678478893313b45f180170baa3b8c8608d0e855f) (q (ReplayFast.packedGroup 6 0x40e0c9810305b2137408f410382062e220d8c0210921058616c82b0820702cc0b08beb17be13745f2850718b6193462486bf001612cc0818b0482c306c40188161032506c605981b10325058626e824f02c22f920d8cf4105b60f14348864f18fa28e20c9c0b317d5047608e8bf082eb142c619829282c3141c2c441339426430c1b0410385b6118c7658103046d02ce5d480b31515047e21c8be4816702cc26e846117ca078416b8c3a8213137423040b397522d0c5c480b3021204cc54584d9012e024c1e484df09ba000408f87130dde04940ba8161002e0f542018695099238fc1c7903682eb2f9c00d800b15fe406c5848a13162104ce30b8bde823f184c127800b2035047600a8bcc821302cc08e8a8b012e042208eca8b09ba137c26c811d17be2fa45f0811f17ce138c25e8ad71472093c0c1411f84a2047c30986190965047626e81250dde184c127800b0965044e002800b139902ce5a18b89016604cc545813119c6044c51c8ad7049e13645ef8be109ba05d45f3811d0307005c06b83e105a23f6a0bac24f07de318431a87111ae21612089d067003609fc5458ce31472338c8338ad7020e2f9c26e8113023b049471d8be28227419c26c821f05f2137c23d81130b4a2064424811d17c2165c5884133816604ca0b0c03109b20d4c0e390511cc20df2099c18302c204cc5f38bc717be2b5c1f6824f18c2401c31a8be30d223b5c06b416182c22f1c54581750496137c56b800b09ba2c145f284d917c23fa45f180170baa05741f0856f08ba0f4c142864901b20b4475885c082eb137c00584dd160a2f9426c8be11fd22f8c00b85d502ba15cc23383d3059e034a0b0cbe70267338c51c825109be2f1c56b8be907e20d8431a84d90e2235c45f040b3971202cc0c1406380c60552059c16101662f7c0b18a8b02662f9c224810882672a2c08482510ace00dc072827b1faa055c0ba81331ebe3e1c335828507c231dc6d28cf282c305840c18b8883130014545418399c628e20b9c4c50846034a0b0c16114f60f2c059816117162e1401b80cb15ea060c5c984d9171a137c26e8b911fd22e3c2d085d508223e2c0ba81730b56399418a85728307039401b856704a209ec7ea815702663d7c335828518ee3814679416181663fc45e3816102c704c4545416189be136426e803717be2c145f48be517c23fa45f1816117ce005c06b841105d20b8c8358f8a82c303942b382510b2e09ec1088fd5084605446794131800a27c2059c40901662e2469f8a3881672e2401b8a8b178e002c58284dd09b22f945f08fe917c612ec00289f10396053c0a88373016632b4237410980162c12074c00b1365020620282b901022aba041cba902c204245a1808303e600cc0d58183034e0b440d680e881072d0c00881610212020c26e8b8905ae11840498ce70dde314c62386150d26065c11a81ad0496093c0988aec81071374008816102122d0c0b18b890a120b5c0c48c1f187e020a0c4c4bb002e2bac1f0824f1dc617c20b1cb890dde1a4c30a8ce7188e0b5c7de8235035a092c1278131187e16fa098c4bb05fa17540c48ace82132ea40088163012600045a1819309ba07cc6728e7b05a20bbc735815702622fac084850715d5064e26e80931fca2e2416b86ef0d2606c20b1cba909ba2d0c0c9816304df2fac0e6c50717c90716377869304a238945f54193971230fc0c941b19da22b5a0c9cfe516861bbc30a8beb052628e20b0cb431752137409281630c0904060038b2681931aa47494083989e06bc5244011820200440f98033192e020c5a280c902c2060e67282e9038a07cc2ea818313ca3a020b0cbab03e600cc0d381ad19ca0b446278bf08107004404186170d99020e080801103e600cc64b80c9034e06b467282d1010606c40b0809b09c6064a0d8c1f30066339464b81a7035a0b440c1819396862f9c6278ba8830707cc67282e9038a07340c1826f1e59060e0f98ce505d207140e680331cf613642ea89e50ae606340aa40c989be03245f44163806604c2064c083020200440f98033192e339416884dd168604940648ba8824b160c5f240c98066312c24e828d0965020e366801180222f7a02bc057010501de188830303261712008c49702022d0c03b84dd0022137c26c8b8917d2024420e842501922f8456b831717cd03262308d7d002d004624b807700222e445c782810a0200545c2822f019240042128ee71c56116436e86f707c22e4c1ad835d09b20d7c1bb81251719004626f801117d1015e2098354802310ac03b8015092e2d0c02b814109b2134c63b80111bae0f845f08be517c62f1c0d8858c8023339c62a809516162c240d885431ab6388c30682d50022058c15b407789ba125c5a18b8908c201dc0c145058a0a14ba2c6cfeb06b9125e26e8ba91712125c5a184df05ae2f945f485091ef631bc3498ed10965125e5d484dd092d098e1318afe892f04043028b4317122f9416b850918a62f9c00b8497178e30fc20b8a390b1a2b5a302cb4317122e9c5f145bf8dde314c30a8d391495036e1f080171f2e036c56745b7835e290a215cf9918d104c60f98ce5034e0b440d68130820304045ef43b39a76137c5f9423f871234ba0c0c2d90a8504060808015178e04041d9822f0856137c0c08f4108be34d45f4418183e6137404a8001042e) (ReplayFast.packedGroup 6 0x1bbc3498d9717d1064e14784db1f35045e5f38be3084228e2039c4830b8d014e0298117038201cc67084f6822f014c6b3867b1b5a045c64788c1036e07640bf861b09ed045e029804f00e6135c33d84d5024a13cc057828b18a2092c31d84f6815f303c5228c0508422fca04ec17f0d71014e26a84c31711013e20480530216013a029c05301ba2ea2029c09d1d9e014c00784b30d99014e76780af005e014c15b40af815e1ae40c98141038a10f42d380dd05e6079c5f4828b17be2f9c5f08597022e10cc1568b05084a257a08bc317046609c408b42f381ba02ee12680ba85ab0e240e98f251d3214a482d818a815f013c16a8073015d0b5615b856d0326135428a8be908c2153c5f241318262016a15bc24d051f35ac5c4424d8d5a2e220c9c193047f003c582847d1d9d064e26d80dd01632e2423080ba80a72f041c481d31d9a02c402940739ace36b40c98ef306920ba40394233862e093412583e1202208ca108c315060507160e282108453370409d4211882e008c81940218162008402a41f78456062a0e2c4171a1a230413b8dd282630e2417941239d760a3a05dc171171101860918336809f10240a0804f00c204c435980ba8263018402781310066368c09782b717c504c6030804f028204c40e28d6720aa079c7a18e1d1a8a070405f837f06e617942368e6708a2416c5da81eb0692062c790845504220c9c19484d109b610cc29f84b6838b018409782b709f5064e0db90a682630184057c0af09ed018603081c5009d02ae0fb81a680c301840c98b43009e02ac0078c2116422bec58e82db18a502ae04886cd02b1018602781410156018409840ab809e11f40c98141045204c2030c0ab00c108a605583a909c1064e0278193038b40e422481308327135402781c50282064c0309038838b013c04885d8832740e4098c47d09ed0186636803108fa04c463684c906d20184114823082232f8c2818bea815b375c60940ab88fa0db4678811f077e2aba027c04f02220b52027cb8917be02b45a182d5038a0ce40278fe5047e0d54055830f0dde37f430a82890326010c511423f978208fc6a083e118b6312435f8ebd18462f0c20f8b20809f0ce40e280ad16860b5402784db06fa142c1aa82d919ce319c62a85bc86fb4124055430f86aa0df4055ca4f0546306a027ce4517820e2411f840f061e15541ba8c3f0156013a1bec2d90b7d0ce605681c516860ce4559850b02920d565dd82a314650ce616a8bc107c2174c2fa41c5838a105c6c186b8838b13547f280ad16862f9c0e28ba8815b02b45c441c79ea2293a056c1c7015a2d0c8248be1054628e20e3c2d52092024461f902f038e2f02056cb8920922d0c16a80ad1b6a425426a8550815b02b46c181c787c23d0463a40ad85aa2d0c05684d50012269402089f8815b02b45e083e1038e0e241a58f41079e31dc77b80090b010b5619c812f056e0b521a9ca8f187e28fa19ccb8916860e843318be28527091434f8246822340e45c4811105250c661a4812104610a4e82481719ad62ea2088c171011e3bf40a08265027e0a4c132811118d90c5e09f808f18da0444149417182e215b428a4171a09203742b68db509aa15b404783171b7e0b647a0817118ee0f3c1f0835d201a1a345f28c3918590c5e2b68d8885ab03741d08b9b1ad62ef215bc1410a1a00345a180bb056d0a4e18c813c8177008c14980ba856f0b5415b8311062d0c661b98478862f0adc54c431188fa2c5215bc2d5056e0c4423e903886230c64552430382fe0db484742b7856e0b5628683a105aa0c0c06e831086070b5406e83030b350c461888bb886070c0c5c08f7f17250c0e23182dd186e17e216ac50d07420b5406e830285ab14341d080dd062e0b5418ccaa11efe2a0218bc0dd0a1a0e845cb8d6b17850b566368d4105a90c560bf849a862335ac3224303977235ac5cc42d585aa3dfc6b58b9c85ab30d461c85cd146606cc38b42b78122099409e903106e632a4158c2e5048d02ee64788c10176088c84640af99e2338402480ae8527105c68688c11a5e09dc27e83390af109fe26e8d24842b08ec10a40cd82de033213dd00307c902ee13b80ba849b023c39c42378e4202ca041c0830165004600880b28147025c05141e7870a10541ae41cd836a37d20c2c2eb0ac904c605980e5011e047c13d836d0309047e047847682370a2c18c410d87fe3422059cb4301662a2a07fc32503ce0bc2059c4dd016603fc04c827f00162f945f58b050a0e0a7c7aa81310dde36845c4866d021903fe5ef8a8b09ba03fc059800b023d03fe5c480ff002a02cc0058237160a09bc14f811a82630a7c098410d821a0932098c24905a210e208dcf550492043466b824c821b0a7c04a81e7058e11c207fca8b09ba2f1c14980ff1fca1bbc5f58be50c2a2e240f0870c81ff2f7c14980b302622fac0e684d318ee1bbc3288f4100163b2c5828423012a11d40868d3714722b5c08d80fe8527137413f411f960a352c08f427f816609fc230800b0dde19b430a8461160a3524396824c84ff002c5c4823785d63524582421181ca422c23b41c787122a441ae41618a1605820c9c50b0525040e0d682d118b102ce5a18ba91516040c059819317d6410416d8507038e314c5f341c79a26421c22e800b1a7637b20c9cbeb15ae13745f28507097d))) (q (ReplayFast.packedGroup 6 0x24942008ee50c120d242278fe1063e119c53b408d840204cc08686b8807304cc220824b215208040228039011a2f9c04c892507c204440ea8ad6807342a45f381330882092c04c892507c2080402281412092053401c81710412178c56d8e0d15c5082651e8e0d148905c63049038829b412409984410496026449283e121520804022814d02e20756673862f0dc631842b58a470b9628fa0a6cb971e3e2e3a01cc56d007103de1759045016e09040a68e7303aa06142e2832f0b1e0f4c13b80f71a1501e6220825904be026449283fb08023b941a48ebb20b614a41bf80788247110412c825f013224941fd8401024615541bf839908ca0ad41044123813213446c8906f073617f484481ef069102fe220825904be026449283fb05da1674091408d8882096412f90a9038202fc82a8e6720b613c4730854106920b9479040398882096412f809905da1354091834118e2023413c80391b420cac144403980720a26036823e84f324942008d171f1d05e60db81791a7909de75c844104b20d22099c133013217620a6d0551e4207ac0a6424189aa0bac82284d7093e3c84392905482672e248548be7008a1ae456b8bc70482003c13b8b050c122f845f48363026509de1208bc70c76338426a824b035a2f941b083e31c1109061008a38847f00d467541ef83de1a24036413182620b52104c2e70491080604c81e7987e3b3a0c1c2010736180c2a341738692072475a417195ca2b841d38f1d1f0904362b6810c81e305fc670863b1d12079468f82c701e1030e0618b88823f05fc670863b06da33c46c180491c25036e68f8fa8818735ac0078c8b01b61ae40228461049a2b5c51c8b0509b615b410f8be917c22f7c0618be70bc2060a086c17f19c20db47448d1f0051036e51c810d0d72036c08f8e1108c2384400784db008a09345f48be115ae2c146cb8107012e1a4408d863517ce175400b83e10d0a30a206dc0db08c2384206dc6b9021a05c46b582d7008a09345f08bdf15ae036c26d8be918ba030c3488be70c6a005c2ea8c2904963182029c0531f4105c635c811f99c218ec0d6824b09aa1184721410d82922faa07dc24b215503be6d9813a81cb1c9c58d40b1898e112c235839680a70fd42f74045808a111c5d48045012605c467180b1008a024c0b886cd00a6013c75c80fb01ca04440e08da30b9e399c0778ce1045215541b7811f2071039605881712072014c0228d6701261b3407281730916092c006854918a103be077810c81f7359c04986b31d5e03ea086c093099604320f2c13b1d12347c01241738772394c21784451bd103ee20582770aed02c65d480fb09ee02c402240fb80a61454004814913fd03062af8209078d01160f3823f03ca011413280910561011611f80c1006231b402280fa8183013c0228ba5047e079c0b9804500a6013c06080331b46014c0278240818300cc6d18d67011e0394060848b050a032c7f94173809e011413c805303ce10f411f8eb903ca359c0b981c10d6604fc6708e67045207ac790832308de05620b9c053009e0114065817284832bfc1448bc919f22f420b9c04503ce014c0278b5509a603ec63a8c77011e03941f083d102e634220f3c23f03ce00cc0228c6d0559079e02780450581032e27a8bd8815f16c41e84045808a0244120823f04ca0ac40f24045847e19ec120823f00a6079475c80450382368c3598ce1027e00cc733822903f23c8419181e701962c52022c23f048207940658053008a309405784b5001e0c8c060851e815f014c0658045001a2aaa022c04505d208fa022c0cb04822eac065823f1ace003c583808f01ca122c1258277008a314414580ae848308fc12082e981960c4215cc503182d090606584ee84270b941094117836e04ec10e81a2819708fc065826520620054065843704ca08fc029804f027e098c0e08241022d0416082848a84c709ac1b9813c8197032c00a86cd047d045e0078b1304c62c2c75b8a208197005411f8d6709ee032c818848b01ca0562065c23f0cf609dc12584f7087a08fc0f28eb91ace014c02781170382368c7338ce1045207ac79082d10646391c7a080cb15bd045e13b80530222045a065cc790196098a153ce670453158c73084cd1eb63a6a022c1e501ca0a9c0688045064e3b84114813708dd021e019806f010e019a15bc2d90a16316c3778c490c2a1c8a156c04f139508fe06e8ba902e32e240298c8a820b191c64f40798c520062029c053088e014c03c8ecf016300cc62f40818bfe01ca03cc053009e02c426a8105001227c420281710d5a003481c8a8b00f20ae46a0808118d904160588b8100a6013c26a84db172a00244f18405012604141269065187e000c0078af500f2020415c4105809e00244f1828b001e314457a800d049631b453d813f005e0412040c0810aaa0e1c082c1050395014e06e8ba9047e014a07dc04f01f5057e2808ee70a961b7437b815e851f076430d41e7811e0394238846e83cb359c75c843d0691064e17485fb00e503066b38eb9087a0c62029cbdf207205040298193051e03040f38be1011e08bc0a08be717d2002414589f103ca10f4072842314ad0a3e5c4828f09b61182119cebb1d6a0d220f3c04f178d071675d813a8183230413b85d5002e15cc2088c290181057e28b815f09d1064e12681931712) (q (ReplayFast.packedGroup 6 0xfa4790824902760cac15f821d03d6081a028c2670baa15cc06b82e7027a0b347e1404d8692155c23240278196015c35c802703aa338475d81792071009e02b86b903aa014406580771d9a097c11981790102009c0268015024d009e06580570d72075403b8ecd04be08cc0bc80510282009c03d808105ce3c940bb81d30072059c124845d065642442ed8469099212942b18c450a520ddc093800d001e320453540818196015c0ea8ecd04be08cc01c8179162901ee0ea8ecd04be08cc0bc80810bf60134102812d04ed01de02280510072015c35c80cb00ee009c25c407783aa01dc09182e7053a17ec2e385c10bb611a426384a30b5a164a013c05703aa032c02280271d9a074c12f823300f605e40ac402780ae032c01c804501ca000404a807702460d0417385ff0b8e17042ed84690992131c25484a506de009c599808881cb015c06581d5008a00e46db823305ce05e4844824708ba092c58a800f161e2ac47148a2080a3039402b81410d7215b427080cb00ae00e40228117012a014403b812305ce17fc2e385c1198211a41de835d0a3a060c0ac412383aa08cc75d82e104be1774189411783aa36dc11982e70bfe422412382490b8233041958469077a12941ae82570a8d03ce12c8e6d0489039606580570d72135c0ea82fb0102039412f823f047608f411985fb0b8e164c6608ea281cb04fc0a68eba810307546db80e50465015e065805705d604340408267048e396456680010656045c35b8ed88103032c02b810d05d601cc091808101e6182c75982a881e7032c079805682470cbc1998cc7209d0206175810d00e6151456681a504b206dc040410d84be06f4789408181020d22079c2eb01e6000403a8faf192e01cc0c990a10a7503ce0c2858f209d015e5c4805701e6099c31d86b881e7015c06584d51f361ae431d8ce104be06b4091810d012a05e461e80f28247015c35c84d519c206b47cd810d187a017a086c1d502fe01140ac8c9b01e103ce7ca824881cb0b9c086405781ca10dc14480e500ae07bc099405780ae13e402b80f301ca099c0658039008a05040ea8ed9027e00340d581711509015e0728437012a099c09e8157027e06b407980cb008a0504006812302be07547ff81ab1fce072402b82e71cb20a1453481df0c1e38220afc267086e025409e8157027e06b4004800f13aa27440af89d282470394133813d198604fc0798122826704cc0724171871a16ac81541238072032c0a086b903aa06ac31381c908260b9c2ff85c71cb211a419584a50a8d03ce06580e504ce3c2c022803901e6272c133814d204e075476c813f0d4a39c477a85731cb2167c2c3847f083103ce0a080cb01ca099c0a684db027e04f41118203086e0004785803901e6409c0ea81d91b9e1a9472c82391dea161c20985c308d212a4252806f02b103ce133817081cb2e2407280cb0246050435c81d501e604fc09e81ad035607240bc8df5204103ce0ea813f027a03cc0d5cdcf06760cf46ee824281e707240e780f281cb048c78580e509d506860ab83f281cb048c785857b027e06b46fa800f01c905c67858dde829b0b9c14e82428247032c125825f04b21ae4091817102e60b9c0a680811f3605e402281b90bf240fc2698c7707de15a46eb83b082f30b9c15841718246092c0228ad7049a1bbc31b8a391f9e2f9a0a6c2e70bf63712079c2e70101032e065826702e203cc0bc814d0382387469e8f13048e05f410c414d8196099c079863b02e205340bc82671b62091c17282df069227942d183d71fcd03ce0b880cb01e6099c7a18eb903aa04fc0de8f3d069208041728fb90b5503ce0a080cb04ce05c47a1813f027a11e41668f3c819705c406580f303823ae40ea8ce1027e097c733823304520b940fc8f2081e713dc0b880cb038238741f4820b04b204e415f82448197032c33d81708197032c01c80f3071601140d084d318ee003452d8ebd154906860d082b9182906860068a5b0a9a33a2079c17101e6075475c803300ea0d2477981aa81e713dc0b8867b019600e46ef80f3006601d410b81fb096a069c17281b70692096414a8f2e81e736d400489a7140a108450440eb899e03ca065c1710cf61ae40b8803901d6032c5aa804500722f4c0d0800d09622a2471a8a54834317a463a800f10ed03ae0228039058203dc0b881d51d7203ac6f39039012a310c0ce81a1027e017c12f82ad06920cac06c40eb807205c402280f705d20b040ea8eb905aa000481c82ad01a603ac1108de502763a240cf829b06910b5616a817085d3075475c82d5000242bc12f834905ca043216ac1d51d7201d41a481ab85ca06aa160c1710066310c81c42b1812a0a6a156cec50e2a0d6a14dc29b04910a26117853084f300545c24277847a08ec19b424186b233141ae423f9d4a3e22100c4cb08a6179c77a41ef802a10da03dc02f00f63e4a0eac2591d2905c60b8903b086d05c60918039008a412456b8be71e8238d2099c437012a04ca0a6c0951bbd04ce01c8b14824700e45ef410d853a092207bc3bd1a320d72046c39903dd00e604c8045028204cc492844121520fec12f8259007203dc8548be7040204cc01c8141011a02fc03c84e1024608fa046c04515ae0234099820100720934220824b013224941f080450d7204342f18208821b110412c825f0132) (ReplayFast.packedGroup 6 0x21e0a6803303f639ec25a80a9004a0bbc0908103016e00dc0434103829a12d40548025006607ec73d82ef02420c8c1188ad702f6040c5a1417b81522ea205bc025029a28344d385031c062812054c0a90d9a0532054c0b7012a053404580250152154a05bc099024d00f60b7803d069a04f40f982bd1d01009605b8025021b009c5b2410b81ae3ab2012c0b7029a009403889f081af0b8c7544071807a00c411b816f20aa0bdc4b78e8b033a067c1a48155065e0a9403988c101d500f61a6867b046d009605b814d0066009417b84dd03e6339433d81a7038204342498e8114c23a52012c14d006602dc01380d709ca12d40c181ad037e07040db810d05a2277c0198027031e05ec09e843d04960b1c012807116b22d7c5618107046a187c01e40d7804e05346d18edc816f05340c2810b032200cc0c58edd166e043c11782eb016e3d348218faf07ce28a406b8b75035a2de4669825507de0aea0c8c0b316c9062e01980112086020a0c2c10b17ed060e82181268207093c081417f968605f60158b6482ef36441ee414d829a0224824404980923ea2075cfa91d9203ac693417382d63aec13a81718bba39920b3c1791a923d5417f827482bf39b41528eba829b2d94084c1091711052e30e83da81d30f24093408b8022020c0598099011502d60748b0680df328c1338ed909b201bc65a82751f8608e472c82a11ffd01be133813f19ee3b6421b84d9000208bc65184df1ffe40b47f385730296103472880b506b239640a78375216e3cac03780e90c0d052e6518ebb027604fc1398274824f049c5fb804f15ae2fdc26d814b17d213540a6831b17c10536007814d160a2ea42588ece829b00ac82480451711052e03b8bf6820712d408184e48293066c74e41419aaa366c09f413989a631dc5b88af3003e0a3465f8ff91bae31442ca8d6116dd04ce0d781351dc619ac1f086230a65049e5ef8bf7004e049c098c18f0262042c82441319c220112096c027168e00ac5ff4127978e00542e88bf68237009c59c802b172d04460a4850b0089043e02b8b3481a738346ba8df68187001c4ee40bb88ce034a05cc00b14e502764fd8b0e80af04bc028c08316c9002e0058af2808b0104022801500a2015c0e1901480af015c03b404580a201dc022805780ae1bba022d01500a2011202bc1af02890146020807700562fac04e818f00ae2f7c00a8009001a0b0c4f88a8b147202e41f083ed15ae0644134814b0646014205cc6ef0cda33a46ff837706be123a028c0510171027604e80570dde00340a281ad17ce1ae45ef8a8b07d63e34372409d8dde05140d78a3880af02640f38099005628e41618bea80a3043c1784045801e181c0e140419d9e17cc5e3804100ee30fc015804f1e822b5c0158a3907462faa020c051008201148338ba4808b01048338c3f008a00ac51a82c317a10106020809d0dde18541578027167600ac0c782911a71010604e8045005630fc020805709aa30fc022802b017628d2020c041146902ee15182c317b502760138c3f021601dc04e86ef0c2a05140d781c714810276027809d0dde16dc0a2409d8dde19b40a281af143a1354705815b147902260158077804e2d0a02bcbdd058628da028c09900a101160138b3e8073070401c83e90066069c0f48ef30376044479c4027808a009c56b403984da05f409c4027807202ec792809d028201146a28b89004e2ea4766824b00ae01dc5f590491c6d01de0448077018502ee01c80270cf602ea088c4f10a4d01de2ea80171d9a074c03b81110a56121c139826d083205cc26385ff08d21aea061c5d51d9a3c940e980c30a4e09b40fb41118baa005c0e983830a4e0ff429e8d910d75030e2ea8f2503a60e0c29381770ac501de2ea8ecd1e4a074c293826d0aae062a01cc0450072015c03b80c30222014c0618057001227c41a8811b1d9d044603b8039178e28e4061812d17c604447ec83ed001a2f7c545800f0d9a025c58240538382005c0298e1d03820eac21d8f1b1f4100e60938039025a2f8a093c077024e28e401c850d00ae3b3c35c8351023604445f58f4109a60b6c82b412780ae0b4c833411b806602ac08bc1b71cae04ea055c033015604360de828e815702ac09f402d82fe18ec1b6821105920b1c27f85610059015e02b804515ad039674c851081c30b2c09c40a387e2094c0514057821a015a051cd1d046a17243488d9f1d35015e5f380a300ae009c0228126814701dc51c8be301462f7c1f78253008a009c02b800f00123b3c07080e5035a041c63090c50c62143c7ef40e187de094c62d8e3508b238c42b48633092a0a2c143843f1f6e109c43380e0821b19ec02b40a397ce015c0868027008a045c00780a3024a2c1426a84db012e2f8408d8be88147094c71886ef050a0a2c31b8b0501462fa2096c00d089a2a2a093c1c101ca3b3a08bc1c11e860e5474c81a504fa0c2c74385410a4d043601383c900ae003c00686070d9a29fa072c3950bd5032e1ad835d124a34641dd8f01012e0e4c5be83d880af015c5c4408980f6020679281d3071206c4722407b83a6129c0984057807201ec7678ecd004e011479282c504fa0c240e980570d7101ee03b824d1ad501de0138ba880af00bc7df4051812e2b7a01cc02701862ea2013c1410072032c02b8051004e0bac08681c11c3a)))) (q (q (ReplayFast.packedGroup 6 0xe413c806e818b099c0c14039818a03e404c801109be13648018fff00de02445ca8ac7084a00e40e18b9307c23f9a07cc21316c902d600a8b60814f041c10c803e80df084c04c8b67013208bc008900309be01bc59480a7027604f411d81551b8e07f47f840a7802205bc36c406f8132090404a806f0022099c67b8fb4809702640088ed902d6099c09f84df2006136478c804b069239c435280f91c9501be26c806f032a02d40ab80a70132136404a8bed1fa227aa05ac0990022400c04a813b027a08ec0aa8dc703fa02d2053c0990202029a0cac099002233dc4b7816f0329029e0fc89b880df026400884d900de029c123815702de0912123c099002204ec09e8195835a08ec0ca8154848b040450781f983f22842080c095013204040fc80071645029e04c8011200602541af835b014e383c04a80991f69090604c8b8a842708bc004853080f704fc0d68212804301ec010423f9a423ca46a741958376076c61c819481df416c29080ef027d08e614681e68163176c291824080a30cf41a1825f1f85002e6c680b10886002c203906706b6025c22582392072014211cc35b0b5e08e2058ca6f012e40e4058844300a102c679a800b0b5e101c1ae8397090202c411cc02704722d92110cd8d091a0c72065cb6500122e22005d0670196002c203809906b63634110808304730eec26c8ca306ea25bc26f8e511ffe15c2110c40706b6002c26580b08197002c1108b728017102411c90671b1a025c065800b009302cc4b7816f19460122005c2210472032c5459067012e002a065c40706b60da41b583ad20ce025c4bf8331086a032c25784ab0cfd08e683380971f6508ce6d78a8a84632b041278b5c844302241108443176d08862048ae5080e08840968d831b1108860138b510636003c6098e531625032e20382fd0195086631081ba842f00245ae4045809e2d92004c009008901060048040842b00242fb4139801204e2069c00901a5084e0048c2a8413002410440c980120322108c0091ed5083e0048dfa82cb00240b2420b801234e2103c0091b2908160048e1081bf002406f414580120512101c0090b7508060048e0c83f7002466441f9801237da0fbc009187507d6004861083e7002472141ef8012369a0f5c0090b6907a60048d6a83cf002471841e380121bc20efc0091ff10766004871c83a3002471a41cf801233a20e4c00918a1071e0048c52838b002465f41c3801235ba0dfc00918b506ee0048c348373002469541b7801214620d8c0090a3506ae00485b2832f00240cb4195801206520ccc009189504ce0048198822f002463340f584aa04ca055c0090ddd00e607a8d84805b15b40164033806600e408b8dab0155069e0048e2a83370e7c5b6418f858e0b147e0418b835a01520c1c4d920063ffc8168573196a39f20b9d00305323a7c1a44171a006025414f8f5503c609220b3c13d029f0544121414d853239620a3c0091bb503366d880cd0532115a0a0c009186104960e08bc48237002470b8de2821f3154084c00919cd040e00484d281eb002437540e38012051a04fcd7b041e16a2040c099016613646d88267013e0a6412385730aea0bc42ef83d6804302047668f251c8a0e240e980211781028e11b827c80b7400c0b78cf712de099407540558012183201ac0970812419c492800308020644264803507020d641e18055039e016c09b80e319622c0a02dc097124a10040c8838106b2419c26e805b0282102409e8de5014638bc07a40e384fa0cfc6e44055827e04ec74c805502ce14e2070c13b072a02ee0a781a48147025c05d83de80e70ccc19280728117009c071408785ee035c012405fa00613640b981c480a7400c01282f70425012e09e813f03a209d2004c18b00120422012c2f701c23c847438eaa801304940c5808b0382069c004814d0049004e08d8b56801300940048bf7031e021c025812502e2154c009810f012a017a009c08702e2040c2a9804b1586004c092867b1c3a07040298b790146066c5af40a3824a009405182d1000a0fa453a4171811609bc0c18170834f07cc70f405f85d6413c2ac805f052a424410a852c82e3012c09280130cf6014c0e0817083370bac827813b1e42017c392418385d63522025c0870095040e0098b6280972d94025810309ba00940478c3f0305012e092808f09ba042404582630d66136417b81c1033e0a9c09f40138336013c5b2819b011e0494025838506fe004c0c883890022098c26e818f033f0bdc02e80d703e23c820cdc18b09ba063c0c5819b0026049482a81670336062c26c8013024a0bdc0e083cd02e1066e043812500960e141bf80130322064e0088b648323025c2cc4013804a00245b2801301161af2009c4dd002503860fa8f2080271364092804b06fe00940098fe520aa114470e8f431a420c2c1ad827506ea0a94726404b81c204940c581911686012c0c74191825e022c0c7c4611711062e0438b6481c3021c5fb40d981a203646ec82c701c105c60928e99027e1364839817104f90616185852b0a4e13747304183800a2a7a0bdc2bd1a010536003800514c904960438b6509ba0492043c009004b009401380871d9d00965b2814d011600940e0896f13e1009601284dd042d040e33d808a816f07047318e9a810f0094137808720720534054c08b16c9) (q (ReplayFast.packedGroup 6 0x5c03d801d03be2f9c011802d00f6007400a8095017a00040338b6b194602b4058803307c20d7400389f700960122019c09516d601ec01f801719ea092c67b8f16804700fc00b807b003a077c1468425002a008c0e281c3039216541f0824b006615d4604402d805a01ec05e8015002e0f2404a8b73002200fc00e81df1822328c0588050803b00545f48017079201ec05e801d0136137c0224015812a005c00a8b610a6e005c01f83c900f610940ef8211038a069c6af811c805b008c00b8015005a2f2c01c803f00f639fc29b402d802e00e4011803f00f6137c0818c77007a302c212828d041e02bc016403d8072005c01f83c90022015c26f803d00f639fc7d2405780ae008c01c8017007e01ec5c88e7f0501015e011803900ae024c00b83c9002200fc16c802d0b1600fc07d8032812702640498b8e8133005c1e4801100f600f478b4093802e0f24008803f00f60b64003814702de27da02bc017079200e40088e1d002e0f24008803f00f62e248558007049633dc4f84039812a2d92019c13f027a06b40d0402d807e081c03d402381d2005a00fc07b012a1364061801f00ae360c1f0836d012a136401f801700f62cd40118b6f04a233d401c402380ae025426c803f00f6007426b8d0d16e208c4108401f803e015c00b83c900f602f4016811f1dd215b4011803301e1007e04a84d9007e005c1e4807b017a2dcc26b801f1e6e2dc202bc4d9012a02d400bc07b001e029c02b801681230b5c099404b80f602f40254017802e00fe00e8ba8802f024c03d801715822af40f48ac71c3a137c56e8ae3203e084404c8ae4802f00fc00b8b350002368c5ab82d700f602447bd8b6d09b6081c5b84017807e005c0f48b42802f2d0c0008da300f6137c5ca828d03ce2e4c0cc82d106ca005c1ea8f02807f2d0c0f4803f01a62d9403d8b43007a137c0708bc9179e407c06d8bd10133092c04c40e189be01ec00580e1180a08e460140e189be002c26c84dd007a024c00e80e1035a036c1258253027a30240d08bfa81a700fc03d8b57170a002c5c984df1b1e079a01fc07b01a6092c129803f16ae2ce4047ccf70d8100fe03d803f09ba2d0c01e84df09b204fc09e8099206206b40ab808f180a301c2428c00811f023c4d28a3d1fea290201fcb3516d62dbc09f9031035a289c083862506f600fc1f086230aee1bec2e481b081a70d2c049807b0002034c0718b3516d603dc26d8b6d09ae2da42a5867b1fae289c003810706f627742ae839110c903de03d821116e1038e5a1803d09be036e03d81c9051a3e92069c07b16ae031626f82111729015e00e8056814f029c04a8b668163008c22d40a789be004400e8bab00f62fcc108824b19ee3e9a050ce2102110256007807a811f0dec053407b80f62c14047809516862d9422f80e315ad0256086807b812a2e2400e807b1751025e0f98ba8812b2c1404b80950162137406280a117ea181c16d8f41076503165828097012a004404780c508c606ec325845f15ae0b6c63e867b147103165f580b18002025c0088da309ba023c26f867b013202b419f816d19460a5c07b860b02aa05246e240ad85ee042a04cc001027e04f4111816d021502565e38015160a025c5ef407b80f62c12048c6150d2606e203dc09703d2004201ec0010079016e0f48af48097012c02d4075825e020a037c2510405019e00e800b09c6026a02dce8b12de05bc06d4051803a026a025ccf702de063c64d401d883a003c00e8b648073135c5b8401d803a0264000801105ee400c03a834905ca0a640f88e6b048604dc0d1401d81f2137c0568095163e026407c80112006012c00e823b04be059a00ec01d03b600e404c80f9002204fc0d68140803b012c00e80ad01fa00e404c80f9002202540008051047633dc09f813d1e3206b464c806b151602ac30a871713ad014604c80112006059c12f80510485012e00e804b015a03e404a829900ce016c6a982430496034c587405b815a025404c80f90022136400e804b00b60a641a0806f09be400c07e8fff007208bc0ed81ff0abe06fc0fb86bf05ba2cc45968b2f15722cac6c2854b0b2e050c2be896080b703e41a0801d009603f404c801109b2084c03d8bf700b6354c09b8e6504c22f1202dc09901f2004404a80ad01fa007477e81fd1516016c4e7407b80ce32cc07c406781f200e404c801105a208f403d404b81fa03e404c801109be400c04a80010096099c76c80c5067a053467b813f1dda03fc1938c9900ce01ce0898a8a803b026407c8011020200740a6804a803b02540568b0f01fa026407c8011200602440a7824b0476097c0b380d30276055403980b10039034e05680fd01f2136404a815701a62c220b3c275069204ec10d8154829f03e4080809902ce0042080c0990022400c11e82e71f8502b6056806f020210940378091037e1afc5f38d8515ad04062c280f8815b03e404c801109be136480180fd1ffe00e4037804b04ce3f9c14c8cb5027e0f840ec81ad066a1a0c63b80ac81fb03e404c801100de005404a810104ce33dc07e83f6820301bc00a809515fe03e426f806f002a2f3c037842501f2026400a84d9012206ec0df81c318721afc38c8ecb07a21174080823d029e0fbc08e414f95aa2b4c56886e90afd040601c809901f2004409f813d035a065c168814e8073) (ReplayFast.packedGroup 6 0x48c17d8018805f00a405f8020803336440694003805e00a4001802101e6025405e83fb09c200d400c837f0aaa0d6402683b505ce0ad402440358052000c01784e1004203cc04a80bd07a6034c75d804d069204ec1bf83af01de026c10e84ad0a8d00be0148079004300a40028003004e2d740108a2700c22d5a001c4dd005e00ec26c802909ba137c00280350006021c03240298052017c03384dd005d019e086802880bb05bc792800319ee3a2c02e80a302de019202fcba9005201560df81bb189230e400281b9171100ee0078ba8805f01ec02f402981122d9426f808300f600a426e8f7c8053020c03d80b309b21374047834503da00bc0148157016a0544353906b031a08ac12582691b4214a42938371002e10141bb820d00d2353c1f0803b014a26942448055146d00ee01d805501422cfa02accef169e2d3437a8b46807702b467789da805f00ec112807d0a52026478a4029810601ec059808f03da2efc0188155068e0d1426e84d900d600bc054802900da3e747d584a5073a0edc10683f9099e40dc294806701da06b41f080f1049601544f840ad800a27bc59f834f13c101565f08c2700aa2cfa054c3c106de13241da8534814b269420d8a3c811f1374041807b09b2037c06a80e10496036c6d0834904b62d0c074806903163992032c13b1d1204f40af815500c6019407e404b801e08bc0058003011e04ec09e8e89017a057c793815500ca012a047c00f010f05bc0b5816d081202f478781511d1a04840254085822a0c34742405b8016137c204805b0179018e0f681fd0691003e0428b4303d2003a02dc16f000633dc0638d8700c5003e002800f010a2ce402d80870496023a043c005001e031402d4085801e08bc03a4071802e291a007c00f16c901860058409017a2dbc0f78ac107c23baa01cc0170071003e007805b845e01845798083000a016a030c00515ea009c578802b02222c4a02ec4d902de10240e54053966a013c59f4045800a2e140168b608087001410b8b80807f001459c403d800a2e3a018d06f02510016002803f1d9d009622e81ea802b0a64024400596ca02a417b8005194640d400a803101ae009405d813a804b00fc5fb8b65000a02a481a80150062328c05682f70cf6009426c8043037a0674039805d02aa04dc02285750ae63c3c038804b095e0cb438a8221010900560548b65000a328c01f804305ee00540b78e8b0276000c075819d00ba0552018c02501522d940028ca309b2010c17b803d037a0d240f8803100ba055409b8f3d008b393c72a8070807b00c45b280a905ee0014651813f04e60d240f8804300ba069419380d8806300fc039402581522d940028ca317ee136401f804305ee07046d180b720aa173c012808712de177c13a8687064e039200fc06720c2015a002cbf701522d9426c803f000a014c0588da2800b00c40228a8b030e00c4545801f09da2a2c0548b65000a00f4745822c807b02a45b2806119ee00f2030cb6501520bdc0018061069209d4060406180862d9419f827d05320b94024403d81522d9426f8a8b008a010c0688060800b2a2c02280a916ca1364021803d19ee137c0688004807b007c0528463008a11b45b280a905ee13645fb855f008607445758ae915ce172c2a5899e803f01145fb8b6509b2010c01e84df003e01845498aa315362a0452c82151531018626c8005800a28044f389c31406282410a8a0a803f2d9405482f701c2007a02ec297054a0d22018c00300622d9401f8043015205bc09d806100b901160548b65007e011467b8162808b000c0548b65008a05b4060ce99057a06740aa4045849602a45b28045008609f419e81bd1d160404021803f018202a4072c0d900e503060958915095e0142058c04316ca02a417b81c1016e03942e74061808602a45b28171002a00fc67b8e8b0145017611b80ea808b09ec14c82e51b41010e0548b65194a0054030810316ca02a401f80c11ef20bdc26e84df1ace017409e813f008a02c407881f102ae054407382cf008606245038a03140a2824505854b0235040e5b280a919ee01860548b6504ca0bdc138826b00c20d22060c0a90182368a030cb6503e2092c0548061026e0554080c28503922ea2030cb6503e20694055869305a20402021c5731e7a010c2eb808509a2180403040c181522d9426c82f703821acc26e85cf02063a640438228810b0e4404283710181040e0548b6503821acc0928e99033d040611a8ba881ff043c669400180020a4a07ec00102f5036600080d881f700040bb40cd8002033207cc00106a503de000814a81e7000407940f180020412076c0011ead03a6000815c81c7000428240e1800210c206fc00103b9036e00082b28033000400c40d5800205a2069c001211103460008dcc8187000421b40bd8002249205cc001089d02d60008ffc8163000424540af800235b2053c0011f01026e0008e5c8133000417a4095800236da049c00101d901ee0008cb080e3000406a406780020f6a02bc00107b9014600083de80970004068404980020922022c00118c500fe00086cc807b01c4059403982b202e2019c0df001100b6117800880470004778401f8002413a00ec2050011005e0008c3e80070004001401599c6000600f8be1012a005c01f83c900f602f400e857b0002004409c4001807e))) (q (ReplayFast.packedGroup 6 0x2454b400b801a0052000c003002a000427d4003800a0054013800f167200040098005002a009c0da800f00062e14005804f172603fc5634003801e004c0028a2b002e000c26a81e31719003e00a8013001e0064015801b004500260c08008803700640108014803301dc00a4017802a009c0008b49000200f400b8013000228fa00bc015005600046038175001100560078b648027372c01c800f89ba000e00184d90002001400a8b8f1722004c5ab85af004e2ce40078b951dce009462a804300320a1444c800d084629ec028801708ba06d425080308033003c00a800516ae009c59c80130b5e2e540128043172206ec6488001171e3b9c62a85ed1b423d4c168824b006206ac22e85cb1a9e2e4c1f0800b008a04d428981ce802b000c00a8b6d004e00245a5802b181a0b6408b904c802b000400a803716ca009c5a1800d037603e461c8378802b2d940138001000a0732007c4d70007001400a822f0196003c0058be117ce003c00a80030882092c26f80bd07c208045f44003802a00a40178015005200b40008c0116d62d2400f8a3f03763dec61c866d00050056000800f0016001400a8b81210a2e3c5c88b8d1726042462a86dd00322d5c26f8083172a165c08d84e702ae0d7c09d84c106b100660028027009e2ce43218ac6802b0004007800b002a2ebc601801916d6009c0378b488033000400a8baf03d2020a00ac01500862bf4007800b002a010c00c8b431ed22dbc0158c108033010c005834b2156006c0278053190a2dba00acba915fa020a007c01d17522f9400c800f005200cc54580b301ba400c21c82d11b32368400a825f053e0d2405c842d00e500ce00b800e805f038c5a1400f80520074000800f175e2e945188bb1200a2eb2007c019005200040178bcb17f23004520837b01c603245a5800f13f100be5e38a39005200045f1900517c1006600e8018805300145c4401d800a2e240008be3003a005c017802917c900be0dd8c39055628f2014c1090dee005c51c854b036606dc1bd8bc6804b08bc0028025172900765f28005171206ec61c8a8b03c20242007d003000200140b78cf702e2079413280b8800741c4239820a8003003c00e84dd0006137c000802f019a10a40e98ecd067a2e8c11f8028806300141908b96805f003c00e801f802e02ca00ec00f003a000c7a98d990002001414c82f106020c141a2827e803b003c26c800f003a0d141838184803b092c007800309be00740668b43003e055c050401f805e000c00080050102097403184df00162efc6a9801f0692100c690852b0a4e156c1c7402f80060004002808104ba018c26f80cd195e3bbc0eb8bbf1aa6089c00f80311a4200ca00ec00309be0004002823f003a32bc01780b31dde075c0f68341044e2efc01880338a4a01b40238f9c805f0014657800320063aec00a83251aa500760008003047e007426e80299cca416c293401d89ba0004001823f1cca399c29583470ab602641c784090505006600280ca801f0014001822f0195000e00080050032010c001802716e60adc5ab40038032010c0018001000a00745ab8b39170a003c01284d7172900960df8c49000a0e9462e400f801e00145c6815b0142092c128824f17262b1c20581651ca615d44f18093014d007600e80190086000401781bf005200cc5b982d92156071c1188b6f1a26102c01240338222304c019812c805f007400c8001005e2cd40888b50805f0064021800f1ca60004002802f006a05d4096815b074a07d201ac1af00862dcc16c8161189e08c42058b6e805f00640218001004600bc5b9801714e6126426d8b6c805f0004088800d00e22a5a00ec4d70039008e5138111148d007600e8019008600040118029966a2d446fc8b4e8047000400c804300462dcc0ba8a268047006402180010042291c6fc8a44804306bc0a280aa803b006400084d5000a02ac30a8017074a04cc00e819b14e50066041800517122ea40008d308007002c001812f0032010c5b2804f0036080c5b2401980ea000e001808300062ea400c84d909ba012c0b140198006000400c800f167a3bf402d40198006002c02e8b4280072d94021800b0002009c0278b51007e006c8554001800600040418019007e007459a401980060004041817c8003000c00084df02fd0006014800b0812000c00c80210002008c1a380d502fa00a4005840900060064010800100460d1c06a822f0696001401a40238052000c117834b000a008c01780359672010459a402f82fa008e014800b0812000c00c802100020af4125802305a206a41a3800509b202cc0aa801703b6075c13f85c900d2015c1f081f7005e00145c9402f800a08240fb90c5158d008605782e10bba036c18382a90b82149c2c788d8800300a400584090006006414183491b323d4c14280210846164408c800109b202cc7aa81531686005c0178035098e12ac07d806d07c201fc204800b013a00ec12a8209000a03d4554403b95b607ec5714035805e0d5c05e402f89923dc2010c0290016014407b806906fe156c292400180521024005800305063d4c6cc801906920be404f8001043e0644264837f0ab614a4292822300d216e402880cf00420d9c27f402189c202341194019867a0cfc03d81791dca0a0c000400380520be420480bd010a0fec010802f0006) (q (ReplayFast.packedGroup 2 0x3d040e8800715ae42b4582400380060016013800502622e22001c001000a2e245b2801102de04f409d824b035a025c0008b650022049c5f2816f027606b40028b89000601645454003800200440ea816f000605c47458fa900c605cc0aa4003800200441328cf680030004001801501160064002800b14f6) (ReplayFast.packedGroup 1 0x40028193004e2d94000805517be2ea426f80c317d22f9c00180dd00f6025456b827507de04f426c824b04022f82001c00101862f9c00189f117be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23297 : (runProg 6 (evenMask 217) (s23297,get4 s23297 0) p23297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h37 h50 h51 h57 h66 h77 h99 h101 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6569 u35 35) u37 37) u99 99) u101 101)
  have u80 := (R (R (R (R Z6570 u35 35) u37 37) u99 99) u101 101)
  have u64 := (R (R (R (R Z6571 u35 35) u37 37) u99 99) u101 101)
  have u128 := (R (R (R (R Z6572 u35 35) u37 37) u99 99) u101 101)
  have u13 := (R (R (R (R (R Z7453 u35 35) u37 37) u77 77) u99 99) u101 101)
  have good : Claims4 f s23297 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1194,(R (R Z6856 u37 37) u101 101),Z1194,Z1194⟩,⟨Z2167,(R (R Z7787 u35 35) u99 99),Z2167,Z2167⟩,Z3253⟩,⟨⟨Z386,Z5188,Z386,Z386⟩,⟨Z1358,(R (R Z7120 u37 37) u101 101),Z1358,Z1358⟩,(R u112 Z2376 112),Z3522⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5402,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1547 96),Z7355,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2682 49),Z3826⟩,⟨⟨Z1034,Z5817,Z1034,Z1034⟩,⟨Z1963,(R (R Z7634 u35 35) u99 99),Z1963,Z1963⟩,(R (R Z3023 u51 51) u57 57),Z4824⟩⟩,⟨⟨⟨Z186,Z5067,Z186,Z186⟩,⟨(R u96 Z1236 96),(R (R Z6923 u35 35) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2188,(R (R Z7814 u37 37) u101 101),Z2188,Z2188⟩,Z3375⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5234,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1401,(R (R Z7149 u37 37) u101 101),Z1401,Z1401⟩,(R u48 Z2411 48),Z3615⟩,⟨⟨Z767,Z5525,Z767,Z767⟩,⟨(R u32 Z1582 32),(R (R Z7376 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2776,Z3866⟩,⟨⟨Z1082,Z5871,Z1082,Z1082⟩,⟨(R (R Z2029 u99 99) u101 101),Z7669,(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,Z3092,Z4893⟩⟩,⟨⟨⟨Z281,Z5109,Z281,Z281⟩,⟨(R Z1301 u81 81),(R (R Z7005 u35 35) u99 99),(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R u48 Z2249 48),Z3434⟩,⟨⟨Z519,Z5299,Z519,Z519⟩,⟨(R u96 Z1445 96),(R (R Z7218 u35 35) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2465 48),Z3704⟩,⟨⟨Z936,Z5576,Z936,Z936⟩,⟨(R u96 Z1645 96),Z7525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u115 Z2820 115),Z3886⟩,⟨⟨Z1128,Z6751,Z1128,Z1128⟩,⟨(R u112 Z2073 112),(R (R Z7709 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3153 u117 117) u121 121),Z4930⟩⟩,⟨⟨⟨Z328,Z5156,Z328,Z328⟩,⟨Z1339,Z7050,Z1339,Z1339⟩,(R u13 Z2308 13),Z3467⟩,⟨⟨(R Z590 u16 16),Z5359,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1499,(R (R Z7262 u35 35) u99 99),Z1499,Z1499⟩,(R u115 (R Z2626 u99 99) 115),Z3763⟩,⟨⟨Z999,Z5702,Z999,Z999⟩,⟨Z1830,(R (R Z7588 u35 35) u99 99),Z1830,Z1830⟩,(R Z2890 u128 128),Z4762⟩,⟨⟨Z1164,Z6819,Z1164,Z1164⟩,⟨Z2136,(R (R (R (R Z7770 u35 35) u37 37) u99 99) u101 101),Z2136,Z2136⟩,(R Z3205 u128 128),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5043,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1200,(R (R Z6860 u37 37) u101 101),Z1200,Z1200⟩,⟨Z2171,(R (R Z7791 u35 35) u99 99),Z2171,Z2171⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z403 u80 80),Z5196,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1374,Z7134,Z1374,Z1374⟩,(R u112 Z2386 112),Z3553⟩,⟨⟨(R u13 Z678 13),Z5413,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1557 96),(R (R Z7364 u35 35) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u49 Z2694 49),Z3831⟩,⟨⟨Z1039,Z5833,Z1039,Z1039⟩,⟨Z1969,(R (R (R (R Z7652 u35 35) u37 37) u99 99) u101 101),Z1969,Z1969⟩,(R u115 Z3033 115),Z4860⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5074,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),(R (R Z6963 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2219,Z7829,Z2219,Z2219⟩,Z3395⟩,⟨⟨Z491,Z5254,Z491,Z491⟩,⟨Z1408,Z7155,Z1408,Z1408⟩,(R u112 Z2431 112),Z3632⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5547,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u96 Z1602 96),Z7381,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2783 u114 114) u117 117),Z3873⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6725,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2039 48),(R (R (R (R Z7697 u35 35) u37 37) u99 99) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3101 u128 128),Z4907⟩⟩,⟨⟨⟨Z289,Z5124,Z289,Z289⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z7012 u37 37) u101 101),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u112 Z2269 112),Z3441⟩,⟨⟨(R u3 Z532 3),Z5309,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1452 96),(R (R Z7239 u35 35) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2474 112),Z3710⟩,⟨⟨(R u3 Z953 3),Z5586,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7534 u35 35) u99 99),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2840,Z4739⟩,⟨⟨Z1133,Z6766,Z1133,Z1133⟩,⟨Z2083,(R (R Z7736 u35 35) u99 99),Z2083,Z2083⟩,Z3158,Z4936⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5165,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1343,Z7064,Z1343,Z1343⟩,(R (R Z2343 u77 77) u101 101),Z3493⟩,⟨⟨Z599,Z5375,Z599,Z599⟩,⟨Z1507,(R (R Z7267 u37 37) u101 101),Z1507,Z1507⟩,(R (R Z2650 u50 50) u51 51),Z3769⟩,⟨⟨Z1015,Z5746,Z1015,Z1015⟩,⟨Z1857,(R (R Z7599 u35 35) u99 99),Z1857,Z1857⟩,(R (R Z2970 u50 50) u57 57),Z4774⟩,⟨⟨Z1177,(R (R Z6839 u35 35) u99 99),Z1177,Z1177⟩,⟨Z2143,(R (R (R (R Z7774 u35 35) u37 37) u99 99) u101 101),Z2143,Z2143⟩,(R Z3210 u128 128),Z4994⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5052,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨(R u32 Z1210 32),Z6866,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2178,(R (R Z7795 u35 35) u99 99),Z2178,Z2178⟩,Z3322⟩,⟨⟨(R u65 Z440 65),Z5202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,(R (R Z7141 u35 35) u99 99),Z1385,Z1385⟩,(R u112 Z2390 112),Z3560⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5429,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u96 Z1561 96),(R (R Z7368 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2744,Z3848⟩,⟨⟨Z1044,Z5842,Z1044,Z1044⟩,⟨(R Z1973 u101 101),(R (R Z7656 u35 35) u99 99),(R Z1973 u101 101),(R Z1973 u101 101)⟩,(R u115 Z3045 115),Z4866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5081,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6983 u35 35) u99 99),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R Z2236 u99 99),Z3415⟩,⟨⟨Z504,Z5271,Z504,Z504⟩,⟨Z1412,(R (R Z7179 u35 35) u99 99),Z1412,Z1412⟩,(R u112 Z2435 112),Z3660⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5564,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1606 96),Z7396,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2796,Z3877⟩,⟨⟨Z1102,Z6738,Z1102,Z1102⟩,⟨(R u48 Z2050 48),(R (R Z7701 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3121,Z4915⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5134,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1316,Z7039,Z1316,Z1316⟩,(R u112 Z2279 112),Z3449⟩,⟨⟨(R Z559 u67 67),Z5331,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1466,Z7251,Z1466,Z1466⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3716⟩,⟨⟨(R u115 Z971 115),Z5683,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7538 u35 35) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2866 u64 64),Z4745⟩,⟨⟨Z1139,Z6773,Z1139,Z1139⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7740 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3182 u64 64),Z4946⟩⟩,⟨⟨⟨Z353,Z5172,Z353,Z353⟩,⟨Z1350,Z7091,Z1350,Z1350⟩,(R u48 Z2351 48),Z3500⟩,⟨⟨(R Z612 u80 80),Z5390,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1516 u77 77),(R (R Z7311 u35 35) u99 99),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u115 Z2661 115),Z3793⟩,⟨⟨Z1019,Z5768,Z1019,Z1019⟩,⟨(R Z1867 u99 99),(R (R Z7603 u35 35) u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R (R Z2993 u114 114) u121 121),Z4789⟩,⟨⟨Z1185,(R (R (R (R Z6848 u35 35) u37 37) u99 99) u101 101),Z1185,Z1185⟩,⟨Z2156,(R (R Z7779 u35 35) u99 99),Z2156,Z2156⟩,(R Z3234 u64 64),Z5000⟩⟩⟩,⟨⟨⟨⟨Z159,Z5060,Z159,Z159⟩,⟨(R u32 Z1221 32),Z6894,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2184,(R (R Z7806 u37 37) u101 101),Z2184,Z2184⟩,Z3337⟩,⟨⟨(R u65 Z452 65),Z5223,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R (R Z7145 u37 37) u101 101),Z1397,Z1397⟩,(R u48 Z2407 48),Z3575⟩,⟨⟨(R Z723 u80 80),Z5488,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u32 Z1578 32),(R (R Z7372 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2757 u50 50),Z3855⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5852,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2013,(R (R Z7660 u37 37) u101 101),Z2013,Z2013⟩,Z3061,Z4885⟩⟩,⟨⟨⟨Z261,Z5096,Z261,Z261⟩,⟨Z1281,(R (R (R (R Z7001 u35 35) u37 37) u99 99) u101 101),Z1281,Z1281⟩,Z2242,Z3427⟩,⟨⟨(R Z510 u66 66),Z5291,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1430 32),Z7187,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2456 48),Z3697⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5570,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),(R (R Z7503 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2809 u51 51),Z3881⟩,⟨⟨Z1124,Z6744,Z1124,Z1124⟩,⟨(R u112 Z2065 112),(R (R Z7705 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3135,Z4921⟩⟩,⟨⟨⟨Z308,Z5150,Z308,Z308⟩,⟨Z1335,(R (R Z7045 u37 37) u101 101),Z1335,Z1335⟩,(R u112 Z2286 112),Z3458⟩,⟨⟨(R Z564 u67 67),Z5339,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1484,(R (R Z7258 u35 35) u99 99),Z1484,Z1484⟩,(R u115 (R u113 Z2605 113) 115),Z3759⟩,⟨⟨Z992,Z5689,Z992,Z992⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7570 u37 37) u101 101),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2879,Z4754⟩,⟨⟨Z1145,Z6796,Z1145,Z1145⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7747 u37 37) u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3191,Z4960⟩⟩,⟨⟨⟨(R Z379 u16 16),Z5177,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1354,Z7103,Z1354,Z1354⟩,(R u48 Z2362 48),Z3515⟩,⟨⟨(R u13 Z622 13),Z5396,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1533 32),(R (R Z7344 u35 35) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2672,Z3813⟩,⟨⟨Z1028,Z5777,Z1028,Z1028⟩,⟨Z1936,(R (R Z7609 u37 37) u101 101),Z1936,Z1936⟩,(R Z2998 u114 114),Z4797⟩,⟨⟨Z1189,(R (R Z6852 u35 35) u99 99),Z1189,Z1189⟩,⟨Z2162,(R (R Z7783 u35 35) u99 99),Z2162,Z2162⟩,Z3249,Z5017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5035,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1196,(R (R Z6857 u37 37) u101 101),Z1196,Z1196⟩,⟨Z2168,(R (R Z7788 u35 35) u99 99),Z2168,Z2168⟩,Z3257⟩,⟨⟨Z391,Z5189,Z391,Z391⟩,⟨Z1359,(R (R Z7128 u35 35) u99 99),Z1359,Z1359⟩,(R u112 Z2377 112),Z3524⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5404,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1548 96),Z7359,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u49 Z2686 49),Z3827⟩,⟨⟨Z1035,Z5819,Z1035,Z1035⟩,⟨Z1966,(R (R Z7635 u37 37) u101 101),Z1966,Z1966⟩,(R (R Z3025 u51 51) u57 57),Z4839⟩⟩,⟨⟨⟨Z187,Z5069,Z187,Z187⟩,⟨(R u96 Z1238 96),(R (R Z6924 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R (R Z7816 u37 37) u101 101),Z2189,Z2189⟩,Z3378⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5248,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1402,(R (R Z7150 u37 37) u101 101),Z1402,Z1402⟩,(R u112 Z2428 112),Z3616⟩,⟨⟨Z769,Z5528,Z769,Z769⟩,⟨(R u96 Z1599 96),Z7377,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2780,Z3868⟩,⟨⟨(R Z1089 u81 81),Z6715,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2030,Z7672,Z2030,Z2030⟩,Z3093,Z4899⟩⟩,⟨⟨⟨Z282,Z5111,Z282,Z282⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z7006 u35 35) u99 99),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2253 48),Z3436⟩,⟨⟨Z522,Z5301,Z522,Z522⟩,⟨(R u96 Z1446 96),(R (R Z7219 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3706⟩,⟨⟨Z941,Z5582,Z941,Z941⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7531 u35 35) u37 37) u99 99) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u115 Z2830 115),Z4733⟩,⟨⟨Z1129,(R (R Z6756 u37 37) u101 101),Z1129,Z1129⟩,⟨(R u112 Z2074 112),(R (R Z7711 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3155 u117 117),Z4931⟩⟩,⟨⟨⟨Z329,Z5158,Z329,Z329⟩,⟨Z1340,Z7058,Z1340,Z1340⟩,(R u13 Z2314 13),Z3488⟩,⟨⟨(R Z591 u16 16),Z5361,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1501,(R (R Z7263 u35 35) u99 99),Z1501,Z1501⟩,Z2628,Z3764⟩,⟨⟨Z1002,Z5703,Z1002,Z1002⟩,⟨Z1834,(R (R Z7589 u37 37) u101 101),Z1834,Z1834⟩,(R Z2891 u128 128),Z4764⟩,⟨⟨Z1167,(R (R Z6820 u35 35) u99 99),Z1167,Z1167⟩,⟨Z2138,(R (R (R (R Z7771 u35 35) u37 37) u99 99) u101 101),Z2138,Z2138⟩,(R Z3206 u128 128),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5045,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1201,(R (R Z6861 u37 37) u101 101),Z1201,Z1201⟩,⟨Z2172,(R (R Z7792 u35 35) u99 99),Z2172,Z2172⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z404 u80 80),Z5198,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1375,(R (R (R (R Z7137 u35 35) u37 37) u99 99) u101 101),Z1375,Z1375⟩,(R u112 Z2387 112),Z3555⟩,⟨⟨Z688,Z5414,Z688,Z688⟩,⟨(R u96 Z1558 96),(R (R Z7365 u35 35) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2699 49),Z3832⟩,⟨⟨Z1040,Z5837,Z1040,Z1040⟩,⟨Z1970,(R (R Z7653 u35 35) u99 99),Z1970,Z1970⟩,(R u115 Z3034 115),Z4861⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5076,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z6973 u35 35) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2227,Z3397⟩,⟨⟨Z492,Z5256,Z492,Z492⟩,⟨Z1409,Z7157,Z1409,Z1409⟩,(R u112 Z2432 112),Z3639⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5549,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u96 Z1603 96),Z7387,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2785 u114 114) u117 117),Z3874⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6734,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2041 48),(R (R Z7698 u35 35) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3103 u128 128),Z4909⟩⟩,⟨⟨⟨Z293,Z5128,Z293,Z293⟩,⟨Z1307,(R (R Z7013 u37 37) u101 101),Z1307,Z1307⟩,(R u112 Z2273 112),Z3445⟩,⟨⟨(R Z535 u9 9),Z5312,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1456 96),Z7247,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2477 112),Z3712⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5666,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1712,(R (R Z7535 u35 35) u99 99),Z1712,Z1712⟩,Z2841,Z4741⟩,⟨⟨Z1134,Z6769,Z1134,Z1134⟩,⟨Z2084,(R (R Z7737 u35 35) u99 99),Z2084,Z2084⟩,Z3163,Z4938⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5166,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1347,Z7065,Z1347,Z1347⟩,(R (R Z2345 u77 77) u101 101),Z3495⟩,⟨⟨Z600,Z5376,Z600,Z600⟩,⟨Z1510,(R (R Z7268 u37 37) u101 101),Z1510,Z1510⟩,(R (R Z2651 u50 50) u51 51),Z3771⟩,⟨⟨Z1016,Z5764,Z1016,Z1016⟩,⟨Z1859,(R (R Z7600 u35 35) u99 99),Z1859,Z1859⟩,(R (R Z2971 u50 50) u57 57),Z4777⟩,⟨⟨Z1178,Z6841,Z1178,Z1178⟩,⟨Z2144,(R (R (R (R Z7775 u35 35) u37 37) u99 99) u101 101),Z2144,Z2144⟩,Z3211,Z4995⟩⟩⟩,⟨⟨⟨⟨Z141,Z5053,Z141,Z141⟩,⟨(R u32 Z1215 32),Z6867,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2179,(R (R Z7796 u35 35) u99 99),Z2179,Z2179⟩,Z3326⟩,⟨⟨(R u65 Z441 65),Z5204,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z7142 u35 35) u99 99),Z1388,Z1388⟩,Z2401,Z3561⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5452,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1570,(R (R Z7369 u35 35) u99 99),Z1570,Z1570⟩,Z2754,Z3849⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5843,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1974 u101 101),(R (R Z7657 u35 35) u99 99),(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R Z3048 u121 121),Z4876⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5082,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6984 u37 37) u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R Z2239 u99 99),Z3417⟩,⟨⟨(R Z506 u66 66),Z5273,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1418 32),(R (R Z7180 u37 37) u101 101),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2436 112),Z3672⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5565,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1607 96),Z7491,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2797,Z3878⟩,⟨⟨Z1105,(R (R Z6739 u35 35) u99 99),Z1105,Z1105⟩,⟨(R u112 Z2058 112),(R (R Z7702 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3127 u57 57),Z4917⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5136,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1317,Z7040,Z1317,Z1317⟩,(R u112 Z2280 112),Z3452⟩,⟨⟨(R Z560 u67 67),Z5333,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u13 Z1472 13),Z7254,(R u13 Z1472 13),(R u13 Z1472 13)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3719⟩,⟨⟨(R u115 Z980 115),Z5685,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7539 u37 37) u101 101),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2867,Z4747⟩,⟨⟨Z1140,Z6774,Z1140,Z1140⟩,⟨Z2110,(R (R Z7741 u37 37) u101 101),Z2110,Z2110⟩,(R Z3184 u64 64),Z4948⟩⟩,⟨⟨⟨Z360,Z5173,Z360,Z360⟩,⟨Z1351,(R (R Z7098 u35 35) u99 99),Z1351,Z1351⟩,(R u48 Z2359 48),Z3501⟩,⟨⟨(R Z614 u80 80),Z5391,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1517 u77 77),(R (R Z7323 u35 35) u99 99),(R Z1517 u77 77),(R Z1517 u77 77)⟩,(R u115 Z2662 115),Z3794⟩,⟨⟨Z1021,Z5770,Z1021,Z1021⟩,⟨(R Z1868 u99 99),(R (R Z7604 u35 35) u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R (R Z2994 u114 114) u121 121),Z4791⟩,⟨⟨Z1186,(R (R Z6849 u35 35) u99 99),Z1186,Z1186⟩,⟨Z2159,(R (R Z7780 u35 35) u99 99),Z2159,Z2159⟩,(R Z3235 u64 64),Z5001⟩⟩⟩,⟨⟨⟨⟨Z160,Z5061,Z160,Z160⟩,⟨(R u96 Z1229 96),Z6895,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2185,(R (R Z7807 u37 37) u101 101),Z2185,Z2185⟩,Z3339⟩,⟨⟨(R Z455 u77 77),Z5225,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1398,(R (R Z7146 u37 37) u101 101),Z1398,Z1398⟩,(R u48 Z2408 48),Z3579⟩,⟨⟨Z724,Z5497,Z724,Z724⟩,⟨(R u32 Z1579 32),(R (R Z7373 u37 37) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2759 u50 50),Z3856⟩,⟨⟨Z1070,Z5858,Z1070,Z1070⟩,⟨Z2023,(R (R Z7662 u37 37) u101 101),Z2023,Z2023⟩,(R Z3078 u64 64),Z4887⟩⟩,⟨⟨⟨Z262,Z5103,Z262,Z262⟩,⟨Z1283,(R (R Z7002 u35 35) u99 99),Z1283,Z1283⟩,(R u48 Z2243 48),Z3428⟩,⟨⟨(R Z511 u66 66),Z5292,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1432 32),Z7202,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2457 48),Z3699⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5571,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z7512,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R Z2810 u51 51),Z3882⟩,⟨⟨Z1125,Z6746,Z1125,Z1125⟩,⟨(R u112 Z2067 112),(R (R Z7706 u37 37) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3141,Z4923⟩⟩,⟨⟨⟨Z309,Z5151,Z309,Z309⟩,⟨Z1336,Z7046,Z1336,Z1336⟩,(R u112 Z2287 112),Z3460⟩,⟨⟨Z565,Z5353,Z565,Z565⟩,⟨(R u13 Z1485 13),(R (R Z7259 u35 35) u99 99),(R u13 Z1485 13),(R u13 Z1485 13)⟩,(R u115 (R u113 Z2612 113) 115),Z3760⟩,⟨⟨Z993,Z5691,Z993,Z993⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7571,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2882,Z4758⟩,⟨⟨Z1148,(R (R Z6797 u35 35) u99 99),Z1148,Z1148⟩,⟨(R (R Z2133 u97 97) u121 121),Z7758,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3192,Z4967⟩⟩,⟨⟨⟨Z380,Z5179,Z380,Z380⟩,⟨Z1355,(R (R Z7109 u35 35) u99 99),Z1355,Z1355⟩,(R u48 Z2363 48),Z3517⟩,⟨⟨(R u13 Z628 13),Z5397,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1534 32),(R (R Z7345 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2673,Z3816⟩,⟨⟨Z1029,Z5784,Z1029,Z1029⟩,⟨Z1943,(R (R Z7611 u37 37) u101 101),Z1943,Z1943⟩,Z2999,Z4816⟩,⟨⟨Z1190,(R (R Z6853 u35 35) u99 99),Z1190,Z1190⟩,⟨Z2164,(R (R Z7784 u35 35) u99 99),Z2164,Z2164⟩,Z3250,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5036,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1197,(R (R Z6858 u37 37) u101 101),Z1197,Z1197⟩,⟨Z2169,(R (R Z7789 u35 35) u99 99),Z2169,Z2169⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z400 u80 80),Z5192,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1360,(R (R Z7129 u37 37) u101 101),Z1360,Z1360⟩,(R u112 Z2378 112),Z3525⟩,⟨⟨Z671,Z5406,Z671,Z671⟩,⟨(R u96 Z1549 96),(R (R (R (R Z7362 u35 35) u37 37) u99 99) u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2688 49),Z3829⟩,⟨⟨Z1037,Z5826,Z1037,Z1037⟩,⟨Z1967,(R (R Z7643 u35 35) u99 99),Z1967,Z1967⟩,(R u115 Z3030 115),Z4842⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5071,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),(R (R Z6950 u35 35) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,Z7823,Z2205,Z2205⟩,Z3380⟩,⟨⟨Z488,Z5250,Z488,Z488⟩,⟨Z1403,(R (R Z7151 u37 37) u101 101),Z1403,Z1403⟩,(R u112 Z2429 112),Z3619⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5529,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u96 Z1600 96),Z7379,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2781 u114 114) u117 117),Z3869⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R Z6722 u35 35) u99 99),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u48 Z2035 48),(R (R Z7688 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3099 u128 128),Z4903⟩⟩,⟨⟨⟨Z283,Z5113,Z283,Z283⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z7007 u35 35) u99 99),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u48 Z2255 48),Z3437⟩,⟨⟨(R u3 Z529 3),Z5302,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1450 96),Z7221,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2472 112),Z3707⟩,⟨⟨(R u3 Z942 3),Z5583,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1649 96),(R (R Z7532 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u115 Z2831 115),Z4734⟩,⟨⟨Z1130,Z6758,Z1130,Z1130⟩,⟨(R u112 Z2076 112),Z7716,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3156 u117 117) u121 121),Z4933⟩⟩,⟨⟨⟨Z340,Z5161,Z340,Z340⟩,⟨Z1341,(R (R Z7059 u35 35) u99 99),Z1341,Z1341⟩,Z2327,Z3489⟩,⟨⟨Z593,Z5362,Z593,Z593⟩,⟨Z1503,(R (R Z7264 u35 35) u99 99),Z1503,Z1503⟩,Z2647,Z3765⟩,⟨⟨Z1005,Z5704,Z1005,Z1005⟩,⟨(R Z1843 u35 35),(R (R (R (R Z7597 u35 35) u37 37) u99 99) u101 101),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R Z2892 u128 128),Z4766⟩,⟨⟨Z1173,(R (R Z6830 u35 35) u99 99),Z1173,Z1173⟩,⟨Z2140,(R (R (R (R Z7772 u35 35) u37 37) u99 99) u101 101),Z2140,Z2140⟩,(R Z3207 u128 128),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5046,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1203 32),(R (R Z6862 u37 37) u101 101),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2176,(R (R Z7793 u35 35) u99 99),Z2176,Z2176⟩,Z3318⟩,⟨⟨(R Z405 u80 80),Z5200,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1376,(R (R Z7138 u35 35) u99 99),Z1376,Z1376⟩,(R u112 Z2388 112),Z3557⟩,⟨⟨(R Z697 u16 16),Z5417,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u96 Z1559 96),(R (R Z7366 u35 35) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2734,Z3842⟩,⟨⟨Z1041,Z5839,Z1041,Z1041⟩,⟨(R Z1971 u101 101),(R (R Z7654 u35 35) u99 99),(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R u115 Z3042 115),Z4862⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5078,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),(R (R Z6974 u37 37) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2228,Z3399⟩,⟨⟨Z497,Z5257,Z497,Z497⟩,⟨Z1410,Z7159,Z1410,Z1410⟩,(R u112 Z2433 112),Z3641⟩,⟨⟨(R Z775 u80 80),Z5550,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 Z1604 96),Z7391,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2787,Z3875⟩,⟨⟨Z1095,Z6735,Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R (R Z7699 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3104 u128 128),Z4913⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5131,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1309,(R (R Z7014 u37 37) u101 101),Z1309,Z1309⟩,(R u112 Z2274 112),Z3446⟩,⟨⟨Z545,Z5328,Z545,Z545⟩,⟨(R u96 Z1457 96),(R (R Z7248 u35 35) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2478 112),Z3713⟩,⟨⟨Z967,Z5670,Z967,Z967⟩,⟨Z1723,(R (R Z7536 u35 35) u99 99),Z1723,Z1723⟩,(R Z2864 u64 64),Z4743⟩,⟨⟨Z1137,(R (R Z6770 u35 35) u99 99),Z1137,Z1137⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7738 u35 35) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3179 u64 64),Z4940⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5168,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1348,Z7082,Z1348,Z1348⟩,(R (R Z2346 u77 77) u101 101),Z3496⟩,⟨⟨Z605,Z5378,Z605,Z605⟩,⟨(R Z1513 u77 77),(R (R Z7269 u37 37) u101 101),(R Z1513 u77 77),(R Z1513 u77 77)⟩,(R (R Z2652 u50 50) u51 51),Z3773⟩,⟨⟨Z1017,Z5766,Z1017,Z1017⟩,⟨Z1860,(R (R Z7601 u35 35) u99 99),Z1860,Z1860⟩,Z2988,Z4778⟩,⟨⟨Z1180,Z6842,Z1180,Z1180⟩,⟨Z2145,(R (R Z7776 u35 35) u99 99),Z2145,Z2145⟩,Z3222,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5056,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1218 32),Z6885,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2180,(R (R Z7798 u37 37) u101 101),Z2180,Z2180⟩,Z3328⟩,⟨⟨(R u65 Z446 65),Z5206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R (R Z7143 u35 35) u99 99),Z1389,Z1389⟩,(R u48 Z2402 48),Z3569⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5482,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1572,(R (R Z7370 u37 37) u101 101),Z1572,Z1572⟩,(R Z2755 u50 50),Z3852⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5848,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1975 u101 101),(R (R Z7658 u35 35) u99 99),(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3052,Z4881⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z5086,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6992 u35 35) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2240 u99 99),Z3418⟩,⟨⟨(R Z507 u66 66),Z5275,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1419 32),Z7181,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2437 112),Z3675⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5566,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1608 96),(R (R Z7492 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2802,Z3879⟩,⟨⟨Z1114,Z6741,Z1114,Z1114⟩,⟨(R u112 Z2061 112),(R (R Z7703 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3130 u57 57),Z4919⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5137,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1327,Z7043,Z1327,Z1327⟩,(R u112 Z2281 112),Z3455⟩,⟨⟨(R Z562 u67 67),Z5334,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u13 Z1480 13),Z7256,(R u13 Z1480 13),(R u13 Z1480 13)⟩,(R u115 (R u113 Z2602 113) 115),Z3756⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5686,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1749,(R (R Z7545 u37 37) u101 101),Z1749,Z1749⟩,Z2869,Z4749⟩,⟨⟨Z1141,Z6775,Z1141,Z1141⟩,⟨Z2116,(R (R Z7743 u37 37) u101 101),Z2116,Z2116⟩,Z3189,Z4950⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5174,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1352,(R (R Z7099 u37 37) u101 101),Z1352,Z1352⟩,(R u48 Z2360 48),Z3503⟩,⟨⟨(R Z616 u80 80),Z5393,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1518 u77 77),(R (R Z7334 u35 35) u99 99),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u115 Z2663 115),Z3799⟩,⟨⟨Z1023,Z5772,Z1023,Z1023⟩,⟨(R Z1869 u99 99),(R (R Z7605 u37 37) u101 101),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R (R Z2996 u114 114) u121 121),Z4793⟩,⟨⟨Z1187,(R (R Z6850 u35 35) u99 99),Z1187,Z1187⟩,⟨Z2160,(R (R Z7781 u35 35) u99 99),Z2160,Z2160⟩,(R Z3236 u64 64),Z5014⟩⟩⟩,⟨⟨⟨⟨Z161,Z5065,Z161,Z161⟩,⟨(R u96 Z1232 96),(R (R Z6908 u35 35) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2186,(R (R Z7811 u37 37) u101 101),Z2186,Z2186⟩,Z3340⟩,⟨⟨Z459,Z5228,Z459,Z459⟩,⟨Z1399,(R (R Z7147 u37 37) u101 101),Z1399,Z1399⟩,(R u48 Z2409 48),Z3613⟩,⟨⟨(R u13 Z735 13),Z5508,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1580 32),(R (R Z7374 u37 37) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2774,Z3861⟩,⟨⟨Z1071,Z5862,Z1071,Z1071⟩,⟨(R (R Z2024 u99 99) u101 101),(R (R Z7664 u37 37) u101 101),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,Z3080,Z4888⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5107,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1286,(R (R Z7003 u35 35) u99 99),Z1286,Z1286⟩,(R u48 Z2247 48),Z3432⟩,⟨⟨Z512,Z5294,Z512,Z512⟩,⟨(R u96 Z1440 96),(R (R Z7206 u35 35) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2461 48),Z3701⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5574,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),(R (R Z7513 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u115 Z2818 115),Z3883⟩,⟨⟨Z1126,Z6748,Z1126,Z1126⟩,⟨(R u112 Z2070 112),(R (R Z7707 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3147,Z4927⟩⟩,⟨⟨⟨Z310,Z5153,Z310,Z310⟩,⟨Z1337,Z7047,Z1337,Z1337⟩,Z2295,Z3463⟩,⟨⟨Z567,Z5356,Z567,Z567⟩,⟨(R u13 Z1486 13),(R (R Z7260 u35 35) u99 99),(R u13 Z1486 13),(R u13 Z1486 13)⟩,(R u115 (R u113 Z2614 113) 115),Z3761⟩,⟨⟨Z995,Z5692,Z995,Z995⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7579 u35 35) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R Z2887 u128 128),Z4760⟩,⟨⟨Z1160,(R (R Z6809 u35 35) u99 99),Z1160,Z1160⟩,⟨(R (R Z2134 u97 97) u121 121),Z7765,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3193,Z4971⟩⟩,⟨⟨⟨Z382,Z5181,Z382,Z382⟩,⟨Z1356,(R (R Z7110 u37 37) u101 101),Z1356,Z1356⟩,(R u48 Z2364 48),Z3519⟩,⟨⟨(R u13 Z634 13),Z5399,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1535 32),Z7352,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2674,Z3820⟩,⟨⟨Z1030,Z5785,Z1030,Z1030⟩,⟨(R Z1948 u37 37),Z7614,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3018,Z4819⟩,⟨⟨Z1191,(R (R Z6854 u35 35) u99 99),Z1191,Z1191⟩,⟨Z2165,(R (R Z7785 u35 35) u99 99),Z2165,Z2165⟩,Z3251,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5041,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1199,(R (R Z6859 u37 37) u101 101),Z1199,Z1199⟩,⟨Z2170,(R (R Z7790 u35 35) u99 99),Z2170,Z2170⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z401 u80 80),Z5194,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1362,Z7130,Z1362,Z1362⟩,(R u112 Z2385 112),Z3543⟩,⟨⟨(R u13 Z676 13),Z5407,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1556 96),(R (R Z7363 u35 35) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2692 49),Z3830⟩,⟨⟨Z1038,Z5827,Z1038,Z1038⟩,⟨Z1968,Z7651,Z1968,Z1968⟩,Z3032,Z4847⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5072,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),(R (R Z6962 u35 35) u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2214 u35 35),Z7826,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3394⟩,⟨⟨Z489,Z5251,Z489,Z489⟩,⟨Z1405,Z7153,Z1405,Z1405⟩,(R u112 Z2430 112),Z3620⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5543,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u96 Z1601 96),Z7380,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2782 u114 114) u117 117),Z3870⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R Z6723 u37 37) u101 101),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2038 48),Z7696,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3100 u128 128),Z4904⟩⟩,⟨⟨⟨Z288,Z5114,Z288,Z288⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z7008 u35 35) u99 99),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u48 Z2260 48),Z3439⟩,⟨⟨Z531,Z5308,Z531,Z531⟩,⟨(R u96 Z1451 96),(R (R Z7229 u35 35) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2473 112),Z3708⟩,⟨⟨(R u3 Z944 3),Z5585,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1652 96),(R (R Z7533 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2837 u117 117),Z4737⟩,⟨⟨Z1131,Z6765,Z1131,Z1131⟩,⟨Z2079,(R (R (R (R Z7733 u35 35) u37 37) u99 99) u101 101),Z2079,Z2079⟩,(R (R Z3157 u117 117) u121 121),Z4935⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5163,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1342,Z7061,Z1342,Z1342⟩,Z2333,Z3491⟩,⟨⟨Z595,Z5374,Z595,Z595⟩,⟨Z1505,(R (R Z7266 u37 37) u101 101),Z1505,Z1505⟩,(R (R Z2649 u50 50) u51 51),Z3767⟩,⟨⟨Z1014,Z5707,Z1014,Z1014⟩,⟨Z1856,(R (R Z7598 u35 35) u99 99),Z1856,Z1856⟩,Z2946,Z4767⟩,⟨⟨Z1175,(R (R Z6831 u37 37) u101 101),Z1175,Z1175⟩,⟨Z2141,(R (R (R (R Z7773 u35 35) u37 37) u99 99) u101 101),Z2141,Z2141⟩,(R Z3208 u128 128),Z4992⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5049,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1206 32),Z6863,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2177,(R (R Z7794 u35 35) u99 99),Z2177,Z2177⟩,Z3320⟩,⟨⟨(R u65 Z434 65),Z5201,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z7140 u35 35) u99 99),Z1381,Z1381⟩,(R u112 Z2389 112),Z3559⟩,⟨⟨Z714,Z5425,Z714,Z714⟩,⟨(R u96 Z1560 96),(R (R Z7367 u35 35) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2742,Z3847⟩,⟨⟨Z1042,Z5841,Z1042,Z1042⟩,⟨(R Z1972 u101 101),(R (R Z7655 u35 35) u99 99),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R u115 Z3043 115),Z4864⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z6982,Z1254,Z1254⟩,Z2231,Z3412⟩,⟨⟨Z501,Z5269,Z501,Z501⟩,⟨Z1411,Z7178,Z1411,Z1411⟩,(R u112 Z2434 112),Z3658⟩,⟨⟨Z883,Z5559,Z883,Z883⟩,⟨(R u96 Z1605 96),Z7394,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2795,Z3876⟩,⟨⟨Z1101,Z6737,Z1101,Z1101⟩,⟨(R u48 Z2048 48),(R (R Z7700 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3105,Z4914⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5132,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1315,(R (R Z7015 u37 37) u101 101),Z1315,Z1315⟩,(R u112 Z2275 112),Z3447⟩,⟨⟨Z557,Z5330,Z557,Z557⟩,⟨(R u96 Z1458 96),(R (R Z7249 u37 37) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2481 112),Z3715⟩,⟨⟨(R u115 Z969 115),Z5680,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7537 u35 35) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2865 u64 64),Z4744⟩,⟨⟨Z1138,(R (R Z6771 u37 37) u101 101),Z1138,Z1138⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7739 u35 35) u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3181 u64 64),Z4944⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5170,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1349,(R (R Z7086 u35 35) u99 99),Z1349,Z1349⟩,(R (R Z2347 u77 77) u101 101),Z3498⟩,⟨⟨Z606,Z5380,Z606,Z606⟩,⟨(R Z1515 u77 77),(R (R Z7271 u37 37) u101 101),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u115 Z2659 115),Z3774⟩,⟨⟨Z1018,Z5767,Z1018,Z1018⟩,⟨(R Z1865 u99 99),(R (R Z7602 u35 35) u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2991,Z4785⟩,⟨⟨Z1184,Z6844,Z1184,Z1184⟩,⟨Z2146,(R (R Z7778 u35 35) u99 99),Z2146,Z2146⟩,(R Z3233 u64 64),Z4998⟩⟩⟩,⟨⟨⟨⟨Z158,Z5059,Z158,Z158⟩,⟨(R u32 Z1219 32),(R (R Z6892 u35 35) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2182,(R (R Z7802 u37 37) u101 101),Z2182,Z2182⟩,Z3335⟩,⟨⟨(R u65 Z447 65),Z5220,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z7144 u35 35) u99 99),Z1394,Z1394⟩,(R u48 Z2406 48),Z3572⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5486,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u32 Z1577 32),(R (R Z7371 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2756 u50 50),Z3854⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5849,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z2002 u35 35),(R (R Z7659 u35 35) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z3054,Z4883⟩⟩,⟨⟨⟨Z247,Z5087,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6997,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R Z2241 u99 99),Z3420⟩,⟨⟨(R Z509 u66 66),Z5285,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1424 32),Z7185,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2453,Z3680⟩,⟨⟨Z920,Z5568,Z920,Z920⟩,⟨Z1624,(R (R Z7493 u37 37) u101 101),Z1624,Z1624⟩,Z2807,Z3880⟩,⟨⟨Z1122,Z6742,Z1122,Z1122⟩,⟨(R u112 Z2064 112),(R (R Z7704 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3131 u57 57),Z4920⟩⟩,⟨⟨⟨Z300,Z5149,Z300,Z300⟩,⟨Z1333,(R (R Z7044 u35 35) u99 99),Z1333,Z1333⟩,(R u112 Z2285 112),Z3456⟩,⟨⟨(R Z563 u67 67),Z5338,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u13 Z1483 13),(R (R (R (R Z7257 u35 35) u37 37) u99 99) u101 101),(R u13 Z1483 13),(R u13 Z1483 13)⟩,(R u115 (R u113 Z2603 113) 115),Z3758⟩,⟨⟨Z989,Z5687,Z989,Z989⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7569 u35 35) u99 99),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2870,Z4751⟩,⟨⟨Z1142,Z6778,Z1142,Z1142⟩,⟨Z2122,(R (R Z7745 u37 37) u101 101),Z2122,Z2122⟩,Z3190,Z4951⟩⟩,⟨⟨⟨(R Z378 u16 16),Z5176,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1353,Z7100,Z1353,Z1353⟩,(R u48 Z2361 48),Z3510⟩,⟨⟨(R Z617 u80 80),Z5395,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u32 Z1520 32),Z7336,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2671,Z3810⟩,⟨⟨Z1027,Z5775,Z1027,Z1027⟩,⟨Z1924,(R (R Z7608 u37 37) u101 101),Z1924,Z1924⟩,(R (R Z2997 u114 114) u121 121),Z4795⟩,⟨⟨Z1188,(R (R Z6851 u35 35) u99 99),Z1188,Z1188⟩,⟨Z2161,(R (R Z7782 u35 35) u99 99),Z2161,Z2161⟩,Z3248,Z5015⟩⟩⟩,⟨⟨⟨⟨Z185,Z5066,Z185,Z185⟩,⟨(R u96 Z1235 96),Z6919,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2187,(R (R Z7812 u37 37) u101 101),Z2187,Z2187⟩,Z3372⟩,⟨⟨Z472,Z5233,Z472,Z472⟩,⟨Z1400,(R (R Z7148 u37 37) u101 101),Z1400,Z1400⟩,(R u48 Z2410 48),Z3614⟩,⟨⟨(R Z749 u16 16),Z5522,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u32 Z1581 32),(R (R Z7375 u37 37) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2775,Z3863⟩,⟨⟨Z1076,Z5864,Z1076,Z1076⟩,⟨(R (R Z2026 u99 99) u101 101),(R (R Z7666 u37 37) u101 101),(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,Z3081,Z4892⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5108,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1292,(R (R Z7004 u35 35) u99 99),Z1292,Z1292⟩,(R u48 Z2248 48),Z3433⟩,⟨⟨Z518,Z5296,Z518,Z518⟩,⟨(R u96 Z1444 96),Z7209,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2462 48),Z3703⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5575,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),(R (R Z7522 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u115 Z2819 115),Z3885⟩,⟨⟨Z1127,Z6750,Z1127,Z1127⟩,⟨(R u112 Z2071 112),(R (R Z7708 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3152 u117 117) u121 121),Z4929⟩⟩,⟨⟨⟨Z320,Z5155,Z320,Z320⟩,⟨Z1338,Z7049,Z1338,Z1338⟩,(R u13 Z2302 13),Z3465⟩,⟨⟨(R Z588 u16 16),Z5357,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1497,(R (R Z7261 u35 35) u99 99),Z1497,Z1497⟩,(R u115 (R u113 Z2616 113) 115),Z3762⟩,⟨⟨Z997,Z5695,Z997,Z997⟩,⟨Z1818,(R (R Z7580 u37 37) u101 101),Z1818,Z1818⟩,(R Z2888 u128 128),Z4761⟩,⟨⟨Z1161,(R (R Z6810 u37 37) u101 101),Z1161,Z1161⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R (R Z7769 u35 35) u37 37) u99 99) u101 101),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3202,Z4972⟩⟩,⟨⟨⟨Z385,Z5182,Z385,Z385⟩,⟨Z1357,(R (R Z7119 u35 35) u99 99),Z1357,Z1357⟩,(R u112 Z2375 112),Z3521⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5401,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1546 96),(R (R Z7353 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2680 u114 114),Z3823⟩,⟨⟨Z1031,Z5800,Z1031,Z1031⟩,⟨Z1962,Z7633,Z1962,Z1962⟩,(R (R Z3020 u51 51) u57 57),Z4822⟩,⟨⟨Z1192,(R (R Z6855 u35 35) u99 99),Z1192,Z1192⟩,⟨Z2166,(R (R Z7786 u35 35) u99 99),Z2166,Z2166⟩,Z3252,Z5032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23297 ok23297)
