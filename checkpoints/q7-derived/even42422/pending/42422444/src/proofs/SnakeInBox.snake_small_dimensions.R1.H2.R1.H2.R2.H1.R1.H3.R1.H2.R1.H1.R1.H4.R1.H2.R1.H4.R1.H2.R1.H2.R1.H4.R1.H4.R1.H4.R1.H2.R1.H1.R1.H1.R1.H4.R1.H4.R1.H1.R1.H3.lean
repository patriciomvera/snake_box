import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s26925 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 882794047046451212) (lf 1204357) (lf 1204357)) (node (lf 3624304691) (lf 6051207673089068548108) (lf 3624304691) (lf 3624304691)) (node (lf 8855378520966094717072) (lf 7748542328248197529636) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1056893)) (node (node (lf 13825851550) (lf 17247830054) (lf 13825851550) (lf 13825851550)) (node (lf 16711622839) (lf 1125976880844701708) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 137447141605414) (lf 14564270233) (lf 14564270233)) (lf 3359063)) (node (node (lf 119859250970780) (lf 141304022384750) (lf 119859250970780) (lf 119859250970780)) (node (lf 12819292319) (lf 107759522054164) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 1062947375977168946) (lf 2105567) (lf 2105567)) (lf 9371864810638310735902)) (node (node (lf 102816082665643) (lf 1062924286098194440) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 9224173760060007530518) (lf 120410416455883) (lf 120410416455883)) (lf 138555110105300) (lf 9371873831031705026614))) (node (node (node (lf 22541666230281) (lf 141303619682324) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638464533) (lf 738667312084975628) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995624981) (lf 1062939679395774500) (lf 51132995624981) (lf 51132995624981)) (lf 3440913)) (node (node (lf 14161207443) (lf 141298653642794) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281258) (lf 82471291109396) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610245066955) (lf 9224173771055123808298) (lf 122610245066955) (lf 122610245066955)) (lf 3506545)) (node (node (lf 270365) (lf 9002641686692668473352) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 7919697940) (lf 1515697) (lf 1515697)) (node (lf 61579698176040) (lf 9003074065242245660740) (lf 61579698176040) (lf 61579698176040)) (lf 9371864816135868874792)) (node (node (lf 59926403915789) (lf 801715507442368520) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 8707809041183276679190) (lf 51132458639373) (lf 51132458639373)) (lf 66528440295513) (lf 9372062992111659581512))) (node (node (node (lf 900812294652559497) (lf 1157559254720086038) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1098981675319574692) (lf 7748398199865981878284) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098999269854716114) (lf 945853783786012710) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3424553)) (node (node (lf 47832447049751) (lf 107759522054177) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029098) (lf 107756703236116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 945849387216158762) (lf 6241755165) (lf 6241755165)) (lf 9371630615761105649680)) (node (node (lf 810742502202318980) (lf 1125974681820758024) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747289221) (lf 9002749780780306956310) (lf 117111747289221) (lf 117111747289221)) (node (lf 1135039063399170220) (lf 129749754937448) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7896026214343152943150)) (node (node (lf 130303739076749) (lf 8707773004689676255240) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 882795691481808932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68177976049722) (lf 9372081016405773746266))) (node (node (node (lf 112711552835717) (lf 90170758905892) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096552530070) (lf 8707745985290935238668) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 5973401685) (lf 111057654333478) (lf 5973401685) (lf 5973401685)) (lf 3473729)) (node (node (lf 101715094462601) (lf 141301337931858) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 1098971775351734292) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 9224254840246463135794) (lf 6376054863) (lf 6376054863)) (lf 9150503878454858579992)) (node (node (lf 89464347826477860678582280) (lf 6567779555349635563528) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57730333745161) (lf 7453250300183650320406) (lf 57730333745161) (lf 57730333745161)) (lf 132507057660081) (lf 9372062981116543303732)) (node (node (lf 7583703085) (lf 1062924286769856520) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 7231925407792333471780) (lf 5436465169) (lf 5436465169)) (lf 114852675792886373586534460) (lf 74775448043528)))) (node (node (node (node (lf 13221568645) (lf 1157554856002420748) (lf 13221568645) (lf 13221568645)) (node (lf 837769598330101906) (lf 7231799293808627335180) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6040502355) (lf 909817292601770020) (lf 6040502355) (lf 6040502355)) (lf 2105597)) (node (node (lf 10035389090458612408332) (lf 17247879206) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416524441) (lf 1125976880844750860) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978131) (lf 1126029657402867750) (lf 67626206978131) (lf 67626206978131)) (lf 3539291)) (node (node (lf 10478164998020239958036) (lf 630578715964833800) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17114325151) (lf 111057654333460) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 909834883848290372) (lf 1810593) (lf 1810593)) (lf 9372062969021915398174)) (node (node (lf 12483674283) (lf 1125974681820905480) (lf 12483674283) (lf 12483674283)) (node (lf 14631420107) (lf 8707745990788493377558) (lf 14631420107) (lf 14631420107)) (lf 1135043461982617780) (lf 9150566945342316298294))) (node (node (node (lf 84122371432581) (lf 88520752676886) (lf 84122371432581) (lf 84122371432581)) (node (lf 93091568025198314593222676) (lf 801717702841647116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 801734195516096550) (lf 48933972254741) (lf 48933972254741)) (lf 3375385)) (node (node (lf 29139004497941) (lf 945853783786012705) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107371) (lf 801730896981164052) (lf 12685107371) (lf 12685107371)) (node (lf 14967070923) (lf 8707746001783609655338) (lf 14967070923) (lf 14967070923)) (lf 3449251)) (node (node (lf 1319069) (lf 738665108095533064) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 134148338384916) (lf 2105521) (lf 2105521)) (node (lf 68727060930605) (lf 111058057232458) (lf 68727060930605) (lf 68727060930605)) (lf 9372080988917983051816)) (node (node (lf 97318390292645) (lf 801715508381892616) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 82470754910230) (lf 114912724082885) (lf 114912724082885)) (lf 113643749955258445145505848) (lf 9372026965513663807564))) (node (node (node (lf 42334217707533) (lf 1157562553255018518) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508531) (lf 9224137725765430362124) (lf 65424767508531) (lf 65424767508531)) (node (lf 65427317907539) (lf 1098976173398310950) (lf 65427317907539) (lf 65427317907539)) (lf 3391789)) (node (node (lf 118208171548823) (lf 141300398473284) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 129749620146196) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 945849388155682858) (lf 16980353243) (lf 16980353243)) (lf 9371720687753653223440)) (node (node (lf 98967590576260) (lf 6567716504954852261896) (lf 98967590576260) (lf 98967590576260)) (node (lf 116561924366468) (lf 801723200399786006) (lf 116561924366468) (lf 116561924366468)) (lf 69276749652046) (lf 9371783754641110941742)) (node (node (lf 8707709976289488437388) (lf 9224281838754483224584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1062939679260983332) (lf 1695823) (lf 1695823)) (lf 139654890217658) (lf 141303082745889))) (node (node (node (lf 918828891648401540) (lf 141298653020198) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 104465954168982) (lf 7748542315054057996300) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973385289) (lf 111058593857574) (lf 5973385289) (lf 5973385289)) (lf 3375433)) (node (node (lf 7969822190145161576584) (lf 141303082745960) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 909824986230177812) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 909824988646293554) (lf 17114587355) (lf 17114587355)) (lf 9372026936926361485336)) (node (node (lf 828759099802157192) (lf 738665112659066888) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399365) (lf 765694407407386646) (lf 14027399365) (lf 14027399365)) (lf 1153054011597390000) (lf 7822257256844736544822)) (node (node (lf 11879702701) (lf 738667307118788620) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 8707664933691781955620) (lf 5436416017) (lf 5436416017)) (lf 9445872513900345131196) (lf 141296371826696)))) (node (node (node (node (lf 882795696314450053) (lf 90162369667092) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 102266796662930) (lf 675616917838544908) (lf 102266796662930) (lf 102266796662930)) (node (lf 981902380739747986) (lf 945846089083928612) (lf 981902380739747986) (lf 981902380739747986)) (lf 3449251)) (node (node (lf 11879456909) (lf 17247944742) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 801723200399654932) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185298) (lf 134148338384934) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3473761)) (node (node (lf 1288063580436160534) (lf 6272523563778688778248) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1564861) (lf 111058593857556) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 945863680867319876) (lf 1712289) (lf 1712289)) (lf 6715425583125804515368)) (node (node (lf 33538124898341) (lf 7748398197666958622728) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458688581) (lf 9224254824853300346902) (lf 51132458688581) (lf 51132458688581)) (lf 69826975031351) (lf 9372080996614564446262))) (node (node (node (lf 110512261111941) (lf 801723200399745046) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702859460787) (lf 76972793577484) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 93465468026918) (lf 134704738771155) (lf 134704738771155)) (lf 3522841)) (node (node (lf 28589181566997) (lf 141299190448178) (lf 28589181566997) (lf 28589181566997)) (node (lf 138001528610995) (lf 90166933094420) (lf 138001528610995) (lf 138001528610995)) (node (lf 16846119115) (lf 9224254835848416624682) (lf 16846119115) (lf 16846119115)) (lf 3416479)) (node (node (lf 29140078370853) (lf 882780298318872584) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 6272631657866327261206) (lf 46734412161093) (lf 46734412161093)) (node (lf 68177238007852) (lf 1098989367538335818) (lf 68177238007852) (lf 68177238007852)) (lf 9371864818334892130348)) (node (node (lf 130303739125925) (lf 882780300735184904) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 9224434968838395494422) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410180837560) (lf 9371909876321398472788))) (node (node (node (lf 41784394776589) (lf 141298250334244) (lf 41784394776589) (lf 41784394776589)) (node (lf 65425170161715) (lf 801717706465624076) (lf 65425170161715) (lf 65425170161715)) (node (lf 12618104422856315822102) (lf 945863679390810150) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3391797)) (node (node (lf 963870386017198226) (lf 1157554860163170378) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 137447141064724) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 9224471008630530801706) (lf 14832803997) (lf 14832803997)) (lf 9371909838938003128336)) (node (node (lf 29689901285415) (lf 675614717875765256) (lf 29689901285415) (lf 29689901285415)) (node (lf 1761487) (lf 82470351716374) (lf 1761487) (lf 1761487)) (lf 62129856946281) (lf 9372026949020989390894)) (node (node (lf 61027123585067) (lf 9002956938666584981512) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448523) (lf 1125990074983694372) (lf 14027448523) (lf 14027448523)) (lf 2072701) (lf 74769005445128))) (node (node (node (lf 11745353873) (lf 107760797122598) (lf 11745353873) (lf 11745353873)) (node (lf 8120639543) (lf 9224281840953506480140) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 115456103563302) (lf 14564384981) (lf 14564384981)) (lf 3539273)) (node (node (lf 12550643859) (lf 141304022384744) (lf 12550643859) (lf 12550643859)) (node (lf 4228309039) (lf 97863917256724) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 945853785262669874) (lf 778333) (lf 778333)) (lf 9371756723147742019612)) (node (node (lf 101166882300040) (lf 738665113598590984) (lf 101166882300040) (lf 101166882300040)) (node (lf 14564270217) (lf 7231925400095752077334) (lf 14564270217) (lf 14564270217)) (lf 66528305913909) (lf 9297996782744185028662)) (node (node (lf 11879686313) (lf 882782497342128140) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 7453367401470543560740) (lf 16174948559) (lf 16174948559)) (lf 2089087) (lf 141296639574028)))) (node (node (node (node (lf 144038573555720) (lf 141301337702420) (lf 144038573555720) (lf 144038573555720)) (node (lf 33538661834773) (lf 6567779557548658819084) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 1062939679261524004) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 14027202705) (lf 141298653528106) (lf 14027202705) (lf 14027202705)) (node (lf 67624193450027) (lf 82470351585300) (lf 67624193450027) (lf 67624193450027)) (node (lf 14832853203) (lf 7453286339975785627690) (lf 14832853203) (lf 14832853203)) (lf 3408241)) (node (node (lf 10551960982613844549654) (lf 7748263089678137262088) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105535) (lf 1098993765584617492) (lf 2105535) (lf 2105535)) (node (lf 62129453998121) (lf 945863681806843972) (lf 62129453998121) (lf 62129453998121)) (lf 9150404808059149271080)) (node (node (lf 59926403964941) (lf 9224137723566407106568) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 909809595483504662) (lf 59928551710733) (lf 59928551710733)) (lf 69277219209270) (lf 9372080998813587701818))) (node (node (node (lf 756688309946753156) (lf 1157536164975558678) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 846777897163571364) (lf 76973733101580) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134704738771141) (lf 93466407551014) (lf 134704738771141) (lf 134704738771141)) (lf 3490077)) (node (node (lf 1237015) (lf 945863679390810145) (lf 1237015) (lf 1237015)) (node (lf 12550824107) (lf 90167872618516) (lf 12550824107) (lf 12550824107)) (node (lf 8389369947) (lf 909820590599782442) (lf 8389369947) (lf 8389369947)) (lf 3539325)) (node (node (lf 3490021413) (lf 1062924286098046984) (lf 3490021413) (lf 3490021413)) (node (lf 5637767237) (lf 7748371183765775745046) (lf 5637767237) (lf 5637767237)) (node (lf 138554573168844) (lf 115456640614482) (lf 138554573168844) (lf 138554573168844)) (lf 9372062976718496792620)) (node (node (lf 130304007577765) (lf 882780301674709000) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 9224470997635414523926) (lf 130306960629957) (lf 130306960629957)) (lf 68727731871803) (lf 9372026971011221946454))) (node (node (node (lf 112709673787525) (lf 945846090358997028) (lf 112709673787525) (lf 112709673787525)) (node (lf 65425170161703) (lf 801717707405148172) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 1098986069003108390) (lf 122609976631447) (lf 122609976631447)) (lf 3522875)) (node (node (lf 48929945346069) (lf 1126010966175072330) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 945849385739436052) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 8707746006181656166450) (lf 6376087639) (lf 6376087639)) (lf 6198808653873847435288)) (node (node (lf 57727112241161) (lf 675614718815289352) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 82471291240470) (lf 44535120437257) (lf 44535120437257)) (lf 62129722695729) (lf 9371864822732938641460)) (node (node (lf 3288719401) (lf 74774173515784) (lf 3288719401) (lf 3288719401)) (node (lf 14966972619) (lf 7748398213060121411620) (lf 14966972619) (lf 14966972619)) (lf 68727329235005) (lf 1157507576733286408))) (node (node (node (lf 11678236816) (lf 115457378631718) (lf 11678236816) (lf 11678236816)) (node (lf 8120639513) (lf 9002956940865608237068) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 129749620686886) (lf 14564368585) (lf 14564368585)) (lf 3457359)) (node (node (lf 14698373279) (lf 134148204118049) (lf 14698373279) (lf 14698373279)) (node (lf 12819325103) (lf 909834881834975252) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 945853786202193970) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9371909845535072895004)) (node (node (lf 31888924573739) (lf 882780298319020040) (lf 31888924573739) (lf 31888924573739)) (node (lf 50033081294923) (lf 8707664925995200561174) (lf 50033081294923) (lf 50033081294923)) (lf 65978550091828) (lf 9371846809433940754486)) (node (node (lf 16174686377) (lf 1062926485121302540) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 882795694300626980) (lf 14027432081) (lf 14027432081)) (lf 115457138711704186097745982) (lf 1157515273583230988))))) (node (node (node (node (node (lf 1196164) (lf 1157532865769537548) (lf 1196164) (lf 1196164)) (node (lf 3892740147) (lf 675616912469835788) (lf 3892740147) (lf 3892740147)) (node (lf 1728595) (lf 909817291662245924) (lf 1728595) (lf 1728595)) (lf 1056889)) (node (node (lf 1187857) (lf 129749620146209) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 1062926485256241164) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 129749754937382) (lf 16711884953) (lf 16711884953)) (lf 3424599)) (node (node (lf 119859250954386) (lf 1157562559563251828) (lf 119859250954386) (lf 119859250954386)) (node (lf 17114325175) (lf 1098986069003108372) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 1062947376514039858) (lf 1810649) (lf 1810649)) (lf 9371900839435329765406)) (node (node (lf 102266259734699) (lf 74774172975112) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860593524939) (lf 7453367393773962166294) (lf 119860593524939) (lf 119860593524939)) (lf 138555110105268) (lf 9371900852629469298742))) (node (node (node (lf 40133852274697) (lf 17247944724) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299797) (lf 9002749775282748817420) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158341) (lf 1098968476817408036) (lf 64327135158341) (lf 64327135158341)) (lf 3457297)) (node (node (lf 1466515) (lf 1157562554597195818) (lf 1466515) (lf 1466515)) (node (lf 103916399648939) (lf 1125982378402168852) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356819) (lf 7453367404769078444074) (lf 138003676356819) (lf 138003676356819)) (lf 3539313)) (node (node (lf 270361) (lf 630578722541502472) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 137447141605396) (lf 1515681) (lf 1515681)) (node (lf 65977744687144) (lf 945866979402203210) (lf 65977744687144) (lf 65977744687144)) (lf 9371909852132142661672)) (node (node (lf 59927477723149) (lf 8707664918298619166728) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 945838392502534166) (lf 59928551661581) (lf 59928551661581)) (lf 66528440295481) (lf 9372081006510169096264))) (node (node (node (lf 1155085) (lf 82471291199510) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925860) (lf 765688909446594572) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 97863514603558) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3457321)) (node (node (lf 100615582834835) (lf 107760797466692) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124085) (lf 111055640772628) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 8707809052178392956970) (lf 8389369885) (lf 8389369885)) (lf 9371648630159615164432)) (node (node (lf 98967590600869) (lf 6051207670890045292552) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561924391109) (lf 738672810179985430) (lf 116561924391109) (lf 116561924391109)) (node (lf 69826572574799) (lf 134148204118120) (lf 69826572574799) (lf 69826572574799)) (lf 8855256906177794457646)) (node (node (lf 6936768500368374268044) (lf 909801898902110216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 909817289648685092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69277487677498) (lf 9372063014101892137072))) (node (node (node (lf 112711552966797) (lf 141298250924068) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465954169010) (lf 882782500161093644) (lf 104465954169010) (lf 104465954169010)) (node (lf 5973401673) (lf 1062960569982205990) (lf 5973401673) (lf 5973401673)) (lf 3506497)) (node (node (lf 119307280507017) (lf 1157559258746617938) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 93466407550996) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 7748542335944778924082) (lf 6376054815) (lf 6376054815)) (lf 9371864807339775852568)) (node (node (lf 89464347826477860678565896) (lf 7231862342004387381256) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12101460473106039078920) (lf 7748398205363540017174) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 140753663525072) (lf 9372080995515052818484)) (node (node (lf 3288670225) (lf 1098953083654619144) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 7453286336677250744356) (lf 5436448841) (lf 5436448841)) (lf 139105067245805) (lf 141296371286024)))) (node (node (node (node (lf 11074117765) (lf 141296640311308) (lf 11074117765) (lf 11074117765)) (node (lf 102266796671155) (lf 675616916899020812) (lf 102266796671155) (lf 102266796671155)) (node (lf 120410953392339) (lf 9224281854147646013476) (lf 120410953392339) (lf 120410953392339)) (lf 2105593)) (node (node (lf 10035389090458612408328) (lf 141303619682342) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 16711622825) (lf 738672804676943892) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905995) (lf 134148204118054) (lf 52232909905995) (lf 52232909905995)) (lf 3375457)) (node (node (lf 10478164998020239958028) (lf 5534653800828964536328) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516153) (lf 1062960569982205972) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 8707773037675025088580) (lf 1777873) (lf 1777873)) (lf 9372080983420424912926)) (node (node (lf 1417261) (lf 6567806576947399835656) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 882787997719232534) (lf 1679437) (lf 1679437)) (lf 69827109511255) (lf 9150666024534118629430))) (node (node (node (lf 110510650499205) (lf 82472029437974) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716973740197) (lf 882782497342275596) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 882798990016725030) (lf 64327135043605) (lf 64327135043605)) (lf 3408153)) (node (node (lf 46731190542357) (lf 945853786940391474) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 882795691481792532) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 882798992835510314) (lf 138003407855819) (lf 138003407855819)) (lf 3473785)) (node (node (lf 1319065) (lf 74769340989448) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 1126034055449444372) (lf 2105505) (lf 2105505)) (node (lf 62129722466349) (lf 111058594103370) (lf 62129722466349) (lf 62129722466349)) (lf 9371729710346070769708)) (node (node (lf 130304007577771) (lf 9224173752363426136072) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 82471291781142) (lf 130306155323595) (lf 130306155323595)) (lf 113643749955257345633878072) (lf 9372062994310682837068))) (node (node (node (lf 42334217805837) (lf 90162503909409) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 7231925394598193938444) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 97864454127654) (lf 65426781003799) (lf 65426781003799)) (lf 3457325)) (node (node (lf 118209782161559) (lf 111057654333473) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 7382286356) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 9224317886243199926314) (lf 14832853149) (lf 14832853149)) (lf 9371756716550672252944)) (node (node (lf 3154452519) (lf 7231799291609604079624) (lf 3154452519) (lf 3154452519)) (node (lf 14430101705) (lf 882787994900414486) (lf 14430101705) (lf 14430101705)) (lf 69276749652014) (lf 9150548926545760272430)) (node (node (lf 1433647) (lf 945830695518486536) (lf 1433647) (lf 1433647)) (node (lf 61028331806795) (lf 90167335764004) (lf 61028331806795) (lf 61028331806795)) (lf 1144052860663316666) (lf 630578716837249032))) (node (node (node (lf 918828892453732493) (lf 97859890626593) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104465887019158) (lf 909804097522712588) (lf 104465887019158) (lf 104465887019158)) (node (lf 8120901717) (lf 1126010965704917030) (lf 8120901717) (lf 8120901717)) (lf 3424585)) (node (node (lf 972878685320454280) (lf 17247879272) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341807) (lf 945853783786012692) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 9002920932959310135346) (lf 17114587351) (lf 17114587351)) (lf 9372062965723380514840)) (node (node (lf 101166882300068) (lf 8707601867903835865096) (lf 101166882300068) (lf 101166882300068)) (node (lf 14564270277) (lf 9002776802378071228438) (lf 14564270277) (lf 14564270277)) (lf 2007157) (lf 8043618185729653817398)) (node (node (lf 11879702697) (lf 76968364245004) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 801730901007810596) (lf 7583965201) (lf 7583965201)) (lf 9445872513900345000124) (lf 1157554855733985288)))) (node (node (node (node (lf 188425) (lf 17247289364) (lf 188425) (lf 188425)) (node (lf 1482805) (lf 9224047653772882788364) (lf 1482805) (lf 1482805)) (node (lf 117661972979858) (lf 9002956954059747770404) (lf 117661972979858) (lf 117661972979858)) (lf 3482023)) (node (node (lf 14026940557) (lf 141304022384678) (lf 14026940557) (lf 14026940557)) (node (lf 33539064487979) (lf 882787994900283412) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696389844770185290) (lf 1126034055449444390) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3490145)) (node (node (lf 1288081172622204950) (lf 6567671468958578475016) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 1564857) (lf 1126010965704917012) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 8707809066472044118084) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6863008542915004121128)) (node (node (lf 24741897609229) (lf 765686710423339016) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 7748542320551616135190) (lf 59928551710789) (lf 59928551710789)) (lf 69277286588502) (lf 9371864826031473524794))) (node (node (node (lf 110511187435657) (lf 801723205701484566) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702322573477) (lf 1062926485121449996) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785989) (lf 1062942977795899430) (lf 121510330785989) (lf 121510330785989)) (lf 3375389)) (node (node (lf 46181367611413) (lf 1157559256599134258) (lf 46181367611413) (lf 46181367611413)) (node (lf 12819325099) (lf 1062939679260966932) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956933029675210) (lf 7748542331546732412970) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3441021)) (node (node (lf 28590255439909) (lf 909801896485748744) (lf 28590255439909) (lf 28590255439909)) (node (lf 46184589230149) (lf 6567779563046216957974) (lf 46184589230149) (lf 46184589230149)) (node (lf 61579966644268) (lf 1062964968028962898) (lf 61579966644268) (lf 61579966644268)) (lf 9371900847131911159852)) (node (node (lf 130304812884139) (lf 8707745983091911983112) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886871693) (lf 1098960780236013590) (lf 130305886871693) (lf 130305886871693)) (lf 140754200232120) (lf 9372026969911710318676))) (node (node (node (lf 41784394874893) (lf 882795691481792545) (lf 41784394874893) (lf 41784394874893)) (node (lf 30239992635415) (lf 8707664920497642422284) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 107759119400998) (lf 14564384979) (lf 14564384979)) (lf 3424565)) (node (node (lf 963870386419859607) (lf 141300801060938) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 801734195516096532) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 7453367409167124955186) (lf 16980353229) (lf 16980353229)) (lf 9372026932528314974224)) (node (node (lf 1384489) (lf 8707538817509052563464) (lf 1384489) (lf 1384489)) (node (lf 14362984648) (lf 1062931982679588886) (lf 14362984648) (lf 14362984648)) (lf 62129856946257) (lf 9372062977818008420398)) (node (node (lf 11879702699) (lf 945830696458010632) (lf 11879702699) (lf 11879702699)) (node (lf 1712335) (lf 6567806592340562624548) (lf 1712335) (lf 1712335)) (lf 68727732084845) (lf 74775447896072))) (node (node (node (lf 13892837521) (lf 141300800765990) (lf 13892837521) (lf 13892837521)) (node (lf 3825639465) (lf 945832894541742092) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 1098993765584617510) (lf 14564384969) (lf 14564384969)) (lf 3391821)) (node (node (lf 14698127507) (lf 141303082762348) (lf 14698127507) (lf 14698127507)) (node (lf 4228309023) (lf 1098976173398310932) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 8707809056576439468082) (lf 778329) (lf 778329)) (lf 9371765730346996776988)) (node (node (lf 828759099802157192) (lf 9224110701968642834440) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912455598217) (lf 7453286328980669349910) (lf 114912455598217) (lf 114912455598217)) (lf 68727329169461) (lf 9371783759039157452854)) (node (node (lf 11879686289) (lf 909804095509004300) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 7748515306650433257508) (lf 14027448465) (lf 14027448465)) (lf 69827243729007) (lf 1157507577001721868)))) (node (node (node (node (lf 1122313) (lf 17247830036) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 7231862344203410636812) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 90167336304676) (lf 48933972369477) (lf 48933972369477)) (lf 3424519)) (node (node (lf 7674638256168252833928) (lf 1157554858015686698) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67623924949035) (lf 1062931982679457812) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 7748434245155675324458) (lf 138003542139083) (lf 138003542139083)) (lf 3441009)) (node (node (lf 1302679) (lf 630578721601978376) (lf 1302679) (lf 1302679)) (node (lf 1548473) (lf 115456640434196) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 107759522349124) (lf 66527500509225) (lf 66527500509225)) (lf 9371765736944066543656)) (node (node (lf 26941055082509) (lf 7231925392399170682888) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9002920917566147346454) (lf 44535388872717) (lf 44535388872717)) (lf 2039929) (lf 9371864833728054919240))) (node (node (node (lf 900803498022609028) (lf 141297311350806) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9002857885867424759972) (lf 1125976880844161036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1125993373518610470) (lf 134705007206597) (lf 134705007206597)) (lf 3522845)) (node (node (lf 30238650343447) (lf 945863682545041476) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001260109995) (lf 1125990074983677972) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 9002920928561263624234) (lf 6241820749) (lf 6241820749)) (lf 3359103)) (node (node (lf 99517413531813) (lf 74774172827656) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 738672809240461334) (lf 117111747322053) (lf 117111747322053)) (node (lf 138554573168812) (lf 9003074072938827055186) (lf 138554573168812) (lf 138554573168812)) (lf 9372080991117006307372)) (node (node (lf 130304007577741) (lf 9224254817156718952456) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 1125982378402955286) (lf 121509793800333) (lf 121509793800333)) (lf 69827243499579) (lf 9372062999808240975958))) (node (node (node (lf 95118293082253) (lf 90166933094433) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 9224173754562449391628) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 107760058925094) (lf 14430134423) (lf 14430134423)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 1157562556744679498) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 93465468026900) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 882803390882021426) (lf 6376087631) (lf 6376087631)) (lf 9371648634557661675544)) (node (node (lf 57727649128485) (lf 9224047651573859532808) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 1125982378402299926) (lf 57730333745221) (lf 57730333745221)) (lf 111225898279995991998988336) (lf 9371900851529957670964)) (node (node (lf 7583703087) (lf 1125974681821446152) (lf 7583703087) (lf 7583703087)) (node (lf 1827023) (lf 765702103988781092) (lf 1827023) (lf 1827023)) (lf 114852675792889672658419772) (lf 738665108095639560))) (node (node (node (lf 13825720464) (lf 141301337702438) (lf 13825720464) (lf 13825720464)) (node (lf 12416639157) (lf 9224317869750525509644) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 7382827046) (lf 16711885013) (lf 16711885013)) (lf 3375445)) (node (node (lf 14698373267) (lf 134149076582510) (lf 14698373267) (lf 14698373267)) (node (lf 12819325087) (lf 945863679390810132) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 9224317890641246437426) (lf 1827037) (lf 1827037)) (lf 9372026939125384740892)) (node (node (lf 3087368235) (lf 909801896485896200) (lf 3087368235) (lf 3087368235)) (node (lf 5235114059) (lf 801723204426416150) (lf 5235114059) (lf 5235114059)) (lf 68177573347380) (lf 9371864823832450269238)) (node (node (lf 16174686353) (lf 76973196083212) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 9002893903664964468772) (lf 16174948553) (lf 16174948553)) (lf 140754602934462) (lf 76968364351500))))) (node (node (node (node (node (lf 9463472261) (lf 1157540562351046668) (lf 9463472261) (lf 9463472261)) (node (lf 3892756531) (lf 6272568601973985820684) (lf 3892756531) (lf 3892756531)) (node (lf 5772050515) (lf 909817292064899108) (lf 5772050515) (lf 5772050515)) (lf 1056881)) (node (node (lf 44531361882121) (lf 129751030005798) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 1098955282677874700) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1099008059235991590) (lf 1794139) (lf 1794139)) (lf 3359067)) (node (node (lf 119859250970770) (lf 137447141720097) (lf 119859250970770) (lf 119859250970770)) (node (lf 12819226783) (lf 1126007667169984532) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 1125997771565678642) (lf 1810641) (lf 1810641)) (lf 9371909846634584522782)) (node (node (lf 11678351531) (lf 1098953083654029320) (lf 11678351531) (lf 11678351531)) (node (lf 13826097355) (lf 7748515298953851863062) (lf 13826097355) (lf 13826097355)) (lf 136355885252788) (lf 8855401025763917086774))) (node (node (node (lf 40134926016521) (lf 1157515274254319638) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 9224110704167666089996) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 90167873224740) (lf 46734814781461) (lf 46734814781461)) (lf 3490065)) (node (node (lf 1728659) (lf 909824986230177825) (lf 1728659) (lf 1728659)) (node (lf 12685107379) (lf 90162503909396) (lf 12685107379) (lf 12685107379)) (node (lf 14967070931) (lf 7748515309948968140842) (lf 14967070931) (lf 14967070931)) (lf 3408249)) (node (node (lf 270353) (lf 9224002615577585745928) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 1099008059235991572) (lf 2105529) (lf 2105529)) (node (lf 1941613) (lf 8707809069770579001418) (lf 1941613) (lf 1941613)) (lf 9372026945722454507560)) (node (node (lf 90673421238059478307651596) (lf 801715507845021704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 9002956946363166375958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 113643749955258445950943320) (lf 9371900864724097204300))) (node (node (node (lf 24740957921293) (lf 82472030093334) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 765688909849247756) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1062947375842476070) (lf 1761367) (lf 1761367)) (lf 3522857)) (node (node (lf 118207768879251) (lf 141300398407748) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 115454224154644) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 945849387618811946) (lf 14832853205) (lf 14832853205)) (lf 9371657637358869921808)) (node (node (lf 94569275629700) (lf 675614713446580232) (lf 94569275629700) (lf 94569275629700)) (node (lf 112163609419908) (lf 9224110709665224228886) (lf 112163609419908) (lf 112163609419908)) (lf 62129856700463) (lf 9150404811357684154414)) (node (node (lf 8707709976289488486564) (lf 9002920909869565952008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 945846087204519972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139105067032763) (lf 9372081028500401651824))) (node (node (node (lf 774704907479523460) (lf 1157559255659610148) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 855785096552530070) (lf 9002893890470824935436) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120901719) (lf 111058056986662) (lf 8120901719) (lf 8120901719)) (lf 3522881)) (node (node (lf 972865490711134344) (lf 115459526410322) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091053) (lf 1125993373518610452) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 909824988243640370) (lf 14967070935) (lf 14967070935)) (lf 9150539907251877609496)) (node (node (lf 97318121808009) (lf 7453223270889304653832) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098593320968) (lf 765694407004733462) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 140753663525040) (lf 7379535399074901999670)) (node (node (lf 7583703081) (lf 1125974681821495304) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 7748434241857140441124) (lf 5436448785) (lf 5436448785)) (lf 139105067245757) (lf 909801900177178632)))) (node (node (node (node (lf 13221601413) (lf 1157559254048997388) (lf 13221601413) (lf 13221601413)) (node (lf 100067639189650) (lf 675616917301673996) (lf 100067639189650) (lf 100067639189650)) (node (lf 118211795902611) (lf 945846088681275428) (lf 118211795902611) (lf 118211795902611)) (lf 2105585)) (node (node (lf 82209907429036952849055752) (lf 7919157281) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 82465922400276) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195859) (lf 7919747110) (lf 67626341195859) (lf 67626341195859)) (lf 3408225)) (node (node (lf 85837127663781805736230924) (lf 6051162634893771505672) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 111058056986644) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 9002920942854914785348) (lf 2105561) (lf 2105561)) (lf 6715398561528040243240)) (node (node (lf 26941055131685) (lf 7231889363602151653384) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9002893895968383074326) (lf 44535388921925) (lf 44535388921925)) (lf 69827109511223) (lf 9372026953419035902006))) (node (node (node (lf 92919001325701) (lf 141297310810134) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702591025331) (lf 909804095509151756) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 909820588183601190) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3424537)) (node (node (lf 46732801155093) (lf 141299190399026) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 909817289648668692) (lf 16845873339) (lf 16845873339)) (node (lf 14698569931) (lf 9002893906963499352106) (lf 14698569931) (lf 14698569931)) (lf 3506553)) (node (node (lf 1319057) (lf 765686706262409224) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 137447141720084) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68726792233005) (lf 1126010965705162826) (lf 68726792233005) (lf 68726792233005)) (lf 9371765739143089799212)) (node (node (lf 103915460059301) (lf 7453367386077380771848) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 1062931982814380054) (lf 121509793849541) (lf 121509793849541)) (lf 136905641107641) (lf 9372081008709192351820))) (node (node (node (lf 24191134990349) (lf 90170758316068) (lf 24191134990349) (lf 24191134990349)) (node (lf 65424767508503) (lf 7453286323483111211020) (lf 65424767508503) (lf 65424767508503)) (node (lf 65427317907479) (lf 1125997771565187110) (lf 65427317907479) (lf 65427317907479)) (lf 3506477)) (node (node (lf 819742003801809042) (lf 111059332300874) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 134148203528212) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9003074050948594499626) (lf 14832804045) (lf 14832804045)) (lf 9371765723749927010320)) (node (node (lf 3691323431) (lf 7453160220494521352200) (lf 3691323431) (lf 3691323431)) (node (lf 1695945) (lf 909809593067290646) (lf 1695945) (lf 1695945)) (lf 61580100878382) (lf 9371909855430677545006)) (node (node (lf 61026184060971) (lf 8707809033486695284744) (lf 61026184060971) (lf 61026184060971)) (node (lf 61029271330891) (lf 1098968476816818212) (lf 61029271330891) (lf 61029271330891)) (lf 138555311210682) (lf 630578723279699976))) (node (node (node (lf 918828892453707908) (lf 141299189956646) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655861) (lf 909804097925365772) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 115455700910118) (lf 8120901705) (lf 8120901705)) (lf 3457353)) (node (node (lf 10671595667) (lf 141303619682408) (lf 10671595667) (lf 10671595667)) (node (lf 4228341791) (lf 97863514603540) (lf 4228341791) (lf 4228341791)) (node (lf 17114587343) (lf 909824989183164466) (lf 17114587343) (lf 17114587343)) (lf 9372080980121890029592)) (node (node (lf 96768365985928) (lf 738665113061720072) (lf 96768365985928) (lf 96768365985928)) (node (lf 13490495625) (lf 765694407944257558) (lf 13490495625) (lf 13490495625)) (lf 68727597867093) (lf 8855274924974350483510)) (node (node (lf 11879702673) (lf 765688905285664780) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 801730901544681508) (lf 14027448525) (lf 14027448525)) (lf 9445872513899808129212) (lf 1157559253780561928)))) (node (node (node (node (lf 319497) (lf 141299189956628) (lf 319497) (lf 319497)) (node (lf 31339638579237) (lf 738667307253137420) (lf 31339638579237) (lf 31339638579237)) (node (lf 119860996235410) (lf 945846089620799524) (lf 119860996235410) (lf 119860996235410)) (lf 3514795)) (node (node (lf 11879456905) (lf 801734202965245994) (lf 11879456905) (lf 11879456905)) (node (lf 67624059232299) (lf 909809593067159572) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439179) (lf 137447141720102) (lf 121510733439179) (lf 121510733439179)) (lf 3514795)) (node (node (lf 10551960982613844549654) (lf 7231754255613330292744) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1564849) (lf 115455700910100) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 945863681269973060) (lf 66528037642313) (lf 66528037642313)) (lf 7379517376979811090472)) (node (node (lf 59926403964965) (lf 765686710825992200) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 909809595080851478) (lf 42336231399437) (lf 42336231399437)) (lf 69277286588470) (lf 9298239979323086733370))) (node (node (node (lf 110512261177481) (lf 1157522970835828758) (lf 110512261177481) (lf 110512261177481)) (node (lf 134702591025317) (lf 76973196230668) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 93465870680102) (lf 134705007206611) (lf 134705007206611)) (lf 3391773)) (node (node (lf 46182978224149) (lf 141299190513714) (lf 46182978224149) (lf 46182978224149)) (node (lf 138001528610987) (lf 90167335747604) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869909) (lf 909820590197129258) (lf 6241869909) (lf 6241869909)) (lf 3473789)) (node (node (lf 2953117733) (lf 945830694041583624) (lf 2953117733) (lf 2953117733)) (node (lf 5100863557) (lf 7231862349700968775702) (lf 5100863557) (lf 5100863557)) (node (lf 68177036410924) (lf 115456103743570) (lf 68177036410924) (lf 68177036410924)) (lf 9371909854331165917228)) (node (node (lf 130303739125901) (lf 882780301137838088) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 82471291830294) (lf 130306155323589) (lf 130306155323589)) (lf 2056315) (lf 9372062998708729348180))) (node (node (node (lf 86321394720901) (lf 882795695575695396) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 801717706868277260) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384919) (lf 1062957271447273510) (lf 14564384919) (lf 14564384919)) (lf 3359035)) (node (node (lf 963870386419851410) (lf 141300801126474) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107381) (lf 882798990016725012) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 7748515314347014651954) (lf 14832738461) (lf 14832738461)) (lf 9372062961325334003728)) (node (node (lf 22542605918217) (lf 675614718278418440) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 82470754369558) (lf 1646665) (lf 1646665)) (lf 62129856946225) (lf 9372080992216517935150)) (node (node (lf 12819226795) (lf 9224317867551502254088) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7231889378995314442276) (lf 14966972619) (lf 14966972619)) (lf 68727732084797) (lf 141296371138568))) (node (node (node (lf 13892968593) (lf 115454224154657) (lf 13892968593) (lf 13892968593)) (node (lf 8120639541) (lf 8707809035685718540300) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 115456640434214) (lf 16711885015) (lf 16711885015)) (lf 3490125)) (node (node (lf 12550660243) (lf 1157559260491448428) (lf 12550660243) (lf 12550660243)) (node (lf 8523341871) (lf 97864454127636) (lf 8523341871) (lf 8523341871)) (node (lf 778273) (lf 945853785665323058) (lf 778273) (lf 778273)) (lf 9371864809538799108124)) (node (node (lf 1400875) (lf 765686706262556680) (lf 1400875) (lf 1400875)) (node (lf 972891882211803272) (lf 7748434234160559046678) (lf 972891882211803272) (lf 972891882211803272)) (lf 68177774944340) (lf 8855337975369133785142)) (node (node (lf 16174686381) (lf 945832893064839180) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 882795693897973796) (lf 14027432137) (lf 14027432137)) (lf 69826975227967) (lf 738667307118895116)))) (node (node (node (node (lf 2751668233) (lf 141303082745876) (lf 2751668233) (lf 2751668233)) (node (lf 64324987412517) (lf 7748371178268217606156) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369429) (lf 90167873175588) (lf 48933972369429) (lf 48933972369429)) (lf 3375377)) (node (node (lf 1237139) (lf 141298653577258) (lf 1237139) (lf 1237139)) (node (lf 11585104751533025091634) (lf 82470754238484) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853195) (lf 8707664936990316838954) (lf 14832853195) (lf 14832853195)) (lf 3457393)) (node (node (lf 1564831) (lf 8707493781512778776584) (lf 1564831) (lf 1564831)) (node (lf 1548465) (lf 7382827028) (lf 1548465) (lf 1548465)) (node (lf 65978214719560) (lf 107760059220036) (lf 65978214719560) (lf 65978214719560)) (lf 9371783751342576058408)) (node (node (lf 59926672416781) (lf 7453286321284087955464) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 909809596020375574) (lf 59928820162573) (lf 59928820162573)) (lf 66528440393833) (lf 9371909869724328706120))) (node (node (node (lf 900812294115631236) (lf 1157554856673509398) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1098981675520925874) (lf 6567806579146423091212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9003002018649834406084) (lf 882803388063301670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3359007)) (node (node (lf 5838675991) (lf 141300398358596) (lf 5838675991) (lf 5838675991)) (node (lf 16845856947) (lf 93461307244564) (lf 16845856947) (lf 16845856947)) (node (lf 8389369941) (lf 909820591136653354) (lf 8389369941) (lf 8389369941)) (lf 3383707)) (node (node (lf 99517145063557) (lf 1098953083653881864) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 8707601875600417259542) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957301805228) (lf 1062964968700084306) (lf 131957301805228) (lf 131957301805228)) (lf 9371756733043346669614)) (node (node (lf 103915460010125) (lf 7748542312855034740744) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 765702099425345572) (lf 130305886822541) (lf 130305886822541)) (lf 69277555056730) (lf 9372081014206750490710))) (node (node (node (lf 112711552868493) (lf 141298250874916) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957911) (lf 7748515293456293724172) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917878962176150) (lf 1126007667169984550) (lf 999917878962176150) (lf 999917878962176150)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 141301337882706) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 1062942977795899412) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 9002893911361545863218) (lf 8523604059) (lf 8523604059)) (lf 9371720692151699734552)) (node (node (lf 57727112224777) (lf 738665108229881864) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 6567806584643981230102) (lf 48933166948361) (lf 48933166948361)) (lf 111225898279995991730552880) (lf 9371909858729212428340)) (node (node (lf 3288703017) (lf 1062924286232985608) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 765702104525652004) (lf 5436465229) (lf 5436465229)) (lf 114852675792889672658288700) (lf 74769341095944))) (node (node (node (lf 13825851536) (lf 6979633185) (lf 13825851536) (lf 13825851536)) (node (lf 12416639145) (lf 76973196771340) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 134148204068902) (lf 14564368537) (lf 14564368537)) (lf 3391829)) (node (node (lf 102265185861778) (lf 141303619682414) (lf 102265185861778) (lf 102265185861778)) (node (lf 17114325179) (lf 107759119400980) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 97863917699122) (lf 1827033) (lf 1827033)) (lf 9372062967922403770396)) (node (node (lf 3892674603) (lf 945830694041731080) (lf 3892674603) (lf 3892674603)) (node (lf 6040420427) (lf 9002812831175090257942) (lf 6040420427) (lf 6040420427)) (lf 136905641074869) (lf 7896134305132256542774)) (node (node (lf 1466419) (lf 1098955282677137420) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 882795694837497892) (lf 14027399313) (lf 14027399313)) (lf 2105473) (lf 76974471299084))))) (node (node (node (node (node (lf 11074084997) (lf 141296640262156) (lf 11074084997) (lf 11074084997)) (node (lf 102816619602099) (lf 6567716507153875517452) (lf 102816619602099) (lf 102816619602099)) (node (lf 6040485971) (lf 9002920925262728740900) (lf 6040485971) (lf 6040485971)) (lf 2105599)) (node (node (lf 10035244966473436856328) (lf 141303082745894) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16711622837) (lf 76973733691404) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 129750291808294) (lf 51133398278219) (lf 51133398278219)) (lf 3391835)) (node (node (lf 1286173) (lf 141304022384758) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 945866977925742612) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 7748542345840383574084) (lf 2105565) (lf 2105565)) (lf 9372026940224896368670)) (node (node (lf 12483657899) (lf 74774709846024) (lf 12483657899) (lf 12483657899)) (node (lf 14631403723) (lf 882787997316579350) (lf 14631403723) (lf 14631403723)) (lf 138554908508340) (lf 9371909859828724056118))) (node (node (node (lf 40134926082057) (lf 82465922490390) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593337380) (lf 765688905285812236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 1125990074984284196) (lf 64327135158293) (lf 64327135158293)) (lf 3522833)) (node (node (lf 14161436819) (lf 909824989921361970) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 765702099425329172) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 882798992432857130) (lf 138003676356811) (lf 138003676356811)) (lf 3424633)) (node (node (lf 1319071) (lf 675614712372822024) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 1126029657402867732) (lf 1450145) (lf 1450145)) (node (lf 68727060930637) (lf 1062960569982451786) (lf 68727060930637) (lf 68727060930637)) (lf 9372062974519473537064)) (node (node (lf 90673421238059478307602444) (lf 9002812823478508863496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 945838393039405078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 113643749955258445950812216) (lf 9371927886321861476428))) (node (node (node (lf 42333143965709) (lf 141297311465494) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 9002776796880513089548) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254355) (lf 97863917256742) (lf 65426915254355) (lf 65426915254355)) (lf 3375405)) (node (node (lf 100615985504407) (lf 1157559257807093828) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 6979633172) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 9002956957358282653738) (lf 14832853197) (lf 14832853197)) (lf 9371702673355143708688)) (node (node (lf 98967322140804) (lf 6272568599774962565128) (lf 98967322140804) (lf 98967322140804)) (node (lf 116561655931012) (lf 765694402843951126) (lf 116561655931012) (lf 116561655931012)) (lf 69826438094895) (lf 8855274920576303972398)) (node (node (lf 8707709976289488486540) (lf 909801899438981128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 90166933110820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139654890217690) (lf 9372081032898448162936))) (node (node (node (lf 918820095555379332) (lf 93469293232166) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101167352135830) (lf 882782500697964556) (lf 101167352135830) (lf 101167352135830)) (node (lf 5973401625) (lf 1098989367538040870) (lf 5973401625) (lf 5973401625)) (lf 3547567)) (node (node (lf 972878685320454294) (lf 141301337997394) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091037) (lf 882803388063301652) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 8707773027779420438578) (lf 14967070927) (lf 14967070927)) (lf 9371909843336049639448)) (node (node (lf 101716168319113) (lf 7748371176069194350600) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 8707628897198181531670) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140753663295664) (lf 7527109351664846848054)) (node (node (lf 7583703057) (lf 675616911396077580) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 801730900605157412) (lf 7583965257) (lf 7583965257)) (lf 139105067180221) (lf 1157540562082611208)))) (node (node (node (node (lf 13221798021) (lf 141297310679060) (lf 13221798021) (lf 13221798021)) (node (lf 102266662445202) (lf 9002686724887965515788) (lf 102266662445202) (lf 102266662445202)) (node (lf 120410819158163) (lf 8707809048879858073636) (lf 120410819158163) (lf 120410819158163)) (lf 3416479)) (node (node (lf 9731940489) (lf 8658010150) (lf 9731940489) (lf 9731940489)) (node (lf 9150418326558640242840) (lf 765694402843820052) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694859) (lf 137447141654566) (lf 67626072694859) (lf 67626072694859)) (lf 3440993)) (node (node (lf 990895282853224588) (lf 630578717172793352) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 1098989367538040852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 909834884787814468) (lf 2105553) (lf 2105553)) (lf 9371729708147047514152)) (node (node (lf 59926672416811) (lf 7453250292487068925960) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 882787998256103446) (lf 59928820162635) (lf 59928820162635)) (lf 66528440148023) (lf 9372062982216054931510))) (node (node (node (lf 110511187370117) (lf 1157518572789252118) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915996995749) (lf 945832893064986636) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 945849385739436070) (lf 119311307530437) (lf 119311307530437)) (lf 3490073)) (node (node (lf 46732801187861) (lf 1157554858552557618) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325107) (lf 945846087204503572) (lf 12819325107) (lf 12819325107)) (node (lf 16846119123) (lf 882798993372381226) (lf 16846119123) (lf 16846119123)) (lf 3391869)) (node (node (lf 1351717) (lf 801715503818244104) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 738672804811276310) (lf 1613893) (lf 1613893)) (node (lf 68177238007884) (lf 1062960570653573194) (lf 68177238007884) (lf 68177238007884)) (lf 9371846803936382615596)) (node (node (lf 95119232770189) (lf 7748515291257270468616) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1062931983351250966) (lf 130305886871749) (lf 130305886871749)) (lf 140754200461528) (lf 9372026966613175435342))) (node (node (node (lf 41783321034765) (lf 90168610832420) (lf 41783321034765) (lf 41783321034765)) (node (lf 34638307680295) (lf 7748434228663000907788) (lf 34638307680295) (lf 34638307680295)) (node (lf 12617996333166656897046) (lf 909834881834975270) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3375413)) (node (node (lf 963857191877664914) (lf 141300801011786) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 7919157268) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1098971775352291370) (lf 16980353237) (lf 16980353237)) (lf 9371864802941729341456)) (node (node (lf 3691372583) (lf 7748308125674411048968) (lf 3691372583) (lf 3691372583)) (node (lf 1761481) (lf 945838390623125526) (lf 1761481) (lf 1761481)) (lf 69276682272814) (lf 9371927869829187059758)) (node (node (lf 61026049810471) (lf 945830695921139720) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504262754990161999) (lf 90167872634916) (lf 1504262754990161999) (lf 1504262754990161999)) (lf 139654822838458) (lf 1157502079175065608))) (node (node (node (lf 7527046286980976582788) (lf 107756703236129) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655833) (lf 909804098462236684) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 1062964968028782630) (lf 8120901657) (lf 8120901657)) (lf 3490121)) (node (node (lf 12550660253) (lf 17247944808) (lf 12550660253) (lf 12550660253)) (node (lf 8523341883) (lf 1062947375842476052) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 9224281861844227407922) (lf 17114587295) (lf 17114587295)) (lf 9371720694350722990108)) (node (node (lf 101166412497032) (lf 9002749773083725561864) (lf 101166412497032) (lf 101166412497032)) (node (lf 14027399305) (lf 9224137731262988501014) (lf 14027399305) (lf 14027399305)) (lf 68727597867061) (lf 9150422830154240180278)) (node (node (lf 16174686383) (lf 801717702841499660) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 9224173767756588924964) (lf 14027448521) (lf 14027448521)) (lf 9445872510601273245884) (lf 141296371941384)))) (node (node (node (node (lf 319511) (lf 141300398063636) (lf 319511) (lf 319511)) (node (lf 31339638579221) (lf 6272631652368769122316) (lf 31339638579221) (lf 31339638579221)) (node (lf 119861130453138) (lf 9224317882944665042980) (lf 119861130453138) (lf 119861130453138)) (lf 3547567)) (node (node (lf 14026940553) (lf 1157522972178006058) (lf 14026940553) (lf 14026940553)) (node (lf 34638576115755) (lf 945838390622994452) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003542139091) (lf 7231925411090868355114) (lf 138003542139091) (lf 138003542139091)) (lf 3539297)) (node (node (lf 1288081174635479071) (lf 7453115184498247565320) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1564833) (lf 1062964968028782612) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 9002956971651933814852) (lf 66528037642281) (lf 66528037642281)) (lf 8855256902879259574312)) (node (node (lf 59927477723179) (lf 765686711362863112) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625469003) (lf 8707773012386257649686) (lf 59929625469003) (lf 59929625469003)) (lf 65978684325942) (lf 9372062984415078187066))) (node (node (node (lf 110512261243017) (lf 909809593067249686) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702859460773) (lf 1098955282677284876) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 1098971775351734310) (lf 134704470319301) (lf 134704470319301)) (lf 3440925)) (node (node (lf 46182978256917) (lf 1157562555134066738) (lf 46182978256917) (lf 46182978256917)) (node (lf 16845889723) (lf 1098968476816801812) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 8707773023381373927466) (lf 6241869901) (lf 6241869901)) (lf 3506557)) (node (node (lf 3489988645) (lf 74773770174472) (lf 3489988645) (lf 3489988645)) (node (lf 5637734469) (lf 7453223278585886048278) (lf 5637734469) (lf 5637734469)) (node (lf 139104127393965) (lf 1098993765584797778) (lf 139104127393965) (lf 139104127393965)) (lf 9372026947921477763116)) (node (node (lf 97318390243469) (lf 9002893888271801679880) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1098960780370280470) (lf 114912724033677) (lf 114912724033677)) (lf 69827377979483) (lf 9372081013107238862932))) (node (node (node (lf 95117487743109) (lf 945846087204503585) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633258007) (lf 9002812825677532119052) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038163) (lf 107759522054182) (lf 14967038163) (lf 14967038163)) (lf 3391803)) (node (node (lf 13745439023113) (lf 1126010965704917025) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 909820588183601172) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 882803390479368242) (lf 16980353181) (lf 16980353181)) (lf 9372080975723843518480)) (node (node (lf 57727112241189) (lf 9002686722688942260232) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 1098960780235423766) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695761) (lf 9371765743541136310324)) (node (node (lf 104465417232554) (lf 1062924286098735112) (lf 104465417232554) (lf 104465417232554)) (node (lf 1695947) (lf 7453250307880231714852) (lf 1695947) (lf 1695947)) (lf 68727329366077) (lf 725162012505718792))) (node (node (node (lf 13892968607) (lf 115459526115366) (lf 13892968607) (lf 13892968607)) (node (lf 8120639529) (lf 945832894944395276) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 1126015363751493670) (lf 14564384921) (lf 14564384921)) (lf 3359055)) (node (node (lf 14698143891) (lf 141303082827884) (lf 14698143891) (lf 14698143891)) (node (lf 12819325111) (lf 1125997771565187092) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 9002956961756329164850) (lf 761937) (lf 761937)) (lf 9371900838335818137628)) (node (node (lf 32438747504683) (lf 801715503818391560) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 801723204023762966) (lf 1663051) (lf 1663051)) (lf 68177774944308) (lf 9150485880549023481910)) (node (node (lf 11879653521) (lf 76972793430028) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 8707745998485074772004) (lf 16174948557) (lf 16174948557)) (lf 115457138711704186634616894) (lf 738678858970333196)))) (node (node (node (node (lf 4899151881) (lf 17247879188) (lf 4899151881) (lf 4899151881)) (node (lf 64324987412501) (lf 738667311682322444) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 1125990074984235044) (lf 51132995625029) (lf 51132995625029)) (lf 3408145)) (node (node (lf 12013723795) (lf 1157559256062263338) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751533025091626) (lf 1098960780235292692) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16846135515) (lf 9002812842170206535722) (lf 16846135515) (lf 16846135515)) (lf 3482023)) (node (node (lf 1826975) (lf 630578722004631560) (lf 1826975) (lf 1826975)) (node (lf 2105533) (lf 134148204068884) (lf 2105533) (lf 2105533)) (node (lf 65978214719528) (lf 1126007667170279492) (lf 65978214719528) (lf 65978214719528)) (lf 9371846801737359360040)) (node (node (lf 33538124849165) (lf 7748434226463977652232) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468997) (lf 945838392099880982) (lf 59929625468997) (lf 59929625468997)) (lf 66528440393785) (lf 9372026963314640552008))) (node (node (node (lf 900812294652502148) (lf 141297311399958) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098979476296319140) (lf 7231889365801174908940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 990910679573217476) (lf 909824986230177830) (lf 990910679573217476) (lf 990910679573217476)) (lf 3408159)) (node (node (lf 47832447000599) (lf 1157554859760517188) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856939) (lf 97859890626580) (lf 16845856939) (lf 16845856939)) (node (lf 8389369933) (lf 9224281857446180896810) (lf 8389369933) (lf 8389369933)) (lf 3408255)) (node (node (lf 99517413499013) (lf 74774709698568) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 738672809643114518) (lf 117111478853765) (lf 117111478853765)) (node (lf 138554371571884) (lf 1126015363751723090) (lf 138554371571884) (lf 138554371571884)) (lf 6863008546213539004462)) (node (node (lf 130304812884133) (lf 909801898499457032) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 801730896981180452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69277555056698) (lf 9372026973210245202010))) (node (node (node (lf 95118293049477) (lf 1157554857613033508) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841239) (lf 882782499758440460) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 945866977925742630) (lf 1777753) (lf 1777753)) (lf 3440961)) (node (node (lf 84628054252200188107194376) (lf 1157554860700041298) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 93465870680084) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 882803391418892338) (lf 6376087583) (lf 6376087583)) (lf 9371765728147973521432)) (node (node (lf 57728185999369) (lf 6272631650169745866760) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 7231889371298733047830) (lf 57729259970569) (lf 57729259970569)) (lf 111225898279994892218925104) (lf 9372026952319524274228)) (node (node (lf 3288702993) (lf 9003074032256896827400) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 9224137738959569895460) (lf 5436465225) (lf 5436465225)) (lf 114852675792889672121417788) (lf 88519813152776))) (node (node (node (lf 113261375897744) (lf 8657895462) (lf 113261375897744) (lf 113261375897744)) (node (lf 12416639129) (lf 1098955282677825548) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 7919697958) (lf 16711885001) (lf 16711885001)) (lf 3424597)) (node (node (lf 119857371906194) (lf 17247944814) (lf 119857371906194) (lf 119857371906194)) (node (lf 12819292335) (lf 1062957271447273492) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 1098976173398753330) (lf 1827025) (lf 1827025)) (lf 9372080982320913285148)) (node (node (lf 3892690987) (lf 74773770321928) (lf 3892690987) (lf 3892690987)) (node (lf 6040436811) (lf 801723204963287062) (lf 6040436811) (lf 6040436811)) (lf 139104664330421) (lf 9150512902146787754038)) (node (node (lf 32439284441139) (lf 1125976880844013580) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 9224254832549881741348) (lf 16174948497) (lf 16174948497)) (lf 1056895) (lf 1157522970164740108))))))
set_option maxRecDepth 524288 in
private def p26925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd436680370dbe00c46ec81330a1e141c0d28dd5078d0696303860d0f1a0fac09181330c121e442fe8043011a187c30786350c921abc6e886f300c61cb400180a5014603c429482d1034a373445787730536176a6e8c6090c0e1e4426182d302151ace09986070c1a1e3430487910a1e141c6ee85290a4e1cb43bd86b31bbe37441e3804300ba018c36686f3024a079c26182d3061a187c307863502151ace303860b0f1e1434195832504f2376c3594ddf8c0e182c3c787830c121e442b68ddf0b021fb26efc6070c161e3c3c1846b0c121e442b685fd0b561aac30986430d4e1844310860d0f1a3774293877b0a521cb40998329063e376418681c9025e23b40b1858902761c6a186c04300ba1b34092830c9bbb04cc4744ddb84ee09e438d80370dbd37660f281e70e3600d43664dd78a1a0cac19280ea9ba304cc303860d0f1a18243c8833b1b9f1dec29388e8861b0fac04641338c0e182c3c7860d0c121434283853902660c34235846d0f061de419d843e887b0b342f0430d8266183430485390a76181c283832b063e373418686f300c6043a186c43d0a4a181c305878f0c1a1e3430487910bfa1434195832509860b4c2f08dc30d5e0c3413b82790c1e1c6c36f869901d6157c01b83e70ef13736303860b0f1e18243c8850d0a0e15ac2b684410f05370e16984c30b561784471c6a509ef1ac435741338c1a182429c853b087a1494303860b0f1e1e343c885fd0a0e0cac18f81330e3609dc0f28dc31b9a16ac35286a70c1e1844357869b0abe13dc1f585e10d9a0b4c02e88e29b9b181c305878f0a1a0cac192846508d611b423787870f061de436f840d01d600bc0014dc38c1a182429d818b087a181c305878f0f220c9418f856b0ade1d5c11e8243014e08446b8829102fa22626cbc4bd0d9a0084359c0eb0dbd12f6287832b0652017404d41338c1a182429d818b087a182c0a984bd0b06084c09d8132897b181c30686090a760c9418f84bd0ca7374c3ab41338266217225ec6070c161e3c304843d0f2215bc476443d8c0e182c3c7860d0f1a182428b871b1b9a12f4303860b0f1e18243c8860d0f1a145c38d83250a76365c3ab856f1b8610f225ec43d0c0e18343c6860b0f1e14543bc85170e36029c106860d0c120ca4192853b027605cc0188002887b181c306878d0c161e3c28a87790a2e1c6c29286090f2217f419483251b9e37440fe853b0a7210f419d87830ada12f46ea8173025e04ec3ab82cd04ea089c2f086530d521aca6eac6070c161e3c306878d0a2a0db43bc443d8c0e18343c6860b0f1e145c38d8325063e10f46e9c13b048518c630b86309ba3373c303860d0f1a182c3c785150ef2145c38d85250c121e442fe850706560c9418f853b0a72365c3ab856f059a10f419783bd06761e0c23584bd0bc21acc308867f085a02bc471c10f0de510f6303860b0f1e18243c887570ade238c2868507087a231c3c184251041373e303860d0f1a182c3c785170e3618246e6c53b0c16182419483250b0604ec0b54dcb86761602411c8230b3a206a6e4c0a30005371e19a88c690bf226c404819310bd371630686090a75227e283832b063e043a432c6070a0e0cac192831f1042043c37980031b8a2194121889f0eae086c45982b904113716303850d06560c946b380070f0603ac05586de913f227c406860706520c7c43281c303261cb26e1cdb90c0e1434283832b064a0c7c6e180071ace002c0758821021e1e0c36f80ab0de5370e4598607064a0c7c432823b0eae086c4104dc1857a028c1084dbf913623cc0e788869b7b0af407e40ff823603fa6ddc50f0a1a003400283749b7302940014db7844a04e26dac60d0c1214e26d9c60709da144a6d7c0f1000517de2ff84b50b7613e42fb86bb0d1536a623c84409007139c6d78da890032004401832c9b630cec26683be8ad318342b44daf898a131c1a44dad8cba0c3a6d5c5510a9936a61f7836b0a25369e09d81729b4b094c5674da38c2e1a5a6d0c6110d4d1a4e27c86350d621a3233ac6150d2613e2326c4bf0a5a069c1d3864d0d2a19d235dc6bd0d75367e35886509b3b140c1ba4d9b83e20b7409d81c281d304ac074850d0659366608682290c6e1aa43294d9782760b7411d489788f20fd444ac33b06e921a644b88950659219e4338869065903a609580e89b2b1af432a469d85760622330c30f0d3a1a7c3304d938c0218142984d918d621a626c7c4f90d0a1af434546818d7a1a026c6c6bd0ced362e28785070006002400283c69b130ca418f800f001a07226c3c3c906fd361600381449b070024001478b8c1a182c28c851b0f1536061c583389aff00341d883489afb108c2034d7b884e101a6b8c60d0c1235c26bcc419080d35de00783489aeb15cc2034d738c1a182c30486070f8615bc3e24d71836214ea3bfc60d0c16181c3c7878b0a861dfa3bec5430ef935be0e7817a9adb0ebc29c4d6b82ae04da6b4c2551ac5359e2868507001e110a6b2c00f028d358e12988469ac310dc2c04d5f84aa08126aec60b0c120c9418f82390b05356e10f82029ab316443a94d578c16182411985829aab00340014d5387260df26a8c08f00f9353e0a981509a9b027c0014d4b800a000a6a4c45b082d20fe41f81cf105d351e0e7817e90f723840e7887a9a8b0f9c0f285190ab9) (q (ReplayFast.packedGroup 6 0x84c20c864511ba10dc19c88bc8c8b18243038203080e0a442dc85c911e1188e23285aa8bb7029422045d98c6a1ac4315430d88de370a039c329063e000c09f8005039101be083818b0a520114037880880e301c42b58063017601cc05f826f0d66076c1868d570146084415c80030bb21fbc12d87e28bb30ca418f800503861834304853b11ee096c443430d81720c9418f8239061a36e4306860b0c0e17f428685070a0210fc22e832f0f721eec28a85d58b560d9c355855b8d3e19b20edc60b0c12160a038c063017601cc05f807103b6183430586090c0e1c2c38387090e0614542b688ec83b7018c05d80bf00e601c43038325063e076c05180ed047a156c37b80a90eb5156e05680ab0de1076e192831f03b6090c001830d827e001c6e287ea83b7018c05d80bf00e601c40ed860b0c0e0c343da80ad0ec10c362fe851511da156c2af869b0c2219ac1b241db8c1a181c283832b064a0c7c3d980ad01561d7c37d8243021e03b4099c00b000501ce306860707ce0fa41ef87070da601cc3d740718a1a141c221844104de04cc28685070886110430686070a1e0cac19480710e0a1c1c20681e70d8a000c6aa8009013501c6286850708860cbc220860d0c16181c052830d06ce19b430986ab0baa1f0c0ed81e70ea601c436a45d58a1a141c22080a50c1a181c2fe8325063e16ac2ad8d730ebe090c6b380028ab7182430381db03c207940f3855b0ade1b5c03887548ab7181c192831f0ab601c436586c91ba61b1a2adc607064a0c7c39e872b1ba61c3a099c32f0266183430586070bfa1c1c384851506ce157c33586a90d3504ce201832f04de048c306860b0c12181c2fe80a5061a0d9c334866b0cda186430886130d0a188434d86ab0116157c36987c50f861ee409980730b56102c2ea85d90f5e1efc26d8490861b18343038329064a156c28a851b061a1c922adc60d0c16181c19483250f861464393830d8006003c0048172834b0ca4192816b02e2058e0038002826709bc091860d0c0e17f4310865f01160c3c36982f100e21d42031c60d0c16182430385fd0a1a141c3c8878d0f1e06943bc83e708da14542ad862300c61cb40f085290abe1a6c308866b0266058c1b341338266010c30387810dbe06943bc850f06560ca400d802301361b32099c6070c1a1e340d2877907ce182c3c785150c121e44031872d0a5217f40f0855f0d32183c3248623026623d42b7875705a20c9418f81a7025e090a031c6070c1a1e34305878f034a1de428a81330c121e440318dce82c70cbc22140638c0e1e0436f81230c1a1e343c181630086018c02e86f30d9a079c186861f0c1e18d46e841638f06181c305878f0c121e442ed856f0eae1e0436f82790c1a1e340d287790a2a11b41f381330a1e141c194831f078e0724197812f02760d9c38d867103ca058c30bc6170c89176e303860b0f1e1e0436f82790c4618343c681a50ef2145423683e7026618243c885fd0a1e141c47a85ab0a4e1aac3bd86130cda1e0c1b385db065e0f1a3c1c6070f021b7c0d287790036008c25e86cc8f03188c09987810ab61434283832b064a110c22080e71b12028400147818c0e18343c6860b0f1e06943bc8515026618243c8872d0a5223a22edc0430c0e18343c6860b0f1e06943bc851508da0f9c2fe82790b561a9c30885db02461884379805b0d9a079c04645db8086181c306878d0c161e3c0d287790a2a11b430487910bfa370c2ed85270d9a01743bd46538a1a0cac1928d4d01cd188e303860d0f1a18243c881330c161e3c0d287790a2a23a4293877b0a521cb42b5846d0a1a0cac192831f0c46010c02e86cd0bb6160c13b82790e361b7c09d80eb01ce08e404f8d8a8c47181c306878d0c161e3c0d287790a2a206c3048791026623a4293877b0a521cb4286850706560ca4192831f0392043c37986230dbe03ac0738643813a362a311c12f0c0e18343c6860b0f1e06943bc851508da17f413c80a90b561d5c355813b0c261c6c32181e5004e058a2adc6070c161e3c0d286090f221e0c2b6855b068e000400686b310c9156e30486070f22182c3c787830ada18343c681a50ef21454099850f0a0e0c9418f855b0ef60f1c02186b311ea14a4396805d0d9a188c13b82750ca61c6a2adc527066222fa0d2c1330c0e18343c686090f22156c3bd8527034a006c305878f06520c94474851702e21c6a2adc1a50036143c28688950c0e18343c6855b0e36069400d86090f22143419583250f0214a46cb872c8f03182430387910c161e3c3c1856d02661acc47a4773813a000a359c60b0c1216022edc6070c1a1e341f581e7024a182c3c785fd0bb5188e30486070f2218343c683eb03ce0494305878f0bfa15b423585db8b561a9c30886210111156e0d2801b06520c940b841a58266181c305878f0c1a1e3430487910a1e143419483250d66145c38d81a50fd60dd40b985290a4e1cb43bd813b06761d5c2c4856f0fd90696303860d0f1a182c3c786b30a2e1c6c09986090f2217f46ec8ddb006e00d436f86cd024611bc1f581a50ef612fc29385db0086023430f86210c46189430786110c261854339862d0d221a841d280dd09f2156c1e6878106961e1c22688f68bb7181c306878d0c121e4429381331012011c44f86f2834b181c306878d0c161e3c35985170e36) (ReplayFast.packedGroup 6 0x1ba413a86090f8a15bc35285fd0a1a0cac19285a70b5603ac07386f50006030e303860b0c1a1f0c06280c30f72163c03146f5805e00b432346df84ea048423780a901b5192641188208c5b182c3048d608c430c3c06e865f010f1aa43164039810e1dcc04386070c1a1b7c3748325063e00e400186210c921034379c0a304791036306860b0c12181c2868501064a0c646ab82610b02018c05f87b9081a1172324c60d0c161824303875f0b061824303860d0f8a182c3e1856f0c911886303860d010e000c30487c50c161f0c310875f0ade1bcc324c0a30c911bce043800303b61886192831f014608e20b4c325063e090a043c6df06520c94005800502d236ec0d340398dea181c305860d0f861b7c374827908de048c0218329064a1bcc00d8005011e037436980390c5a18440b58621035e021c0ef87368de71f64416860d0c0e0ca4192883b02e21bca37ac82d0c1a181c37a883f0ea11bd6194831903ad1bce0ac87248de3029c11e46e38246037c046862d0d52188236fc6c5013a000c366c50d06560c9400280ea8d970274362c32b064a143407346938d26042a35ac6ad0c5f1a5431746b38c1a18241c58538821b0b4c086443d8ade10f2324c8b311160c9418c884104c2016a323c60d0c0e191c28a86488c8f183430386470f3d19ae19483251b4d071628b81c48cbb20f445783250632099447b865584ae018a278c50d0a02117427880888c330c9418c826289e3183430586070c3101be30686090c0e01bc27887c48ca3123c204464b915e23dc19283190d65192628d87248c8f145c38f46458dd6163c373461f8c12181c30587c70c1a1f14287850d06ea1e8c28a80230fd1186630985270f86163c3dc46138c16182430387c70b1e1ef2278c52b0e7501be306860700dd069e306860b0c0e1f0c37487250f3e146c01387e8811322d46b1889080df149c296873680b7094c031405780b636d430586070f5618343d48329063e01bc0e480890e42145c0d38dbb000a015c3cd87e9004a1b3a0d3c0030146069a0e2c0210fd1069e30586070f5618343d480890e42145c456805b10ba0c9418f881b0472069a044c05b1b6a01bc18f83290392181c30587ab0c1a1ea41928173000a02243cd8515038a22b43298226838b016c192831f03fa08e40e24227811e00ea0e2c05b065201bc19281730c16181c3d5860d0f5202243cd851510ba1d6410d881a834f086c3ac40899b6a0c7c194805b0392001430380030086006c0e281750c161eac30487ad0c1a1ea41928319006a00dc36780670dc604940f383eb011a11bc13c861d0c42186430886550c5a037405c80a31b5e03cc11c82650f261e9c3ac8063059207fc2dc82a080df016c6da86070c161eac30487ad0c1a1ea419483250e6214a447485150a2e1e6c3908173006a00c4367806f0dea01a444f405b8cd6002c02d81450112069c6ab866b035e084c30586070f5618343d4805b0e42145c30487ad115a160420c82270b8e191425788dc844f22b444c8607063e0c6447882c105361e4a0d3c66b035e062c30586070f5618343d4805b0e42145c6da86090f5a069c44c88e90ba623c430486070b920786148817c834f182c30387ab0c1a1ea402d87210a2e23b2044c05b0cd6002c0a3405b8cd6010c09786070c161eac30487ad0c1a1ea42fe805b0f360f9c28a80890e6204ec3ac856f03b623b2044c1e10a520b440d3855f1b22192202dc66b008604bc30386090f5a18343d4805b003600d4367812503ce0fac046861f0c1e1924044875902761cc429482d1034d0226303805b006e1b8c01a86cf0c161eac30487ad0ade022202dc66b0016181c30587ab0c121eb42868507064a0c7c02d856b0ade15b43ac87a50227110411e80a70005016e335800b008604bc30586070f5618243d6850d06560c9411386cf00b61bd403684c305a604ec3ac8275022602a436241138242366202dc32b0cd6010c0978db50c0e18243d6860d0f5217f4286832500b61cc40f0852905a21f243f581a70c8e192c30c86130c7a1ad4075881d0bc21b8c06b84f1107a044c08d8700844f19ac0058083044e04ec03442278c0e143419583250eb21b14044c60b0c0e1eac13a86090f5a0b34335800b025e0c9418c808901521bd432e860f0ca2089c0fe8daf00061e4c04e81ff04ca018a32ec60b0c0e1eac13a86090f5a0b3430687a903ce04942fe865d061e36bc001879301da0bb438040898c16181c3d582750c121eb4166860d0f520fac0f381250cd6010c09782290ca2183c30f80888cd704bc30586070f5618243d6860d0f52141c1958329064a0c7c33585150a2e1e6c39086c70d9e1b3409286cb02761d64166810f0dea05c413a801b006e1b8c23780a901be08a46cf862a8d97181c30587ab0c1a1ea433585150f36145c39086c70d9e36d430487ad0a0e0cac18f87310a52202402286ca8d9b181c30587ab0c1a1ea433585150f36145c39086c70d9e36d430487ad0a0e0cac18f856f0eb204ec09e873100de1b2e08786f48d8f143c1958329006a026a362c0eb0dc51ace443866d84c60954031466b863e36d419486070c1a1ea430487ad11d214a439881c70c161eac33588ed0ade174c33688f08d5708042c784048cdb182430385c905220aec10188ac8cd7181c30487ad0c16355c45685830b02))) (q (q (ReplayFast.packedGroup 6 0xc9418f83190b56169c2f085250786015c03781c902761c9428d8337019220344008d57086e1ffc3558804819300e405d860d0c0e141c28785250786015c18f832900de0724003860b0f8605a4374846f00ea02e430487c5098604842fe850d0a020e7400184f9014a113406440df8242037a062c6070c1618343e186090f8a01d405c82d3098614341958325022102ee03a80b90c12181c30687c505a6130c30587c30a1a0cac19280c5003602ec3d98111822211ac09082790156037e06f85d9021102ee062860d0c0e0f943df84ad00ea143428380bb1b0610fa05dc0b90c1a181c286832b064a028c07b80e70e0e02ec37440c58c1a181c1f287bf00ea02e41948325063e0c6407486e9018a028c07b8707017702ec205c26100c503163068607018a102c3d940c58c0e182c30687c306520c6418f832500ea02e407486e904f211bc287832b0072026c36986090f8a0b4c26181210a1a15b405580c50212183c31b862b0c22037c33f8023085a1e7c19783748817000c20c86070c1a0ca418c831f064a01d405c80e90dd2143c195803901361b4c1f287bf095a102c3cf8023080e1f9a205c50d0a0e0cfc21f43e5890a0bce1eb838884c30c9418c826082d301d405c86c48223039c374410d8816117206dc8e30b4d032622e87b881870c7c19481c30c1a182402b854100de217a03ac6090c0e18343e282d30986182c3e185fd064a0c7c061860f0d5e01d40648525087a17843af856b0485032606d80c30c1e00e430686070a1e141c1e3810d0222362c06280c90f660cec3cf4111807202743f9410d821a181c3068039063e0ca403a81c90e6e143c06d832b008a068436988250c86026a086c6070c1a01d4061860f0d5e18243e282d30986182c3e185fd087a17843af856b02d1036e03a80390c1a181c194831f00ae36d40e4873700de012c40440758c12183406d85390c1a181c30487c50c161f0c16980c30c1e1abc26185fd01b614942f0856d0f6615ac03a850d0a0e0cec22140db80ea036c061860f0cfa1824303860d0f8a130c01c860b0f86143c283810d078e0cbc19d87b30ada11ac21680ab0dd21b2c6c5410d8186183c06d810d000e183430386090f8a182c3e1850d0a0e0c9418f81110ad615bc089875e8223036c061860f021a18d408886090c0e18343e2827585a6130c0efc1210215044630486070c1a1f1402b82d30186183c35784c30bfa178420c80db000e0e640018111070a0e1c1e48485081e152420388e08223027441c410d80ae001c35786090c0e18343e282d30986182c3e185fd0f6615b423585e1022219f431a84c3024204341d1842c8223183430380ab04e901d606d80070186183c35786090c0e18343e282d3098600e430587c30bfa143c283879f00ea1ecc2b685e10a4a0d1c1e38057066201bc46385890276077a03ac0db000e181c306811103be01d43af80a904eb1ba4365800283bf036c003860d0c0e182c3e1864702331dcc41d407581b6001c061860f0d5e1824303860d0f8a0b4c26180390bfa143c286850706560c9409d8737023215ac2f0852500de015c1e1800303be06140c3809d01f6039c1c480750075077e061860f0c6a1824303860d0f8a0b4c2618121013a042c0cc882e823314342838325063e08f422080a70349044630486070c1a1f1416980c30c1e130c09086350211036e061860f0c12181c30687c50c161f0c088856b0ade1d7c08c80db0072181c306850f06520cac04d86d30c121f1426181210186183c31a81110ad6182c3e1856f0ebe0464086804700ae03143d9850d112904663068607018a1ecc2878329065600e404d86d30ce618243e284c30a1a141c192811901d6110c374832f0676015c02383e503be0e9a088c60d0c0e030c30780c50f66143c194832b0072026c36986af0c6a18243e282d3098617f428683250bc2149408880eb0dd202a43af811906ea0cec02b804703bf01bc3e7813b00421c9208cc6070c1a0cac192850d01d61ba4054875f0a1e0ca401c809b0da61e7c0d380c90276011439b41118c0e18342878329065600e404d86d30c121f1426181210a0e04340238057078e0cec06dc79f0c0e18342878329065600e404d86d30a1a0c9407587d500461ba2062c6070c1a143c194832b0072026c36986af0cfa18d430487c505a6130c090860b0f8617f4283856d08d6178429280c5021a10b4023832f078e015a062c60d0c0e1434195832501560312064c6070c1a143c194832b0072026c369850d064a1f3c01180c581d61ba2061c6090c0e18343e282d3024200e430587c30a1e143419583290c5603143af80c30dd211bc13c80dd01b6006c055809b0f661b4c01080230e4a1e7c064812f02761cdc022837503be0cbc19d805707ca1932064c329064a05ca061c50d06560c9407386070c1618343e180c90f7218fc09080c3061609c403180c70e0e138c08c40c38c0e1834062875f01921ee4303860d0bfa1a9430587c308ca14341958325063e03ac06180070dea090c2b585aa81870c94303860b0c1a1f0c23285fd063e000c32980c3047a15ac2d340c98c0e183406480cb0e0e018c179863f02420442016c02d0005031631f862b0c0e1834090860b0f861b7c37480c509e611943dc86c50192032c383806305e60462062c6070c1a182c3e1862b0dbe) (ReplayFast.packedGroup 6 0xdc01086d70e52010c0f383eb0a2e09dc04680470c4a116c34a87bd0d5a188a016c32b064a143430386090dda039c02b80490ec615ac30587c7007217f43d183e70a2a11b402380a1005a1ca40f282770b561a9c354869b0abe1494039806f1b161eb2016c6070c1200b437640478c12181c2868507087e011c3db40578c0e182437f81210ad6182c3e380390bfa0cac2868325065e18b403887a307ce145423688dd0176006c02b8367061609c413c86690cde1e4437686bd0d2a039c31e86ad0172032c06385a50f7a1c2c2248114817700e430486070c161f1c28a881b0656143c2868329064a03ac3f486ed0046035c36b883b013602a604e8d5480e3181c30480490ec6182c3e3803906561434192836d01d61bb4010800d00e201b433587290a2e206c3f480d7023101c630586091b95015e1f3851508da1752024c60b0c12084c2c14047903622f421288dc808b1c2c30486070c161f1c2868501064a0c6422e82650f7a018c2c780c1108d0086010860d0c12181c287850706560ca418f810f008a027402380570a8201c4024809b0236000c3038049001200a405f845b019d011e02380a880e3183430480bb00ad011e3058609064a0c7c06c80030682003c11c8588808b0084022806300e2011c054826101b3182c30480a30b020d04001404786560c9428680e7063e141c087860d0c12181c287832900ae1504037881d107a202402380bf0186026c3f580d70d81030e004836d068902fe03788df103a181c2868507087e22fc21286f700961cca038c0210c1a182431680a900ae15040378809117e0e54468805b895a0bca022c32b064a143407380210c0e091402280a50c5a02a402b806f00b61b74304860d0152150402b831f0a0e0cac087860700b6207432e883d1012355c06b80d9008e000c00880710d9200ac39740a98a1e141c6e283c680b7183430485410cba355c10882b90185011619583250a1a039c18f8507021e00842b580390c16181c280845d00b602a406d8529008a1bf405f86f881b7182c30387390e6a02fe2c7839c808b1434280845d0ad6008418f85070656043c19280e700b602a43058607008a1eec05f8dc5107902a630486070c260e743de404588de09bc09180390c0e17f428685070212130c169830d0156178428b85150d5e1adc30786150d4a18e42d3810b0b1e1cd43d887230f3a0114025843f0d8e0cec367405b8072182c30486070bfa1b7436d86eb0dda1b9c22682d1098609c4294846501b61782010c56b0c16182430385fd0a1a141c280832b06520c9418f8021038e070c292810f081e000c04e80a50152039c02d86db0dd61bb426182d30bc21abc30786a50816018c138845d0dce113423285a688170c7c19480210386103c001809d09e102a618f83290042070c2078003013a355c205831f0652070c6ab88351ad220b202dc31f065200840e18d57081e000c04e80a500b6141c195810f038e14942b580390c16182430385fd0a1a14042798063017e11743de87bb0df20c3405485170eba366c39144f3863e0ca40e184f19aae098202dc80f102a186402d88128213130c16985e10212138e35b86950c710c3613c830c881b143c28681db86ea0d4a010c50f0a1a141c280832b064a069c6ab81b10c32018c325840f00060274052840d01ce022422e8057078e076c09d844d004210f61b6803e8043181c287832b0652026c010843d0da1008630586070b1e02fc39386d500421f62226c60b0c0e191221ec0390c16181c3dd81c50e45103e09f81da881b027405284f0873b02fc42341a7863e141c195810f064a0c646ae80a3057203f41088169823609a2089c3d707090446015809a81d30d041df40df81423522064c51704ee19842af40c586da00f2042c0390c16181c3cb85170e39012602386c300961b22023c04700921bba03ac88111de095445640398c1a181c283832b063e00e403a810f0df501d601c86070c1a143c1958329064a0c7c18c80750172031404d80e90da61ba40428057008e1f3c06b87f0817715040378808810b181c305860d0f860ca418c831f064a01d405c80c501d21ba4287832b0072026c36980bb0c121f1404280c90ada15bc3d9875f1b621e7c0d380230f9e01146e9873681930214303860d06520c6418f832500ea02e406280e90dd21fb406b8820810b143c01c80bb0a0e0efc1e185250c0e182c30687c306520c6418f832500ea02e406280e90dd209e4237832b01361b4c30487c505a6130c09085fd0a1a14042b5862d0bc21abc307868d0d4a169c22e87b90896113440287e7010a13e2062c0bb00ea02e430486070c1a1f1416984c30072182c3e1850f0a0e0c9418c801b018a1ecc0b486e908de09e406f80c900ae36c41e1879f0a4a09a403840c98222048430486070c1a1f1426182d30192042c0b486e900ea02e401c8329063e012c39b86b30392001c206800282231824303860d0f8a130c169801b018a1ecc0b486e90c161f0c237827901be1434283811081931824303860d0f8a130c169801b018a1ecc0b486e90c161f0c237827901be143428380c90ad60446221832501521d7c18f80090225032631c86150d6e18d430786a50d1a181c306801b018a1ecc0b486e90c121f1426182d30c161f0c237827901be02a43af80bb007217f428785070652)) (q (ReplayFast.packedGroup 6 0x11403988ee80eb03b4416808904ae21b201cc0750c16181c01c864701b614643d0402180420cac287850d0a020ca418c81d707ae0e241c280bf010201f425680f708ba0442060c0c111dd046604e811b01a9045608d81048223000c1a9805902210426014809a81d3183430580e90f161dd428b877681db022412a825b106903a6306860b0e2e1c6428a8714810b001c6a640218042228c44e860d0c12143c2838329063e22842f980391132154444d85390a760214051800300c20efc00781c2810b22841948319064a0c7c433866d10d1008604288d310e6073c194831903ae236c305860711aa17cc01c8753119e008428b80a3034a1c3a06dc60b0c0e191c39340d98be6153a039c60b0c0e01ca060c8eb107622b42f9865480e701cc060858d0b161d02060c6070c1601cc031858f0e9902fe08d8080810b0ca418c81d70276021405f80c101b20086194831903ae182c30385070a020c9418f82c104c6036c2f980390ea6008428b84b30e1e02940d240db911222c412a829b0e7d0306194831903ae04ec04280bf11fe030406cc0ed0231031e00b8846818318343038325063e0c641608263116a0a6c3a487470e7e150c2a88115021102fe30686090c0e143c28388ef11d617cc03a80a3034a000c07680210e9e0a4424780d911ba14e429d841500c203a203ac3250632098c03a8062810b0ca418c81d702761834304804502d2021406080bf0be600e42a880c71b7d0306051800306520c640eb860d0c1203b406d829102fa062c29d8dbf01820654005886281db028c242813c810b05a402283290632075c09d85070a020c9418f82c104c602140d280a5013a12cc43d848f038a222443680bf053603b20e2c83f02e7112c204408582e6222443685f3053602120b9c60d0c16073c458825505361db43b785170e2505a647f81cf112104ee4808893039e05a408c88f1112604ec0d28017013a21220b4c8f11126073c2838501090a12cc05281a5027604f66c3808101f2042a09dc907112618343058325063222dc13182550e8a1d0c28b870c8233036c08bc29102fd042e1958507064a0c7c18c821104d2046c001810b00f5043e2c885c2821703f402a810e81b303640be40ed822a0c9418c80db04c603b40858108822b183430480c682171834304837b02fa14b429587948213221c47b8255115d03b630480630ed616dc3b840db864a0c64051821102d2041206cc18b11d206640ca880710ba035e0058144819700341a240218c0e00843a785b90e91031e29c838b06f50306405819911e502fe2a38545007102ee1a6834481570b8c02b408d89d217ea039c7451ab21d2a038c3f5098e144a037c6050ab9015e094810e8093029c20b404785a6177a01ac4fb09fe0f0a016c60308d613e2013c09502ca00f2010c31f064a141c286832b0c0e1824010802d008e01243768443004e00d43db810f0dfe02bc3b18243047a001c3294049806a00b401086090c0e0cac2868507063e110c013810f0091011e303860906561434192804701d61bb2023c6070c12143c194832b004e026c36b802d0c3d009e01386090c0e00e402b801b011e000c36b8047024a079c1f5808b0dfe18746d780ed01e61af43cc870b0f8218f417684df022d015e0108325063e181c304850d005a141c22187b70c161f1c02b85710ec608f40138dc880af181c304832b064a143407586ed0042009c3f6882101ae1dcc4204027805a00140058026808f00b401086090c0e14342838325063e110c3db8047015e02ac3b186ed0ca608f2023c6090c0e0084286802d0a0e110c3db860b0f8e0c9418f8821102e15c421187630de22062022c8eb039e2202016c02d000600b402280470042143428380a708820d1a016c009001e00b2022c0390c12181c30587c7008e1e8c28a80210a1a141c022800f068e176c00140498f6e02ac37f404786da18243038329064a011c0b88728808f00b400780210c12181c30587c700720cac287850706520c9418f8153028e05146eb86ed038a1b5c04d805d1aaa0d243788da8805b1824303860b0f8e00e4194832502e61ca428b802c804f00843048607065614342838325063e090c075802708861d8c3768821015a1eda022c02111da21743048607064a0c7c11d88ad043a1d8a016c02111da21743048607064a0c7c016403580421824303860b0c921f1a018c6270cce19c2016c81b048608943b1402780421824303860b0f8e14342838325063e090c22187630ae21eda011c6a10d2a1892010c6090c0e182c3e38039065614342838325063e0084087802d01d61bb401387a30a2a206c3f4802301ae1b5c41d80550ee5009e304860706561434016831f0a0e0084087850f06ea36ec3168027000500b618f85070656008408786090c0e001400180a5004f03b404e80a300890086303860900921d8c30587c700720cac287850d06520c9402b802101d60dd437687a30a2a206c02387e9004e035c394883b02e6028409e80028043015c303860900921d8c37f860b0f8e00e42868507003600b413c846f00de145428b87a30e5200c401a80210dae010c0f383eb0dc602ac3db843f00060c9418f80a700ca04ec11c406f80ae011c0108033800a36e2016c01b00ae182430386ff024215ac30587c7007217f4195850d064a1bb4073802d0066) (ReplayFast.packedGroup 6 0x81435d82ef0ab913c616484f08c17003c0c5860b0c1b054c0a2460b871614ac1a283550a411826007838b06920d1420c83550a4d181e2ce85788bfb174429a42b7823601e2153c2a7041d0ab615682b689af087c10042b7856e0cb2173c4d705ce015a2fdc1950bdd13d6109858489e316642cb85ff05de168c14e8d9509e20b0435f84f50ab917e61c985f7884a0ce22f7c15d026917b60be81390acf0a442b345db843608022eac425080916a610e82008217320c63d85a9021515662ac818f0a6516a62ea85db188e16a42d382450466165c2ce8c8a8bb7175420284190bb62d5412b82010b2e084c2cd859d0b0a322a2edc409090a101420c826d0bb60dec1e485eb817e07140e581168bd308cc2d345e18ba2172a2efc20302fa1776109818b0291176e1c58399072635dc51545d588962d541368a350b6706641cc85ab02fa0df42e88291090a17322d8c59d084e15e22d7c393067116ae0cc83990a69149e2ce85750a4e1472085c10b1795169e15e85a58146083a2b6c00f02910bc61cc837a84db002c3b9415b87260cd2085cc83021616d40ca856d048a05ec0be8d930b4a169c09c82f104da056a2d4cdc1188d169e6e0886a82b70b0c14e8d950582056c09a45a59b82310a2c6c09f042115b60ca810b02fa0a4418c819502fa0a442258b550ada311a2b7c213027115b604f81390acf084c107410b9906042c0ca817d03fe04e2064c1e50191159617785f6887b002421e40c580120312023c601008d158e30185aa8abf180c2d4455d8bfe17e206ec12301b9150630085dc8a5318042f045178c02177a287c6670cb11436333863a8a0f1a7c33c40198d520062280c6a90d0513e6358868689e71ac433944f18d62195a26fc6bd0d0912f634b84f8895b1a4427c446b8d1e13e2226c68d09f10c3e34584f8824b198c18740198c360062045c125011502ae02f80aa811b181c046442d801e0d1a013c007004d026e096809a881f18342b3440d8c1a1592205c60d0ac50f9e3028d4481d704ac07540e582560392073c12b01cd0f7630485ee873b181c2fd43758c1616ca1b3c60b0b610cf630585ae866718242f6432b8c1217aa194c6090bd10c960b0830f0cbe1aa4320431f8ba21732085c201043a086c1008213040a0a44645810b080a165c20c859b0b09042e2258b5502160c2e24281c485db0c3c27c8da30cc9043e185810f19ca2f8c0848ce6821f095408782ed1809043e60281a7021e349a18cc599081217c424285ce861700b4680830b17d60c360ca817a86172fac087c195021d0b0632d830e805b00b4610825505820bb60a8817b02620802160c1a71a8109de18786670cc9069e0ab8d5f02ee04d2016c169034e00b4608426f823601ea11dc017167100b60b48d5f052208ec00a8017005a12140e28b3e84cb16642f885ce805b06640c58409080e0df41bf8449088e0e2c1c78397072614ac1e786790cee1a7c35e86910cd20d8c28e802d0fea1f6c429800d011e01a211dcd5f052205a40bd81cb047612140e28261802e2cfa11dc40906fe112c1e480bf167d071604e8114834f05a460d41a5801a054400a815312d2023c0624169832a04f60bd810f829604d2085c37d08120dfc08583dd08920f3c6c6867a82170df42048407072e0e4c223842c8213055c07dc195026903b6102810f081103a6222840881b712141bf4045808a0e22063c1b5030d0306002877281130ec41c240778b3a165a03ac4ad0711018e15c8210807306540be4021804218243038039057e172201cc021064a0c6407d807704c60694001803900ea104c044811906320c94131806281131434283834d067e1034003808880eb0c641928263069e116c031c07501b603a406040398006069418c832504c6018c1eb83850072042444880c7023603b2084c319064a098c30681090be6224c47888b704aa03a43bf834f0b161df43c2410987160c6419282630a1e141c44488b111d6095407483551b760cf41e38d71034e0982031c003034a0c64192826300c623fc44881c50232046c1a880ed80f6042406640638072141c28084b306320c9413180631126240447888b704aa0714074834f0231018e2f980ec80730c6419282630072018c1a7811900e903b644488b111c2234c12a813c80ef03ec0108003064a0c6415c81890422042c134835100ee033c07680fc81f70084051816901ee08ec1eb807b014a08ec1c2838b06320c9413180010c161824195850d0a0e140407d809d01ce061c03a845d00ba12f403183530d8e10f41aa843f0b0209843bf864904ca23c4483859d120509962f98dc711ce2324213833284c3207c46288fd08560cca11dc5070a020294259416985e605a418c832504c6027403a8063038a224c2f98890838b0c64192826300ea071400b8848838b018c2f980c682d30c6419282631202222447f88b111a6095409e80a511c104f6031860b091e1e242c58408827717cc2e1411185220812084c6cd0656143c194810881db1b3444f40db912623c407488b704a62122044cd5d0885011607c80808043008402286070c12171c2e48329064a0c7c18c8867057a03e407d886903ae22640d288a104c6020412a834d01d101ce0c9817c808b181c30480210b8e172415e83290632075c192826301f203ec04081a5069a0d4408c807501d2)))) (q (q (ReplayFast.packedGroup 6 0xbbc0e5802d06fa0dec2d984850792183c0408177023e04741ce85cf01ea0af4001800b1abe2952177c3990726298c00587731716112c177456f805a003c2b785430c3310b420c861386f610141e485d5888a0d4a2b7c38b068a150e1a68627000603d4040452784660832224c235028d0e3e083805286c30e641c9813314550bae21585ae834f066402841a5888a1012084c4370a4d036e0538210806b0bac59d402d805a036c0848035034a0dec1be8485034e05fc2f082910ade150c5e380a5082e111422d8599048a096c12a82111665069e1be8485039e02943128bc0834b00d4084802d01b60e4c5e080a5039e05ec295854d079a2fd41c9885310aa0e641b185a10a3a0d8430c8962806b042406d838f02fe05ec1488199006a17845e38a1f034a091412d8255167616345f3403582120e3c0bd8199005a14ac2a6854b079a17fc0d380a501b6355450f80db0a4a00b46aa87f90fea1fdc197810906ee0d8c22f85a10892147c1b480348893184c21985d4834f00b406d80a5034d0e3e084802d01b6072c0e78851109a02940d3837b06fa15141e484850332105450a8433085e01f404985d4834f0e646aa8a14805b036c0168bc50212073c06d802d071e2fcc1c981a6871f036c0168109039e05ec0cc8a1d0316003400a8967011e01a41c581a78bc2303206dc109034e06540bd854507260e640e781cb02fa0a445158c53032a15442fd853112f217446a883c901b617320d3c38f021202940ca817b0a8a0e641c581cf0186069a1c7c109032a05ec2a28393005a073c6288109032a05ec2a283990716073c016844906da0e3a312c4150c4710642d746199a96286a309c4150826114c25145d58946144c22b84168ae713ac1ce43bb8b9a1724181808c84d7173c2e382db07b9099e053820e807f09ac1898266806b1fdc0a98159121a002401f803d068a0d1c23e8097099a00d428943b78522357a130c37d090a105420c8338821f095c1024109821200b42b9810f0726186c1e48c11066a0d541a9845b04c1043e2b981090baa2fe443088630b662884006810f0c26032c1a3835307760edc21784570a25043e1e4834d021d184e1b68605802a25b22fac017166917ae00b8a008bab00b46084573979604262da819502120e4c1be85350a660cd419c8139026a12d416685730c31158e22284168a4f149c20a44a3892e128c28941a79aaa18aa084c1a7069e184c2b1838b0c4a030c0844559802625e2278c5cd07ba0c441ce4109832a11a408489d8889331b42fd897c871f032c51741a7832a05ec309838f0ac60e2c0d380c30ab20d4c224835509e1154e26785cc89e336dc2a9841909e1158e62b81091a35156621b85538826149e0008348834f0f241a6837f090a105c00080a7068a069a278c527163911264f185fb1a85069e66d8c57034e346a1c7c02d18e2042469a42eb802625a2161c5510a4109362138404805b0e3c016824d058616d417581cf0bc211241be837b02f605fc242818f032e0a442b786050a86166412a825904960a746ca86230582175440844498896073c1be817f090a0a442ac438f849a00b416182eb0aa60e4c4298855088e11241b18bf485d72fe41c9861b07920df424285eb04c10b0e175824d805a16d41618bcb1096213c5e083930c360f341e585f506fa2cbc243844b080a106c211846b0cea368435b838f0aa2150c2cc8593049a158a1c7c5330a5e065c2a042c3805a06540af817b0a8a06540bd839310de0e3c1cb817d039a07446c9863709e22b042028139083a088416182ec89e30e4c4378637088e0d8c629415f8a4a042a016c15f05d613c401645e18aa2152c1be817f0a5e17c424282910bc1187620c85cb80120db41a344f189e2073c0bf82910aa60dec1be84850ade15442a1859904b615622b7c52f0a9617442f885ca8ab3071459d4553839e05ec295861d0a9913c60e7817b031e06640cb8449088e13c430285510aa614ac50f885b06fa0694243861e89e311142a6854b0792162c1a9801506aa0db428e8968805b15bc17584030059043e1bd838b07320d140068a20805b14941bb85b51836043c01680a31b8235541228a2103320e642d5817d0ab213c22b7c2eb080614941bb844b167e043c04f85b31aaa2882234c15502690bae201819502f6073c29283770ade043a0afc62d179618d41978bc7179618dc427884b0aa212fc23482eb06c6063c0cb837b06fa0f2c243815e8c6f122c1e6837e88d3168428e8469080918d6427884b065e111c2258449165e2f1c2fa83638aa20bac25f818f032e0d8a2fac37b06fa0f2424285ea86c70e5c1b144bf83a217d42a542eb8aa205f40bd85310a660bac0e684bf05920d8e1c7815f85da12b42d1855b0a3a147c0af83628c5b06540bd81cb02fa0a44309838b0b66030c31380cb0c5728c42fd890e8c4f00841b4836b069a01f4040812d023e0474289839d093e173a2a2c37b0a8a14ca312c38b07320d140068a348c270654309462390aa214c160461f84b2092c17645078a0e12b230ec3790811186e1c9837a8c330f9c2a084f70d3118562f885c88adf15bc2d346138c1e12141be4611832a04e2307c17d0a6a0a4418f455d871610641a442ef87320e5c1c9838f14c62304461800b04da2e2c0018b01014610142048cdb083a122c12b830f0b32) (q (ReplayFast.packedGroup 6 0x274366c0fd0ae7132c02b406f83ce0fac0374391871a0e4423541bf84fa07ac0b840cb8762032a0dec1bf037209020dbc1b7037a0902181c3030ae506be0d7818689f70ca41ee84fb09920e742e746cb89920cca364c3f301351b1e1fa8d9d078d1a3619985868cef06bc33b456987e21a340c281a9036215a2362c1b10a7919de0c281870cee035a35ec4d30d791b0e23f847b08591a3e17f868e8d830c1c27646bf801e1ac235ec67d06660b6c0c346bb870a003c1a4838706c611e427384c507de0cb235bc09d16911a5e27286968d5f0fe404d46a1872a0cd206bc00b035e035c35086af0291183e247837e8a83183c2a046b3891e101a358c187030a05140a486a905aa1ac2357c2d50d5d1ac617c86af83d60902356c4d500ad1aae26880568d53052414181448d4f001c0b381448d4b0d7c19a46a1835e002c06b828302910fee1fd840e8d3f1334196469b828a0b740a34699835a061a1e2c2d502910f061e28505078113b6276839c8d2f11cc0384695877e14f2155c1b30556061a348c27d0d211a4e0c481850d2307c416b82408d1f0bdc0c4468d87e207bc207468b8a7e14ec1fb840e841708cc1054687813607b40c2468588ea0dd2086c47102190a2e14583668d0706240c282d703e6072233fc3af070919f6172853706650a36241828d01d519ee0fd809a8cf30ef40654677830a0be40c3415f898e133420a40218042057a251c02109450ab601082ac80e3008403845138042200a196c0210a250906010832c847f090418d823e88170b7c37941ab881e102c0f781ab030919d61c585348ce70a6c101460d8a4218342994671857e061a337c00f028900c601883648cdb108c19b466b8a3204d206bc1af01ad19a612b8596859f0484167804b0d25164e2f985928ccf0a6c0bf4665844a04da331c1931b6d198612282130419197615f80c68cb30f5c2a14637831604d2316c423080918960da81848c330e541bd402b8056026a307c4f70899182e07e805500f1168622286508b1b0a6c102454d857e06221d3c4f3074d150e1d98384888f064c09a439785020dd21b1c00f068900de01b828901d50d862a8853285df0054160c01712950a76257864c84b3020403d819783da026a0a0c015135d042e4bc8013169501a60858397028200b403483930c360f240cb85e102f631b40cc82ef002e183a0cbc3930396073c2a28c6d0332189c3128a2e80d300b468888bb117231442a881cf0a9a17840bd83cd07160e641b1818b14ba0bbc2d080690a3e023c0ac89ae8283042c1cb802d06c205041cb84470216073c0bd817f032e063c0c5802d0b6a051400b815302a2091412c824b0006370414e809d1b2a20c441982c0888f000c0518c3d0bf22afa0a0c10b072e00b40a083618002002c0038361039e00540bd8199121217e448a436186c20dec22381990b1a28c20a0c10b072e05040a984bf03fa042c31b802d0a86111c0c581490426080412b8003013a18b4304c5f91519111e31b817b1b2615141c9837910de314c204844706c5150e30d837b10de21c462985510586147c23683628283042c0168543039e19040bd8213031605022a1c1fd02160e5c0168145028e062c109817b040215141c98361013a18b228ec47701d512fe0e7863e872f042c01685430cc20e5c007818b028a054c0cb818f0146027428e88ab19e222a42a8860b0a3e12fc297837b06fa168c2d084b9079a0f2c176451d801e062c0a281530a3a0b0c30583550c3114765bb844b080a1064216836d002626821cbc6610a86042c01685b502fa05ec0e881cd0a8a003c1c5834506aa0d2420c83971b26028c04e865919e222a42a886090a3a14c42d182c90cb91966202840708960de432c8b768cc300b432bc00f0005150e085802d001e150c0c586570292084c100825504ae003c001865f813a2d4232ec54109ee36b232dc44b0809150e016800f021605ec2a2838b068a072c2a146598aa214742c585488caf003c0c5860b0292178410981770405194e1c982608c9700544da45b3833205f2085c10b005a192c2d986530016001c007891f0c4e298a32ac0a116f5194e6dc810a8c9b029420a464b9b72002c2d98a7c8c93111420c84128c8f12bc05284168c1b062c306458d9456189c487415f85ba07a4196410b82be042c016817b02fe062c0cc829114ee002c638814502a6054400b824504aa2e8c2c68cf48c8b17442bb464384261902177c00b000e29cc48c862714b9057e085864302be00b40bd819905de05ec0cb818f031605140a4801702a6054412a86450c8e0e4c30d8339066a0df4211841b083e0f7c24588f911f6187a323cb8b1a9a336a322c23319b617e45784643805a003c0af801702f6062c0a281530c7e05441228dc10ee62dea177c00b05dd15fe2bf85cc8c83095410045778b3a15da31fc25502a118f62118acc8c770e641c98a2a8c7308bc1534635823a0412316cc3d04ae2d2a08ec11d04d118ae00a899e8c4b35444be460f8ee62e7a177ca630bf227ea0adc4cd0785042e0e5810b1a6a0bbc68a861b0792056c1af89cf1aa216cc53b42ef821631c40e5802d001e0bbc1be837b090a0f242d9860f0c4a29da177c38b018600544e7410b8a4a0bbc085462786be056a312c07d1aa202440c58145029215be141817085df072c01685b50ade) (ReplayFast.packedGroup 6 0x9e613c80a5107231b2420c015132120fe009892a907b005c3ca483b802a252241cc0170f3520d6009801712f509e613c87951067005c3d2482d8b8e207617e839c900b2a7400b8aca84f320b4052881d04f231c463a809d01462d3c620825709ae20146394279802e0b1c3cb82790f3a20162a8800107ae044c1c5833506720d8429783550832062c2e883530d522012418c09d16c520be0518cf4905b0294416881d903a1ed211bc237029120b6417800118be31c41c985af0aa20d8420c842b0a5e062c4168c72905f209400080170d6a0b1c1c985af0aa209e41b084190a5e1e740c5882d8ba205142c081530b36147a412c0170f2d208e27f850b08ba0d4a410c5870b020a1c342481f9672207600b8bc49037005c5c94819802e30d240bc0171919205608987d983161f62409c01717a11f9e3f38b328e37174438d48119abe095414882010312084c0e58d4f028d203e00b8c38901b2d0c00b8bce9017005c5a248098716044a403c59b0b052016342858090070e2c1c2476d81461db2400c0a316f11f0e05187c28ebf028c3af46558caa029c5d145d996e6029c5c944c18c061302261c09d16810b1e04e80a5174509e610f842b1ab602dc05a87ef06721b4c2bc857b058e130c13c83a301ba17640ef47ff998202845b2466b8746068433547f985aa08f23fbc25b15e91d0e21582250e851fd62158ad88fe705743ba47f1802e2b121edc3db07a60cb23f7c35b08520cda3f6c4b10e3d1cd61ca8338807b1cd401e473b89620e1a360c6c109621cea3f5c01718511fa620180688c2b174430a47e7802e2efa033c08f00cd17f60c585fc8fc7167422586688fb7005c5e147d987160d82198c4190aa20b0c28f81370662166c109852f0ba216223eac35f02ba0b0a3e4c3a303420d823bcc7c9014e1de23e7cae7013e2a4a3e4cb71014233523e3c1fb03f200f23e2cb730142338a3e1c09d16e51f06051809d16e11efe5c1809f19a51e5e05287968f7b02745ae47bb813a2dda3dcc0a315d11ede0518ce28f6b029404e8b388f67027459a47b1813a2cda3d7c0a5013a2e123d6c1570ee91eae04e8a8e8f4f027454647a5814a2b123d1c425066d1e6e052809d173d1ad6052809d172502c60908123016105be0b786b501b9143e052879a853f143c14f4795814a1e5230bc09d1529058643e816110fe185c25e47a1884616ba3cfccf3013e2e823cec09d17491e6e04e8ba080a71c4c02947999936027c5b14797813a028c5ba4795813a2a5a3c9c0a50146293a3c8c157088d1e3e0c983a30cd51e3604e8b7c8f170e8c19c42e385c6061a3bfc4250efd1e26212842316491e1e04e8a0e8f0b02744f34783843627f2351c09d15310f9e1f381610c2e1a8a3c0cc330342289a26fc4df09251dfe2118ae08efb028c575477b814633da3bcc09f17091dde25883888eeb086c09b47718b36148a18fc31f0af51dbe10d86108be317c42a7476d813a2a423b5c213026d1d8e04e8a9a8ec302745bd452d88460874296475f813a2cca3aecbe702b22efa2b8c15d0ae1195632a8cf48cd719ac19a475b843e02d207bc38101ee01ea094c5ef02520cd2072c47701c90016047800100091d662158d3a8e670aec0c34005800a1ccc01e4757802e253a3aac42b067119ae33585328ea712146bd452b89f60eea094c52b0a410196094812d00c91d4623884428e9f174c2bd474d85fe0082079c0f300d91d2e04685c88e93171416d832a8e8f09fc07347458826105c26284428e8704dc19b851b0af11d06053820c8e7f0a44133473d8572169239dc2bf0b9d15c609b85710a4514b619c857b0a5a04e2398c1cb03111c766c083868de3101c279c339090a1c721e2c0070789130609184f2859f130416740c98c0603222b2c4dd0ac91a1e26687308afb0f7c2be40d785f2035a2afc3af0de1089e3868686800b0014113416f88de157a0b6c16f064205b2086c4e502191ce60cc817a808f130c023436788f60d9a145c47f051519ee1ff867a8e6f029c209467d89a619f201bc481006d02ae26880aa8ac712142b14735800600ec04e87338512039a398c43f0a160f1a397c4cf06651cb61d780c28e5700041a34729813e0832393c1f90e05188600581c10289157e13c855e89e711bc13c8620874b113427983a48e4b064c09c450f8a1e1ae2391c5f30b311c8614d817c8e3f0ecc1c3471d87160e1a319c29f1b2a18ca38dc2130b0d1c660c581868e2f123c1be40898762003404483870a260d1238ac27b04d11c4e0578338839307a40e4470f8e1e2adc2128bfa8e1f108c2138aaa8afb118c27084bc86cf0a1c2be83668e1b07cc04d470b887210ec1964709875e0e1a383c38707da0e22382c5e30b991c0e1f8840e81ff000407f47018572061a37fc2330b0d1bf60ea81d304811bee051820f04f60842078c00101e201b20edc4fd09fe076a37cc21b0def04e4101818b0522061a348c2f702921a440a346f58312173c0ea839c8de70dac1a346f18cfe139c1c346ef8bc617342e4830701191bb60518dbc8dd7068409a46e98466051a0b5c0410076001c0b546e7884a101a371c12d024e01ea36fc12d024e1b761eb807a8db7174c29a46d7831604e236ac42b0da5007e05a801f066d1b4e1af83368da3002c0e08148878b059c12081ad078a061a367c11b038a))) (q (q (ReplayFast.packedGroup 6 0xa4463b821318e61c142f1849f105d166e05e871c835706ac05e883285fb21dc63786b1178908a660a88e50d6234f20d5c0bd0f29019617e8064817b02f400b865f0b361be405e81ab0b3621b412a822909ae130a114c1ab03b208a405e859b10da109432786f10f61193e2038d5f090a123c327465f8b3602f40d580170cbe086c320877502ae201232fc1d910da0954212822910ba135c2038d5f0b1a130c242864f85221c1442d45a3813a2db22cdc0bd0b36168c42680170bc21a8a2fec3090739168e2d180170f56215435181cf02ae18fa2d1c0171101166e05e81ab0b23005c423458b843e181a286c6ef0311142610e8606817b143428483310179144632d8bce8a131424286c1ab0f4e1ef434a84ed0cbe1434198887a8a1b086c2128339080e1e8c202820106f216443ba85190a9113b604e8b2e8453027459e41ab89da005c0d58331035608a417e81d9159113b60d58331035608a417e81d90ec50bf636f86b0845306ac19882fd03560ddc00b812f157a2b1c1148ace85fb06ac19882fc89bf178c416870489bb0e2424286e685fb02740ec87630f4e06ac1eb8389090a22043d582550b1a08046be84071546084c2c584190527178c2c342298896095c32d87e3021e08042c68669083e0a4c2d184090b3208a426e84df0c9d0b2e2f18355090a11142e3870506a60bf427641ab8356005c28480bd884a13cc212865b084a22344478c7f0f46101c20287ef067202f41ab848b090e0e5405980b5097a0b2c28681de8a132b3c563844b04ae196c3f182010cd21064109859b0b0a2b32280c395146506ae0ec80010bfa06ac0328d2f1022318a0d5c5fd0a12140439340658d62019428881aa8a03109400084070f461014408848b08c6140419c4727884a07643d1840506aa111419c835307160e5443e45fd8a1210940ec87a3080a101c1aa8463088a0ce41a98727000220e443385fd0bba21ea393c38b09b20004247839510fa14043208213043e051c0a987270c7e027442186d10a72284c2f1878690872d9c0e78bac8a031144280809d108621141c8487d813a2d4c50181c10c421c9c29e487b813a2d32402c09d17551a5604e8b588a13142400088810f561e9c42a85dd8c8217746b74509800220144404065865e000435881b10a121444032869490cb0a6c24780ec90c7004c4c24851872a0df23b8c2130ee21612425c68108a11ac600081b10d6120de2478d7c905f161c2c1847b087d1dee212865a8d6b005c5b142198c6e060a0ecc0a503b20864296c797002e1ad20ecc0a503b214b410d82190dee086c3bd87b78f3a08023bdc2c70e3a1a244184611813a2e9a10cc2190a5a0cc621286f0843314b40ec8611043220dc3db882f0d6a16bc215877b0662028c67848378bb61e76129825718e91ad60518c408433184429684250d6a16bc10c884a8d6b14b421281d906720e2c1d183930436000405b81390402041c0c5825300da28b2308c52d03b2184435a85af058e1c743cd842b06621e7238ec09d169d1846296871d0c22076437c852c8f7b02745aa46118a5a184438ec5f90f851c663de809f10a11846296842503b2086c2d7861110cd0c6608983d707160c641c44689832a35ba296c52d0bfe14b430bc0170ed917fe0518abe8a5b14b4419852d0f2917860ab8d5f0bab0a442b2c719026914b62b281d90a5a178400b844b04ae2b342ea865a8bc31e9c2c588550d460cc42d786f10c2d1756100866909eb106427a458b813a2a7a2b2c5e111010cc60ab833089e7196c634439f969a027c61f4319890a0bd62ea833484f3202419c421787ca101a0ecc31904f2076410b8219884a17e4203865b090a1c743e14217884a17e420384f3109507662b28279063210943d185f9080a101c1aa844509b2121419c835307160e7c1e483871072196c43185511b56152417a85ff0be616442c584930402147c04e86890432085c0ec883704ed20e663487b9802e02745ce476181461d822b2c56504f20c6421285f90bfb1014203844b090a0ce41c5838710c91596646809d002e2ed218cc2790aca2ad44238839154a2ae422582571abe0a4418c87231575159613c8565110e17f443d887d0ed917f643d87b9072617f2443c2790c1a21364268881813a2a822fec76d0896101420c84230bf921fe0518af090f70004426880590221e9a306c0a315e9159613c88050aca1834426887b10fb112c32d84090832108c2428387071617f600b8001157e17f4566487b84f220142b285e10c19213600b8acf0896196c20c842310f5183600087ab0f4e1a8c0e785511b560f2408983890716121430685d588120d542ea456584f2100c2b285e10896196c2048419084621ec3dc884d00d2123c427487b802e095c3348acd10e7080427ac59b09e9178600b8ace8acb09e440280010eda1eac3d386170d46073c30d8d6f07260df42a885e102fe0f241e5818b091e152c306814906aa0d6c10983530c82111448285650809201604e880490db02745a1486b8ba2161a434c09d124d219e04e8b6090cb02745cc4863813a2e52430c5510c19217e0518bbe90bb0274598485b813a2d12429c09d10a5215604e8a9c90a7028c5c0485181462d72427c0a315ed21360518ad29097028c67645fd84661bfc2fe81489093108c32d4847813a2a2a41cc0a31551) (ReplayFast.packedGroup 6 0x1e0c52b489f8146034a44ec2250c0d102e31086d103820a0c205806c87a70f4c1b4835291370ea4196436788f60d9c1cb820c882b10dc20a470d87a21c3244cc527072e0c0244ac417082a0ff622b843306590fbe1f783fd00f50b663eb81c505b2015a449c0c10fb5224618a8170889f0c3c340844e8e8f139c1f6832c8d2707ac19083150d2511de073847d0e8e11da447c3a3033214d2446c1d90005222e15d874d841e1d34108412d883204b2289c0010a2522262ce852290bf064c0bd474d84f606240c3868f0041081e10383ba825706c40958187030a052435481eb0e1107de03c81f701010f3e14e84af0ce20afc055810285af37043a6873c84fb09f4120408b87be0f3a037c84f10be2a32011c06f0046022a069c0d30a4d0ad616b8241056a071a1fdc1f907f5221e00083448faf03fc3b9405d87f201721e7c4e1079d022e1f5808a8a5312e4294470985aa0be412045138cfe1c2428987d690ff10bc19645ab833216ac43ec5b902f921de1d886ba83ef0fcc0fb485f84ae369242ec25704a6261a3aec75d02aa0574621485b954a0564558485582ae24aa429c1571341213e12982551541213600a8996908f005c5b64845802a2562387c70f17e6304c2158aae908708944f7471f8e3e32942138ad490731dfc6564833961e086c67548319062086c1128cfe90632c7c10e8aec90530054414478995fe1e2458b482f832628ca0f3ccb7072a32a2045c1e70115076e18e83210479057e27381da819f033c06a847d02bd0b8e08d80ce85530aa4171482d8aa2152a414c7df12c225bc10f89288fbf1f7c4d38225125d1f7e10e821b12791dee21b84838906104a069c0d30ef5120e06984828d3f034c34f474d81a61d32358c0d30d6119de069867687b7034c1ed470b81a61c2a044c0d3011106de06981b6878b034c1e241bd81a606f237ec0d30df91a4606986908d27034c34940d781a6035a35fc0d30d7d1aee06986ba8043034c01044a381a6128a156c0d3055901c606980708a27034c289472781a636ca196c0d30659090606982408e1b0ea41c245ad81a60d4c2d683888dc7034c1d7834306d60da42af8709065a132429c853f08db07d41fd43a787ae19fa02ec05d0e1906e60dc81f90289096608f8258864f046c08c80cf02bf09fc07540bb81a60284004836d08b60d4c05d834701be057c1f6842f0e4d0c5e000831686470e9c226416b890a2142096c355085904ae0d8814481a70c8c09683270256034c371834d02d5034e23680d30fbe004c41447df802a11b6069846c824f0e2c1b140d3824e04ac069809f0fbe033a408c00f0ee5201612a84d68faf0ebc1a2431786821052069c323025a049c18b812b04c61f5c06947df825a049c3ebc35100f51b2e1b6867888db1f7c00b87d683e307c40b84441899a1102180c2330b090bee05382fb0601039e23680e686530ca41ee8497099f133c3dd468586ea1a1423d841289f30ca436587bd066511de142874088db11dc23e841283ef07dc04d403188da009428d80310115124e22684f9092520061fb83be8feb06a40b281448ef708cc3bd47db85be015a3dec43508291d3613d87330e9a1a723ddc0a708291ec611981428e2b036c38a826685c70b8c07e47a78c7a314462c8427158118f63d3863d15891e9e215842518e51e3614280cc8f0f028c07e8301860208421ffc3ff081d1dee348820e88ff161c2c0847f0eef0a1c1ba445588aa03ac066476d8a7a14e41728761899e0caa34bc437082516b6262847109ca0cb2241c697068d03462d6848301a2033c18082628b7b123c2de469786921a5c20a472789ce0cb234fc347068a11c434f471f88461fd22cdc59b0eed1c1e1eb877689ab1c1c26a83c6878b05941e2460b8002182a38ec01312f51c6e2f185c68e0b004c00389868de3004c4bf46ef82c6261a36fc01313111b0600381468d6f087437b469581461eea079c00101e5197e0d886178bc614ea306c5d1031614fa2ffc18b0247178c29f41218242048c05942fd84ae0bf21bcc2030e361702032c40306f20cc4032459b8d8215321d9c5e30a710de605e837885fb112c3914229802625da078c5f30b79019605e822905fa17fc21281d907660194051842501e202e442986b30f8503c6212859b01e233b432d8b7281e3109419c840707160e54247860d14b603c40c343b381460eca306c18b036a04d4514815714a117fe427860d0bfe1db443f825b8896096a308c7db166d17c613e826885fb028c11480bd03b20de421283b300ca109404e82bf0ce214340c5859b05fa1e343a18b768b372ccc32d8bec8767340c04e865b10010de630b85fe85fb005c6248db710bd06ce0d982a9030d08a60518229017a005c2ff877b189503ce38f83b3038203ca12dc25b0e450b1e24786e6845308a405e876d06621f0a046c7050b921a2c18a808c8453028c05e8229084a1c643b086b7039e101c242848f02fe0ce4429829106f217c42e742298eda02f617e8017017906ae0c281d30d1502f60d580bd04361bdc16340bd858e02f411480650f6908a60ec80bd058e08a417e80011022303a17ec2c703561be40ec80bd05fa0b1e2cd8017017a20c42cd81ab017a1e6c3d680010c221ed42ee82c68c9f10ac303459b835602f40ec832f0b361e746178c7518de043c2c6820109ae)) (q (ReplayFast.packedGroup 6 0x9861ca826091370e4c44d48b384261cfa44dc33906fa213e20c84850f751fe60bb81508ca7076432947f7883201fa3b8c33708321dc409b4789841e08341cb82910ba216fa397c439080a111433e46d9800e034a346c1550ee919fe1da83628cfb0f6c1a94479892e1ef201dc47d08f200ea03bca31145a01dc51c425384aa094c5ce4645979e11d610d8ace81a311d406845c7802e254a2c2c84f0fee22d2278c45307b5131e4738c4e8947062c6b742c380ca076405e8cf2824f0d8409382c2894306c40c3449b85f2075a241c2db0e5d0fc61f8867e881b1c0c33f840c88e711e4239873686eb003c0954287875a0dd418d82870d190eb62c283ad0b010fde0048db887a319f419982e10ad90eb61708332870715b435487f886970e0c22b8453070e0f441a583fd06850e0e22b8453070e1c34250838286e700241b980970075042641084d30992042216ec5cd05ba171a135c26b05ba13c21c3c3ad11350a3669187ad160d04b61c2849b070d02ae05583f680571dcc05f807b03da00aa057c113098e0bca056c419042602bc05685850b0e0a3417386d880ef120c0968a2f00ee28a451b87e31022280a03bc483025a28bc51b80770f1228ea03bc483025a28bc0078a3700ee112c6a68a02890728dc2418a3b0946370432285a680ef01dc1228dc08947128c5144483946e128c5148483145e1e26247861d9af627aa251ca37142a087439386070c3a243a096ca37090628a4007812d1476128c0a9888906aa10b420c8607043e27aa251c147028a1e240c58a3303621c84513412d946e120c51488b313d6359410f81530c0e04b44444483814e23c4007848313d61064251860691e3029c50a88f308321cdc2228077048a0834109871b11e2243a479c89d13d51d060d8856c8947084c112874104ce2854007869088b30cb42518459082d22ce51b8213116523c600484829167181c20c829c8f13084c3c48a2b001e181c20c842d06aa35dc1c5886114691e26303842b13d515ce33c826889cf027c08d81c501fa082416f8572893b12741c444e389ce22cc271815d18a505665a5894b02b22e1a3a4c2430419128625087488eb31e243ac8d13084e34823acc4250eb120c641887de89c7055445942758332065450d4047808e138c13a48ef868e11041a248ed813e23ae00b8a0891d300544cd48e798ba123c628402183a607540108709030d23962f9882c90ff004c487457186be15c43694211841e084438a827b0622090a24ac4a1092a21fc39b48e387920ca60e580be854f029c19482e1054d145e2228118859b15e42ba82cd0a2d238630086030ae919161098645040d113e2708463089d237e2c3853f11bb10646c048db8b3a165246ac015178d201e2e8880691a72ef4468c01512bd233e5e888c9802a25ca463c0171291231600a89d083df07bc20648c3802625d245fc09d1711224600a89b890b7055c59a485583161892425c01717051efe00b87be9087005c3e0481d833218923bcc0170ef11fd664b809f16bd1e1e00b8bc08f070db42d685ca8a1f01942874749892a0cb23a3c41900fe1c7a393c21d0e350e5e2c1858708f60e5a22ac45501a90a7e2dc829f0a2d1c6e0ae8136877715ac1dd403187d200c2205c00b08150c9e04e83268b5b0f5c2d6425989fe096233cc313112117f6157878680c7028c03142e3813a0b8a0dcc00f037114ee00387f485470a8c34c44ef898e1d1a275c4c90e9113a627785fc87f719e41de81c10c420fec29e4469834211a223fc30505fe0332147c23f051d0ffe0c98d6e87ef0b9c29f43ed84aa095c5aa43bb9142109c2158cd4851f05b4147416f84a609540b74381833235ba0fdc1fb07fd0a4e45f8783108628620f1c4e1052500c60f1803086132e9c12a8b748527118c1ef808d90960c3a03fc08d00fe0a4c2f18581050e0fda16ec4eb103908e638d84eb09bd07e62e684e90b9107ce1f687470e4e1c6a0ddc20707760bdc131407f8bc60a4c04682dd0b020a1c1ba84fd037614ec0fc81f30bfa01fa0f9c1f304820c2404041f98bc611fc1498581050e0dd429c88550b9a0e040fc83bb1b8107e6149808d05ba178c2c0828703f20efc0e0823890ab06ec2f1858105260a1c1ba84fd103906ee2f1858105260a1c1ba847f0a721c6c2f185c90526023416e8581050e12c415e82ad03f206ec1df477790aa22ec42d43bf8a06142c1df440f83ea103a29dc30700410fde0fa840f0a160dd20fcc42d047102362f1808d057a048c14985e30b0214ec46182d5050e08e43bb86c3098e0fdc20781f90c4212c41df48c3850e0dd427e84de8eef178c2c087770525139e45989b102ae25e224dc4e709360f4419644a5912a129419648c1845a08c4120457f895e0a742d382bd0afd22fe0fe8783043e08744f4462587320d8228cc5510a5d03ce00580f30005035e06380d70c490f9e28c83e68e9b028c15c874c917b02f4001446d8bc60d14091846d0a71049e1aa8126879f0f3c00148bb82aa057456348b991722a7c5c68425174922e645c8a9708562e12418c15d106122e62138423152522de3408628916b213c54848b392c62fd40ac8bc090ab24dc42a8928916326c403289ca915f05540ab8992915b2f344c2815d18f9228e5e28839802a259a38fc71f1072331a450caeb15e6108c57347839446) (ReplayFast.packedGroup 6 0x342231ac2930e0e232c0ab86351a96340421286d30ed518d646582930e0e18d41c788cb05261eb4383815703fa2c343e48b0b026e0874153883291971c1c46588cd0b6a23ec584438f85260e3c504815711be00543ba8d4291bf28240ab838f0526288c47e80fb16ee0054109821d027a062c4fc8d4b127a237c49c49f9831627f446f89f894470e3c1498b77002a3502504c293071e2ddc4d3c9f71a96005449b47c7802a1dae3ba89328e8f005448b46358f5a27ca1c7c2930c6a0e3c149814b02ae1dd456a438f85260e3c31a83950bee052c56f83950bee100c3e48a23067118d60a58b7715b50e3e1c78791071e055c14987070eea2b5a1c7c707196a1c1c1c7461794d6352c4df44c99486352c4c94293802e0a4c44584c91b0635543eb8293111613246c186170c6a055c00a8949125e1bac4d183670716199409a85ff134d18d6149888b0992360c6c846178e0e303a264c2930c2e18d44458747002a13243b5888b122624bc2fc865d13451dae445801b1a96132452c89ef0bf21094529889d054e295a3a3c88b1b2518d644587071a91185e44587070c2e2dcc5b883950bee2a4230bc707111618d43a381571116185c57386eb19b20a9c3328cdc8e8f222c6748cd308061d1c3e48ce68e8f222c6768cd302ea0a9c5d288a1113a33aa31acce519ae185e1ca836786fa121415f81c485270d9c38386350e8e1dac6aa814b14b22944016815714a604d409b818b0526005403f85e30246185c489868b06820cec3e347d7802a244a3b5cd551b1629323a3c63506ce360c609463586ce18d46aa8d67029600546c1890a8c6b359c00a8d83128d116622c8d46871f0ffc69443678c6a0e3c1b38c970296005426443678e0e1d1c1b380150ed635e44a58d4b14111dae00a8419084e1f5c6a5814b0ed51f5e4dc89b7005a01fc4d9476b94ce2994016807f14c10d9e6878d0902ae03ec68587d7113a343403f85e306ce1dac2c147d78832109c03f8d0c8e8f100c5af8ca71ae6055c3eb8ca90e8e101a3ebc015131a1bac6a74635871e109438386351836363439a8d931b2e352c3eb8a069b2f005421289a9113a00b42038405134e0cdc16589a28faf109452c889d005a101c52b8a53090a1f5c03f4d9394a2352c6c8c015134136366c58d49802a35226c5c3ff19d1306e2128c99002a1cd460d46358dce12146b98dc1057a1bec31a4d89802a26fa6bcc4071ae7121415e81c49aaf00544c9438f871e2b5457e8157002a111c6a1cd43126133fe6ab8ba6871f005467f838f15da2b4c4978157088e355a1c7c38f0b4e084c6b98d4b1ad624da6b9cd3d13cd35066a0892c871f010c69e838f151d33fe00a870719fd35266a4899c99ff2e944998d4b13e6064c67f403b817a2bea002c03b00091ebe00b87ae8f8b01943e045d98f8a027c2ec481b813a206a6b8cd71002e1f126b8c09f002e17622e4c4e90b9135a6211893c99ef00544de48a191420eec2128cf68faf1f5c26882d88eaf00543ab4d679aaa34f26b1c017121500ae08d802a972700545c94d61802a24b2185c29106153576266843e9ab3352c5274d579a9627ba6a7cd4b147d35266a58a4c871f064c15e8395071d35166a589f49a87352c4f84a05802e28126a0cd4b13d90e3e4288485071e040a69ec2bd0b4e046c36782df0dd918361c5860c909f1cd442788509a7300544e34d2f802a2772693c015136d344e00a89949a0700544d649c5802a27125c2c0151709340600a8932973b005c5ce4cff9ade2c32646c9471a962812641c01716bd308600b8b72983728f46a5898a982700544c54c0f802a26725d6c015131d2e9e00a892e974b2ba44458ad69747005c5c34ba1802e2d8247ec8fd04012dde10d8775029a08020a5c193088e052c0bd48fd829a04da47dc42506720cdc202840709b212dc23183e309251b3622d8646820b1b3408245e788b62dda2bfc2d71982169c10988fb1a9623f2153c2bf0a19090e257857f0b4e370415e85cd04f6090c2f382a6856310bc1584b99802a2532264c99b1a96292a1eec5c909920f725c9c017128d2e1600b894c96cf00544c64b259af2172a55bc42508462c3a559c91907fe273a557c01716611ece03287b2894f02746c1437182260f5c1798485094e01c4074c0e906a501c61b88070825b0f540964a9f95662a6e20c807f0e1d2a5e00a8960825b0e1c096403b811e00ea511c74715b91166148845894370054507c9d907fe246a504cb8b07fe282246fc5e311bd278e1ff8b1c92e7178c1214907802a2462482c9f5088e2b62481c77515b124060ab877515f50f561ea84a7071123fe69c82550bb62c5247ec015139512ae25582f291f71c9453948f9891e04ea22cc15708b10b362ce82cc8433072c10c48f7884a1cd247ac1930bd923ce20c865a8a7300341de846c88b31dac10742b181421162103c15d0dd507d621b85ca81b7029c2f1807f08320d9c2c182070672036c1c582b1024614e40fa88c08daf178c03f841906ce0ce42c1838b04261b5c09148f18896194246dc4250da522ce09d8291043108260bf8291026e084c104446f832605f4459813882df11bc0b7455d8e2e157435948b584aa176a43ec24511b516ee0ca887d0a69153e0e7817f06fe16ec2a7454b872a1d52064c5f3039e35bc2ca854b02fe05440c882990191))))) (q (q (q (ReplayFast.packedGroup 6 0x191c257844504c9191664a829b0b1a004c101885d000e191228dc01704ae146c2c686de8a3736e400383c184ae163428d8bd086a3005c1a7c013130d08e6086823882cb05946c241ef83de0d3c40780a504ae005c6188975185630ec1af83370c921c8a1a7c647095e1114132884d1871099612b8265021d07be0528d4b00b607bc5d08c2c83df005c6158261144d025e05283cf00b6352c32384af08a6115c1a8834f04720cb41e0809700fa07bc20046fb8cce2d1442f8a128d2f2ee426b8aa28bcf179c5b644958c8e12bc11c443795ae087c65d434398ce135c5614109886e1a5c084845308ae0d3c1968343050d0d2e386834b092a0122376c485027516a62ed85a9161d0996148826480eb2d1c37681cb01b20f2403a46ed830a062c09c821b15191b361e480d88d97005c5c546a3802e2e4234ac21b1585192e5c181d9172d18d613487488423029c108462b951602ec5464623843e2f322ffcaa5043a2b32208cd530e4612142228623082107c60a381f10291179e5b7872316d1176600989b8860712bc32382bd1b820c0c2e74343876a0d0a031c2b900c61a3c38a45bb82ba0d7c3b84599965e2d5c39389448b2f002c6dc44b984ae21cc334444f8016034a1efc3df089d0a7e25c829e8b230cbc45043e7875e1db2084c437021107960f283e68aff027c6b344d38f661ed21fec42f07f90f4626983d08a1f143c45f4477814e11da0afc4e502bd151e1d7853e817704bc05d41bb84f606ea0b7c27102dd127e052849e8a37095c100821b15a1137e09d8b58899325d40098b468987029c2378a311a961bc2252c01312b9127e252849911290f3e05284990f790e3e1c985bb1aa5015e0b580bb00ae0e3c5f6802d17d22a5c6a584a714322f8454d8734871f02ec02b80171665015e0bb816b0b4e370415e86fb071e35cc08d825f038a1bb424f82df00ae09040488d8704dd0e3e05d8015002e250c6a58d8314022cd447b8a8a8527109454f417781760a4c5f28c1504aa304442b885902d605dc05c838f143a0f3c5f9839506f60ce41be83cb096a0cd422785970b32146c2a38150879f360c41c438f82d602ec6a58838852702ec00b8b39017605ac00a89671a9634f20bbc0bb047505ae05d859102d605dc00b829301761ecc00080bb0e0e172c061836d099a21b42538805000a130c21c803d07b6025c1a9870b0786139411c429381761ed2002c001000905de05d80170ebd05ae05d8015002e02744a140db802e250a05dc0db0e0e05dc05d838e81bf02941e740bb89be05dc1498015002e1e6c06f83cf0175037e3cd8cc113962e7c6a582bf02360aa436740bb8ffe13244c98b650176037c0b58ca689bf05dc14984df002a1b3404e89cb1a96052c53944df82ee036c00b8b77153105de0bb85d90bce137c2bf8707079e2b5a2f3c5d90d9a176426f857f002e00544938d4b1b06279c1308a9282ef176426f801701b605dc3668aa082ef055c0bb45d989be15fc0ab80db052600542ec8137043a2b6458c8635054e1bac58b45d989be055c06d8293163605de6af813d02ee18fa2bfc01705261e5426fc1570eea036a24bca3f1a962632158c9f71a9624da06dc01705261e5c2ec849709be036c3668b7a81b7036c5d482b1141a352c00a89548563055c223888b16d1036e22d841308320ac42bf85e702ae111c06d8a631a96192a06dc45b08260ac42bf8157088e226c3158d2f01b6116c06f84850bfd18ae22d84130832352c5438a8301b62a1444e89fa8bcf346c39a8a7d1a9600544ec457f88b6104c15880df111632ac0b58a451a96344a26fc497052633d424b84df052623d400a89cf1a9629da26fc88b092e0a4c6624497892e090c1e784af0c8e0a7420c857f0bce1a246b7819319fe037c22b8b7f16f2227426f8b7c8aff037c5ae44978526125c2bf8d6f032618aa2bfc5a7042635ac2bf44978526000c24b8c9b16ea0afc338805f82360aa407e805f0d9d125e149888b0b4e0af45b1811b038a005407e849f11262642158c0df092e116c1e982b08c57356431546359a8a24d22ffc74508e6361c1a945d985261c1c2ec86350b4e090c2ff82130e4a222c659463599c61b345b945ff85261c1c00a824314d2352c4de4293802e18d42ff82930a9a072c34a81570df218fc44046958df21a8a31ac2930bfe1dac34a45ff8c6a055c2ff829300ca027438c814b01f61dd400a876310d21e143658a928e331dd43d546358bfe0a4c5bb86a28bff0a4c3e2869502ae005438c80a3013a111c07d894916f21b2c503438f9612086c3208d2a86cf005c3e1429385262ddc31a838f05261f1c4658d55002e00540ab8d8303fa249c48486eb06ce23f449c838b0fbe17fc09a48cb85260e3c31a8d83002a1be449b47c7871e0a4c38388cb02ae360c3e348cb9b06362231ac63502ae0e3c14988cb134e052c3ba80151aaa24224d3c8cb0c6a0a4c00a88cd8f5a24b2465cd83071d18d61c786351aaa005450789928c6b0a4c6a58b7713ee052c56d438f8c6a0e3c14988cb002a233437c893091f7055c46fc775152523366a588cd0df227c2466c1570dd61be447e8aff043a0a9c58148cb871e18d414986f915f920ce0c586708c6b0e3c31a876b82ae18de31b86708c6b0a4c1c7863516ee269c5bb839506ce005c54c46358e0e18d41498af90f5a) (q (ReplayFast.packedGroup 6 0x2d1c4618033806601d406f8031014e352c2f5805b002e213c59b40df8062029c6a580df00b6029c00b80e70f2209845ca40e7941635ac50682130e7e351a06fc05b0062029c6a580a7140a09845d04075806600c40538d4b190617d44758447002e01d2020c7230cc21c92019c05b006200cc6168bc3014e352c47a8a2c806700c4019884f185611bc5e04033806200cc0538d4b144e28545158a3113d628d406f8a3b0be61d0c51b8789079e084c11682310fb604dc07385fd02a61c541208291012a05fc02081cb069a01f206fc031014e352c4f58a1514621b5c3a18a36806700c4019805b01bd07566188361186904466198bc908de28ca06fc0a71a9630b45168c631786313c3c78c6080a706640d08bbc806700c40538d4b0066098444d8a32806730ac62a8a2b18ae314c13a8624806300cc0298031012f005c41d403387ee00cc02d805300623084201801716e2281c3cb826080a700c45a4803100b6014c1148a2907ee30f461f839506720df420c84850c99014e0188033045100c604b803100a6037c00b81110256001c4224111975e21141fb8007111a2e3a06fc0530062037c5a18bab02ae1dd455040df802e014e018809700a62d6406f87050255037e5ac8c8700b631a463f80df18b60fdc1a740df83b2189c37740538062014c04b40618fe62b3a029cbcf08ea1bda018c09701be014c030803104e2095400a8205052200fc4a9895112aa256c39888e4807f001c6dc403180c2014c12a8097007e037c0ea81ef00b60954102820102220a440638189030e072c0c5815103f62d1459f8b37140217cc1ca80510b2a00c419a41fb82ae086c54c41d580c2014c12a803f01be07540f7c3f7021205b411f81ef10521c420f7c77709ae08044188b4083ab025c029806104aa037c1028201052204440ea821b035e2a620eacb3d168a2cfc0ec841100b62cda0d7c157043218fa088cb8711f62cd203ac85b170d018600b8053812e037c0298b5100c2016c5a68075165e035c0958a03000e003c4a28b4b06be1a8203ac6f9151901865aa8b5b0be62d445a9855111ca072c2a483c9010201f427481fb00c22cbc546807516ae04245a581d902c604cc4a28a0307461a9203ac5d3043e15da030cb550aa217cc0ba8061169601d40ec87c9169a000c501839300b21ea2030c3f7128a1fcc5464053812e095c030829d00a60444250405384ae08141008291018e061c0c5805300b6026634a8bc280a7095c100840300a6086c3d2809880a72a9450a839500a5026610d826113d5018612b809701be09dc0d7806101320764099820504020a441098187035a13e40ea805b068507562c38419086210d43c5833907b6200c516409980b6318a030c1af04ee025c06f832f04ae080410982050522061c0c4818b039607540f781d900060a3c168801100c2044c04c8c61105a3192168cd4b03920c6c17286850b0507be0f78316835f09dc12b809705a2095c1028291040206bc0c381890026062c0ea833d000e22340f7433d921e25fc4c1862513010b4604b820504020a440c38189031607541688653062f31e45e485ef13010b4632981ee853b095c06f809704ee0a740848375051d0a7614e8bc10256001c2ac429d84ae080410d8ac084ef037c04b829d04ee0ab60078db8853b037c04b825704ee0a3c084c0a502110a3e072820084ef095c1028291031231746298c5718aa072c47240df81be025a138c3b7094109ae00a894284cb1fdc05a41f5800e04aa0f7c2131592086c5e483c50d8107462a8882d0c2a14c20acc34f16b103962ff821b0c45026663285f318d5025e04b80e502b202946aa8db90132042400781ef03a233f452a879117d5074600b81d083df31245148abf0cc62efa0acc0e50fd62d72072c09701ca02946aa8db907ee0264084800f02b207bc00b8bb3175225543938b3e83df005c0e786fa82b3039404b8159108e095400b826482b307d45c940e5812e02946dc83f7001e026408480e509920f041a740e58b322d4204ccdb9001e02941fb8d55007e191c257829d08a6115c07283fd062e1054219833f067a0f6c147826b0156040c15685610132100204bc09702b22dec5a48b5d014a36e40e8c0151292352c0038a0707fe2cca0acc017012e30f4052805b187e004c4bb8d4b04c228a204bc1ef012e2d545d48db9002a25540038a9d0f5a2cfa04bc1ef1b7205645ac8b6d171e2eac0e78097176e00544ac800715421d0c5a140978cce2eec04b884482b307bc0e8815904e2073c12a8d470cce0a4434b80a50c8e12bc14e810309a21d42138c25504cb2dac26b8a8e82b3029402d8265039e09546dc863f1ade0054333820102620564138895b000e2d12138c05b053a025c24a8419129a16bc4a9415982b2025c5c8426596be2d8400a82611919074605281ef168e2d2c5a881d116ae16741328b5b0536137c2b1859284cb0a742558419169a0ce42848395165e165c50141d1969620ac41380a50ad6016c5a6865316a612545ad829b0be6137c333817d0b7e12140e881cd05a214a420b86b9088a09dc2c682710b2507be0f7881904ca205c1f68017191631ec2ce858d191e191c222866884cb206440b83ed002e16346478013012e260a0f7c1ef002e09946dc864518b6029414e84ab083231a41a783391a960e5451c42658a36) (ReplayFast.packedGroup 6 0x73413f8773190604ac475801702c22e2213fc7730d45073609781cc84d319dc13440cf819e01045fa8d1d116a2bf210ac0311a21033e0208109042a033c3288017088a09fc5ea80a7166909fe0708157002e237a10ac03112022fca084c21500820424003801704fe1dcc5c7427f8c82084c0a4818b1ade09de3b98b8a821302ec018810917fa1fa45fb80bb0062042400b8b35153606960d280e0842b010410a8277000e000c04e8ba284ef02ec5fa4215842a001c13b86710cee04ac001818b013a23ac13f86250d9509fe00b850e84ef08540038003013a320a134c0c1190507363d781cc842b02ec5ea816b1a962aac0b580bb17fa20140e48bfa839b00c40b18bf282c30e6438b405b8dfa0622020c04100b609a40b08031017a352c1478a3910ca28ea0b0c277006202f46a58a31003631ec0b08003000e2f1a0b0c39506f60f2c1be848b090e217c19c84470e4a073420d821502c109de01880bd1a9609dc1ca80310672106421287a7159e01fc3f48ac884ef00c405e8a3902c61fa451987fd142a09dc1ab835b13d61094373821b067202dc24582cf027109de19b866d083201fc51b4269806202f46a58a2f04d231dc14d8395006231d4333837b03960f2408780bf169d09a6018887910ea16d4636839506720df41bd84b509b61a84248835706b6363a02dc041006202f46a5805b04d209dc001800704fe0a3e1ca871706720a062128ad084ff285437c89ea84ef289c61d8275872a1c5a134c05b006202f46a582690ce2000c0c58007039218f40728735027228520e4c2bf0a9a19c415381c9055217942e44269944e099e47b8abc80b700c405e8c2f0006001c0ea8bc4808300c46288c5b18ae314c02d8c2b04ce09a4473804118b909a65608c2b18b61fa462a807f083209a45e080070cb61dcc5a542698436196c3928b4b018228aa02dcc5318b600c4628826704d2317402d8007025619dc62a863b0e2d09a662b86710a9a0afc153818b0396074462a4267958231643d3858a84c3109455d4243884a2ae211fc9e9058e289211ccbfb0e1e162c55540a181760282108c2111a610866266843903e6178c385835309ca0b72108c805161908260bb80bb181907be38b8d0483d3199c0a7858c83ab1be456241c38f3a0c245a74159981a05dc5e2410998a202ec5f940e3847201fa050cb130f5a34b2024cc4f1a12334c5f887ad15f100c6050803108b604240248737098a00c422d877305c6038c017867c82130424018845b02361dcc171811904fe098c18a82ff05ee020403c860b0d91044612a89b8821300c422d80e182361dcc171811901c200a413182ff00f1033e5828d1f0f5a2ffa050c0310142116c209811b019d029e171811904fe1a3c131407797a2320438d898880c704e438d819312e9016e5e086f9158101062f9829b0b8500fe31d8500806700544b2403180621d3401982ad008200fc01880a70066355412180630212114c24f850504220a94157832b0c6a0c840e1868b06a22d645b68b43176a1a245d74041807e00c4019834b008220d45cc8b4c808300fc01880a70066355402d824300c6111400b8015128601044a340638e6e0f4c217849e80b700c405380331aaa0d2c1218109042201dc14882a5055e18d419081c300b60444345832b09d6133a02dc39900a605f40ea403f806200cc2e5836d086610bc23b83db06e60ff41a9403380621d34019803f03de018c01fc03f0066016c0f7805b00c700cc0ac405b80b600cc0f48031014e352c0318b9d002e0984508406380c600c20f4c03303d200cc5fe8d1d195e00c40538d4b14ce1e4462d41ef802a005c4ac41e98bb22e3a031cc39179e11bc51c403380c607a410c81ef00b6082413a81e9006600c40538133043207bc11f884f002a242a104c03100660f3c053813303d2149c10c823304ce0bdc1348281060210c41ed82590412111418185f10f62062c1488245002e05f42f34275802e25345ca8a950daa2e6a11fc017043300cc6dc80070432016c5a6805b0e3908660198db9000e00c40538133043108c61fc8384843307bc10c884f14050866427887e84131cdc02482330862099c1ed832d01f20fbc1a941ef83d20bbc0f741fb9706004c4d641ef969615640f4c03f006503be00b8b36812725ec0098b4c80d7005c00a895a80c7018c01840338062018c019405992be004c5984033806601ac073806b002a00cc03580ef00b607bc0f48031014e07ec22280490e6e12142628db90022024c108844305220abc15280f908e618d41a9832107921c0c0eb807900b21db4104813b06fe2722104c9c3113627720fdc01712b625444aa8157039e1c8c122820883df01ac01982ee81df01ac01980ee83d300cc5c9806a8083242c4ad804112a903be05d80e7802a036a035c06b0066037e4ae807580262cba035c05b00ea00cc06f80e7006203bc23781e900d62d442b88b5683d328dc2b88a3080d700c40538211055e0a9431a832103ae01ac0248737090a03e420c80810da60f241bf8c6080d700c403584990f76106436984c281df25fc4c287431255039e06f80331b720f3c0088093079e01aa049c03100921cdc0af8431065a0f6c049807b05f603e438a406b8062114c22b84f1065a024c03e807b05f61c540eb80f901de07a43dd88dd00d5037e019810a80eb))) (q (q (ReplayFast.packedGroup 6 0xa4449681af030e275c0da891a839b0ddc0fe803d039302ec4ed87ad128106ae00c81ab06ee07f401e88908357006412a837703fa00f402584e30356005405d89bb136a123c45981cb02a106ae12a80bb002a26ec2c6898c803f0f24041826e80330ddc0fe803d003206ac025837703fa00f40e4821b084a007a0e4cac70eee0d7c3938771159906ae271877515810066025837703fa00f43f087dd12fe25e44c3892b0dce10943f7848b0cb60ce400c8390809700c41bb81fd007a012c4b380150355012e0d5804b002a00c41bb81fd007a272c2f089d283570ddc053c1fd014d012e018804b035506960098b4e809707240d280150062012a0e4c031185e00c41bb81fd007a21020d5cbc500620ddc0fe803d107106961bb81fd007a00c44be80bb033f07a44ea419b9a8e273a08fc01316c5045608d81f6821b0e54059c6a518d9029e0188027178a25f4025cac50fe631b2013c027012a30fc1b38163004e025405383670095029e0138095187d012e01380951a96000c574800919a630fc6728031004e02546718be3017633bc2128a4d114a229c00d8157066e0ce4203835706b60e8424684bd1ad604d400b86310442012c06e80b2812b009c0248095014e06ac41240a79b0602560248027012a210c0328824812b058c0248027012a029c07fc0651085029e0138095104a012204ac027009203fc04a8d4b006204340538395022a2f9c38b805717dd04560c980bb072a35bc0f740a79a96029a086ccd717c21e4452540ff804e012407f8095021a0e5438b811f033602ec15f8aa9084a101c00b8485022a2cca0cdc8f715ed047e5e980bb1941043604a8be1192e02ec67080170ca208545b840ff812a352c52580a7943202ec52d848f0dce27ba04ac03119aa00c46a58aeb19e200c45f28157017633ec5278395115622a467a8cf90c320df419c83cd079612d42148135002e1a840cf819b07be187c3914049804e00c40248177188101260248027012a02860328c3c812b352c0248027187a28a447b8abe8093009c0188c40804f00c401e8049000e029c1b6842d06c6133404a80a1034a047c04e80ff004e001408688ef08fa10f40a981c90f7212fc10841c9997a32d443387e31975069600380311036000a050c0a1014d047e0b18048814f00f402480a70062058c05e809d1095029e0248007007a029c00140ef884e162a053c031017a313a024c03d0092029c08f80ee821f0a6c08740ef894e03ba08fc0a7009200f401884a704a60a3402085a8814f0124050c36d007a04246c1872b013a106404ccc690cb62d32024c03d00922fc404c80a7023e2ab42128017034a2cda024c03d0132029c0188049017a352c0508d2b0142055c2238a6e814309542c680a0823f00c46838c01017a352c534844702ae348a053c099007a047c0e68bf1181200f45eb8031017a352c12a8aad084a00c405e8805180e07246028c0b0e46196c22280a7166d073601e8099039a34ac0ab8775162107360e682550bb62c220e6c7ad0bc22b5a024c03d0091047e018828d1801026608f803d0062313c5e180bd1a9628b40c980990271047e01e811f03872f0c37c8ac2823f00f461641098062317a04ac12b0cee042201ec1cd00790106004800306da1cac20c8887099a1cba01ec041094e0104004836d068e030c26680310386000c07f800507860814148800906da0d1c0018005018603fc266838b00620dec1be83c9090a0d4c238869f11de00f408f8095020204340d986aa821b10e438583db023e0d4c040810d03ae0c4417c86ab02010736020817786da00241a380c3083205da0d5c36d0e56106444381778716184a084c3c301ff142c1fc803c819f00c405e8162808300c406780bd02c60102070c0311179010607f80e1019e01040e68109029606aa084c1cd0082033c07080ff021205dc5bb81e913fd073602080cf01c203fc08481cd072a02ec018837d06f612141e486a106720d541a982dd0ba2223c14941cd817605de4f48017084a06945004109806202f46a540ff8062033c05e816301c200c406780bd0082352c08480ff006205dc60b829b1a8e30420bbc031032607a46b78d3e81ff00c40f48a7a81c300c406780bd02c605dc06780e10082073401880bd1a9603fc130823f072a1c5c60f426196ee27dc1ca8717164503fe07f823f03570e5438b8261067103fe01880bd00062ddc0ab8017026a062c14783950cd6214438b8485164e2a8c0d582e701fd0a3e4ff89e70ca2085622280a6839b00c405e8d4b039a2ddc21286b317bd0736572827513d905de01880cf017a058c02081770062303401888fe82ef00c406780bd1a9603840208177006207341ca86a106f60d541e48353088a085460b8c1104ff305412a8722842b00c40ab85650eea0a446af8b1a839b28743d689f482ef01040678031017a352c5ec815711fa086c48240e18062033c05e81630082033c0708177006202f405d8d4b143e23dc5584177806202f40b1810980620822070c031019e02f40b18041019e00c40bb80bd1a9602ec00b810901c211142048405090a10940e282bf154d042631588f71401033e0208109019e073468f82151746168407041cd839a09a6003827f0ee609a213fc00704fd09a600b8b8f04aa16320e6c1e917fe1eb458240cf82120104067800704d2) (ReplayFast.packedGroup 6 0x92401a805712b901de27f850b08ba0f4a038c0110afe00a2037c01500ae25a201ec707005100be014874d002100a60178c17114630545ec8bc5039e03641e48029047500be0088077005e2ef45ef848f154e028c01e86e717a900f66c188d0805f01dc017803d1026005c038403d8022028c6c18017094900be03b802f012201bc03b803d06ee004405180bf00520f2430740bf839e045c08d81c501fa057c129403d891e00445e0860f1afa0f245e6826f017e00a401e81ed04be075a048c0110146360c048826b165d024600880a31aaa360c1bb80910b420c9a048c50309fa0772017c0770022372455d8bd1168a02445ff8425080a111408c82e304ba00bc1a983c9032d00be240802f01d502460518d83119101de008809117be2ef45eb80771662096c5ee40918022028c04880b9002e0a3c6c180de812300440488c0900ee2d0a048c011014602445978b3715160f5c06384dd1669031e6c1826a8123024400880771786073c01986cd005101de1eb8076812300446058bd107ae202c03bc0a300ee0242037ca8b058e2cd2030c2e112e5004601880610022012e383802680230984037806101a2036c02582bf018e197454d8011000602f4286896301da2fd206dc06100de034402582bf01b6197415582a70d9e20340738aa501ca2f1a06dc6710316036c00a896912d605ac3128d551219036e4ae8bc71792189450a81b31aa90346383822080971c1c02540ab92ba095c068406f84c2018403788d30e0e012c05580c71536036c4ae81cf002e05fc4a1830b080d036e00a80d197821b4c5e340c7818e005413240c7853a2a92055c0d112c901be030870700de24a44af896512ba25a40b580031aaa243400b881d128625ac08d897104aa2014102896f052201fc07e8341015501be06d80610e0e012c06381b300de000c6aa88d5049200545e780e500fe0d0421c843b07660f6c33d826e81cb2f3407285b0818f031c0d9c0130459031e38382111aaa031c0d98015179106ce40e829281db1b4c11c8bfc81a32ab45f888db1805031e60c802d18390186018806080eb06d4013407184ae1aca025c04b180101be00a8aa480c301840378027036a0f5c08982f3090a12a4038835300ea2f94554833117c101d6222840904fe2f12037c061004e305c55d825106622ffa030c2610486012c03088cf00de123c49486e712c501be121806f00c206cc4678075018e0a44025848f002a03b45e7407584860184467804b0d6610643878651088a01d404e83270a0603441d6429d978217e45e4407580ea0a74545825b15710a760098b350bf22cf2132c92912c617e44b541b3802222f400189630026134a030c24300de018400687730096233c124895d1286096c4b84061919e06cc4ae801712e2250c12a80608367012c46782650366123c00a8bcf00262cbc3678291027509961328293802a2852132c04b002a05845e440f18ba203c2121c26504420984121806e851f095c2888b2e84870f5c08982f3090a0a3c2a186bd1146101c20c870f04ae090c3218586851f0bcc0898011000603dc1fc8226851b03442c04265914609444b2821104a30f5c17981cd090a0dac074406f80de094404ac3770129095e5528425178109460378261119e234c128895d0b1a09544b842518096123c00a8013165e0a6c128424384862ff2129c4cb096509461bf88e302fd06d61b685cb0e1a16b206dc015177901be06d825107ae094c01481b50fce0f5c13282570b1a207c1eb84dd00dd00a604e8773017e09bc0f6802908fe075a132cc1717fe137455d425384a609864b08015177d094e129809d017a06d2129c3d70006004403b82530369095e5578bbc84a7207c1eb8253002e1374552425389ba2a2a06dc0db04a32f0c013803281b7094404e870d0f06036a128cd8307ae0224386801d01b7036c124c01500e9007600e80be83570c4c0d5424587e6089a0d5c32104ba06aa11fc4230f15017e6a682b900be1c02116c16b09d908864b28211802a2f0a0f7c50309fa12ca0eec4b305b107361c2838909520e1a0e4cbd500ca2f620dac787166906be6a58a1483572304106419786fe12140e28291057a05fc0e78bc5091e2f4206dc0db12b9024608d808104de07b40eb82af05fe139a03bc7730236020413780550122126c07e406387f213bc137403d8236028c3948119019a08b428e401d832e09ba00cc01d036a006200ec019002a006412a837703fa00f40e480630b1a0072031c01704aa07f45bb89271276018610a8722803b23344c94019803a00640308c7e803b00641bb81fd007a261a00cc01900c6012c1bb81fd007a007410d877504020574122825700ee2d4428b8650803b0064031804b15a2123c3598419117604dc1098acb01e217442c380e48033006410d804b003a109c26b84050b1e15e200ec0190436018c1bb81fd007a06ac016877502ba0074456826518f106ae3ba815d0df230c200cc01900c61c9c563401980c600640d5802d159a22ec56484470a7227aa0d5c8bb0c6e2af2031c01906ee07f401e81ab04361dd405882010272080c3f08257049209440ee82c5128a0c9437b80630152243a0d5c37703fa00f44954019803206ac0d781b5802a0ddc0fe803d16ee24fa0d7c015009609541bb81fd007a0734247858d0e2e2ddc6af8d53072a)) (q (ReplayFast.packedGroup 6 0x19406980071ac202140d581bd00ca034c00380a5058e05aa0dec0a5010a00c40fe80151322001c0fd80d2810b09a401880a5037a1c7c3598017002a2dbc0428998837b029401881ab03fa331c0de8a41026607ee00b8798837b00c42a58ad8835702941348cb1035607f40de80170fe906f6069800716cd06ae0188ca50e3e1acc65140a584d200c40fd80a5041a06ac583806501a6001c68041ab84d207ec052820d0356002c0698065054906ae13481fb014a083415a8065084a034c293800703561ec41578b84835707ec13480a5041a01942938233041e0bdc0698007057200545c281ab0f1606f44e042b983f609a4052820d00ca034c0038746856b00c4152800719ed0a960fe8d7101a5083610680071a0508360fe87bf01a502960fd8269041a0a94052806501a6002c003801512120ace13a8940855f06fc08a40a58062029400382aa814b07f405280d2854b0a9400382ad802a24c2152c1fd0442034a106c1fb041a0a94032842501a6002c0038015058e1cd449242a583f60a940008233041e0a440038031033700540cd42a583fa2094069420d83f609a410682330002083c1488007002a09166a389b4841b07f442180d283f707ec106800b039a0a920fdc245041a09a4051826d1a9607ea122c20d00160a940e682ac841b0a9412282af041a019400a816312650836122820d053e2712106c2a5048a0abc55b820d14e21e2c46b88d90c5a35f419c8337002e136425b839b08c6023422684f7059a34b2106c0650eaa18b46be833709b212241f184630242238418784ad0d02156c00a801706ca1144327859d042615d410685b710f90abe14f824504d2340a122c2a5055a0abc159824513f90ace21187350d6627fa157c42500ca1acc00a8339072a058c49242ad854a09a41568015053e24c2156c2ad053e349a156c0fd002a0a7c4dd42ab802a24d2152c2a500163722153c0a31a950a961528031053e2312152c26900620a946838d2300622c1c21586d3053e26f2152c26900620a9415389f5162a0e54352829f12690a9e018829f08560ce41ca8a730da62462152c031002a26bc14fc0071b910a4e007889e800b0db400285ca84d3003c6e442618d561ab41a4425f997632fc3a78cb684830e642d5837c838f071c2b78144835f002c0d74165848206dc0b2404b833e009c0da819f0096005c018800702c61dcc0e4c1c916bd012e0cf80750095033e26085788097067c025819f04d2033c0cf42498492048a0cfc015033e097c4cd800f0ee6231a12fc015033e098412f898c84c300540cf8261002e0a4a14ec773124d0a4e408800f051f25542ee895884ff1dcc4a7426b8ee62562130c261002e09963b9894a84c3000400b894b023626e412a820505221b3c188831b04c6115212fc00f002e1dcc4a3425d801e1dcc4ad41118222081212dcd1715f6201468c42578ee62a3a129c3b908760d22080c5cf09d2040209fc5e300fe092409183b3027e160c23d843f0a0a103a128c3af0d75067e00a819f122624bc018899f084a1cd4198822c833f067c00a803104a22644496833100622644496842512221cd44c742518e0e00c4197825104a6242448b85f9123a248c12a84d7124201fc2f1891f0492128c29f425384a624cc1ca837b06fa005c1e48485124e00d601a82d884a709442da8425066e101c202833907c6118c26c8395074204843f2849284a300c448c8935137a0e544e9825500d20ce426b89cd083201fc4e8419f802a067c4d58913125e00c44cf842504ea085c116419f802a00c40cf8991125a244419881e9933209d44c7419f802a09440cf81e91281067e0188331033d094600a825103d22492128c031033e07a44a088f7139109261df8d5c83d707ac1c24245965609d458741eb875600720c1c1a9028a07ac0c140818102091403c41598dfa06240ac818484871a44107423b804e271211cc027129908b6013899c8443005c3e74211804e33da0f6c0271a0507762a881dc80b70ad402d41dd8a62201c28f41cd80ca000a0e4c06516c506e61ee85ce8367009c60741af877a070431086a90a7a06e40b8419789fa0f640e64021804206120b5c0151331057e14d85b282b306a41598240807f0cbc01f4129801e0e0a08fc2c9053d031e04e80c680ef00c403b40638a16018a02fc09d00bd0066097801880930ddc024411980620b0a052c0a50ef902f601880bc822f18042a0410380222f2a055c6e307ce1034055831d0ec103f62478d7a81db004459f40ab9ada0fc405540eb83420e8c02840e782ba0d7c09440e5875e1cea06fc4b10e76135408140db933e01944cd40d180222ad2063c11b01f902fe04e8b8c8157151c2078d6c81230044608407180222fe2037c011184d00f6148803c80af0a6c039403d998a04ec66440358a0a0072019c11f132100be0ca85ec805312741e38384802300c4008802905ae00ba014c033007a30040ac8028806700d401e8029006601bc0388057154e07240488d4b142d024647b8bd480af00440fe8029006a00cc037803d00e2015c5fa80651a96005c69e8b3a80e32fc403280111a96005c69e8b3680df00f401a803317862f0412b80650e6a06ba019c07111a200a401e8071006600440fe806e80e302ac01ac011006a01660048dc8806b01c402c801103fa00a401e80710c22) (ReplayFast.packedGroup 6 0x35ec126839909ae15e4243848b06f6095400a814d0c061194058875b011a078c0b785570a41022e01984d704aa005404a89d2810f01b40ba8031004602dc0198095120d008e019806d001e008c028c1b10e8204a435486990479008e0e38033002a005c0118037812a268a011c0330062076c21386b300da05d46bd824d0732121c245837b0242238401b81df0116021c10982230ada35940c5815300a214cc1f580230a8a155430f8150810f2384090800f0af215ec05a859f0b1e175c06e86290c5e021c3188d9508d615f415083e100a2062c0ce81290d52049417482630ece1da419d876481170e6430382130ada35940c581530c4a0144444808b07d2141a01bc00f08be119423388ef0af2084c6b2803705161b9422086e083bf009c4d441db812a267a0e3c033023f02543eb40db823e15ea05bc4270d66087c6bd84d71ab6121c12780b70af60b4c31981de819f19dc036c03300da033c06d8ad3009602240c78ad481b7036c067806d0066012c04481c7031e32b20e3c0cf00da036c019804b011200c438f818f043e00c4652857909ae09342c78cae81b700cc067803100da327c08e8c9a819f036c0368031019e03cc019819f0096001c0da8aeb039a2b9a06dc06d019e03cc019804b01b600cc018859104f107061988a4e81b701b406780f30066012c0cf81b50062071a067c033019e036c02581db038204ca0edc03301b6012c067806d002e21dc0ed41c180ca20f206dc0cf00662bbc57980db15ce00c408c8aeb047e04cc4f740db819e00cc577806d15e2073c39c808913dd033e01980db0096033c0c7c00b01c1033e019806d01b6012c43b800b002e0704019806d01b6012c43b800b04ee073c00a8d6f1a8e04cc1628297017e143c10f84270eb6063c06741c18f5e000a06dc03103f20704197803301b600cc08c8d4a83f300cc0e0819f000e072608c8002838301b401980310382071e66e811d19a9070603688770066070466c8a4b033235bc66d41c1806601b40da819e80db066c0e486d100661884141823d05c2070403681c719762b5c0fc8ca30856360429f41f983360fec0e4c06d0066071c64c843715ae00c46598cbb084e097c6ad8d7b0522121418f41c7833601b400581c7002e095a0e3c19b00161dcc036819b001600c40e3801700061ad45b58b6501de168a0e3c033012a01b4609418f831e05ea023c57b008e02da0dec1b90add01b6019802700da066c0058773170901b60de819b00621b440198621050608f416a82e1038e005c16f81c1004e002c00a806d07160df424281c5129622e419c41bd8066009c0cd81bd002e00540e441db84da2a4a0e4c00b0066000c08c8264837b066c01881bd0016177c14d80170392076c0eec0150539076e0058017002a09fc13582550fd2135c4ef41c9802a09720e3c1c1077a14fa06dc01501b604ca0dec033004e066c00587730066025a0dcc32103b607c20d5c29b0bbd066e0198027033d060e4f78a4f14a617e4525411d8ea60bca052ca41072a32ca019c29f014a0474368822b0c4200cc6e0826d0ae5047601980ff81460af431c86cf01fd029605287070065029601980a505760a8c08e8233041e082c34e800105fe060c13e86e8823b00cc05282a3057606e408e839d09f607e208ec3070d3903fe31c8dc10b4e0af4082822b0239029601985e90149032e0ec81bc814b00cc2d3829f014604cc01980a51a7a2e12052c033014a032c00a8d3d002e0bbc4a987a112ad02960528015001600c400b8d4d129d029601880150149032e15e8dc1045e003c0e383150a5502964c889cd014a2462042c9b31376058448a40338e9a00ca033c01513a2273436d89d4806700cc07f80850062019c00380d3013e066c06581aa833700cc033800701a6027c07f803103360cbc0d5c0170391066e019823300ce001c0a4818b0dd2054c07f819b1952329c0ee8caa83370a4c0194067806608cc07f803100ce066c4208065002a26644ca89970be61e220cdc0ff010a00cc5b380cb801e144c06940678066032c033806502d7149c119820f072e120c16d830103362262033c0ff00cd032e07f803305262d9a033c031108100ce019803101fe0214134871f042d00ce042816b01e602140b5800b006203fc6618033111a3292019c031001635fc1d880cb1b5213446a68067006505ae01880ff198e2b64042816b198602ac0d58ca482d700c407f8a4104d21c7c3c58ca481ff028c099816b054a08cc15c80ff04420004003820f052200546a3893a844307f40698065044103fe0b5808505720a9407f8331000e08c207fc1fd01fe034a161c2d90a060c9a15cc293054b0214152816b036a001c0fe80ff00050a960b58085054a09a400a8931127a0ad61eb842310060ce2152c16b010a09a4198823187ae0bbc00ec01d046209ba106c015121107ee1a28da90691066e281847b06661bfa0b5c16b046607f40cd800701a6052404f818b002e35bc32a419b82d608cc01881fb0002083c148819a83f700c4069809f0ead06f600b879e82d70a7c01882ab010a05ac01888c5035720243aa416b810a07f40b581ab1a9602243bc41ab806202240a0416b853e02140188015135e246412889cd014b06646b789ce810b06ac0528085006232cc0b5806502c505ae0528bad010b06ac0528085037a)))) (q (q (q (ReplayFast.packedGroup 6 0x2160238023010a016a036c03100a200cc57789ef01162bac57380650746058c49786a515d9016e028803300962b4c57789ef07022bc2028c04700460144036801500b602f40b180b1065e00c41eb82f302261a1c3638353104217442e28187031602d419889cc816b19d4089405b804601b4058805b0062008c02380b1012e005402889b1136a26e44d9855102260954100838b0d0e084c435852e8163011c0368023010b044c05883d1010902c60188113015e1a1c1e3850b050d025e1ea800f0e1a025a036c06d00a300cc0118047011602c401883d705e6044c057838b0d0e0f1c28583f5050e0d4c41085d10b8a061c0c5805109ba336c66c851919ad02c6019808b033e001c05881c90066325c66d838119b102c60198047006207045254097825a1c2c379408b8066011c0da870d033e003c35d82270161021635f81ad0d760ea40cb81590e160e1c11a86c30b11011e0238085016d011e04b80470066009c042808b00160fec07082ac808f00cc04280310046009c04b819f06ea02d405f8015008e24241598934817f27bc5758ae704ea2bda04bc085012e02de01980271a01025e0428033016e002c04b80bf03922bfa05fc097016e002c0428033004e223415640b7810a00cc01380f70066025c0138085016e0e6401880230ad600543e88935126224dc49d87350c3605841e683cb0c4a146420d841f0346045a05bc9f113ee189c48440978066009c042800f01b5022e0198085004e2e9a042c0b7011602141388096810b00cc0138085017e00c40678015122e27044de89ad074617da05fc00f0ee602fa067c085002e002c3b9864b000502fe0198027010a2e1205bc0850066009c5d6808b012e066c00580150066021401385dd1385025e01980850365022e0428033004e34e2023c015008e0442042c08b04da021401980270062008c0cf81b10256003c0c3813f0522025c00a8031016e04441ca83391abe10944e940b79abe248a04bc033002a244c4cf899b04ea26aa045c08501160fec04b8015001600cc01380e10581022e0428033004e00c4011819f0256003c09f8017002a253c4ad894b04ea242a042c085016e00cc013801504da002c33b8017051e251a042c0150066009c05b80bf010a2784019804b1abe0a440c381ad0d9d021604585f9019e0e641be8485010a047c6af82910b9a0b9c080411f902226e2042c8110109033e4088914811700cc01889cd0116274c1cc8255040a0c2c1be40bf802a00cc01380b700da00c405f85c71ac60bc41cc83c906fa096424282bf0de902fe3ab80171216256c0b08952816f00c40198027012e0054019899f134617e440880b6812f00cc013809680b7001c02d40b5836201fc12486b10362197c23c8801024501b6019804a804300840d486930289016e29d803b004300840d6805a804300840a4403b82ce1122011c06d0cee01b405f8067006202d401d80230eb2085a011c03b016a01b405f8023019e001c06ec88d15fa2c0440a805c819f0ab410683a3047e0cd449e835f163d00ee05a80330062008c575803b0062008c0b182aa816b02d405fc06d0cee00cc01180271a02008c0198027017e033c06e820d002a35a439a40dd80460ab205fc0dd004600cc013806d017e03de00a893881bb008c0198027019e037407b8b0f13e608fc57c40f7802a24f43d0893081bb008c0078033004e036e00b81dc819f00c40118033004e0aaa05fc1b1004e003c3a081bd0cdd017629d8007030a061c35387090291008e067806d00460174033c1b1030a061c0e982f309d61a2a02ec067006201b4011805d017e34ec1988d20817f019c036802300ba036c06e80f7000e058c4468017017d03de1988d2681bb00c40198d371a2e04641d181630d4a274206dc03114f229fc5328065084a1b4c0b1892080cf008c08e8066816b01b402ec00f0d761afc0da805d01630bcc07b800280cf00c40198067016202d406d842b0232058c3c583371a660d7c4e640db8062096a05ac03114e629d452e81d908561b4c0b18918816300c40198a4f19aa33cc1dd878a80cf008c03686bb0d7e06d41c5818b0e0e00c4033405199e233cc1b08cf4806f0a240a14023819e00cc01b823b00da014410f80230406011e14884a0804700c401180370066011c21580b1002a02d4013823f138102d60138916816334943c58a6880a300dc01981b2808f00cc0f64037804600dc0188033002a014402388f7012a26da023c095124100de011803100da05d402380370a4a06c405880b5002a00cc04a854b135d02c6018806d00660eec05886b3002a025433889aa816f02544cd40b18066021e00a81da806f011c0198023006201b40ba8037002e005404380b1016b109c10f8d7b016a135a043c087012a2732043c4d704aa0bac68c40378066005400b81db006e17e44cd87c102c5011e01980230062021c292811f043e005404584270d66011a045c0951231021e0198183016e29d41758a5c8047008c04380330475021e01180870062022c05bc017002a109c10f8d7b049a135c2bc84d904aa091c232875b08a222dc06e408b80660842043c0330366008e0118033001e005c00a80950ee6255a028c09513a1008e019806d001e0144011821f006600c40438017011602c400a8641012a278205ac24f01b6080a058c427043e) (ReplayFast.packedGroup 6 0x33e10980cd8c0e31a2065c6d318c103260fe8093804e002c3b98092817f317c1c98c6e816f008c0b1897c816b0ed410c40b180422d2204bc33100e1023e20c807f0f4d023662f80230176300201bc0cd01aa14741428036811706fc0fb408783e206e411e81710d35021613d878c80df0c8418981d680db32140d08a3680b7009c02d4047808e06d4036806f002a1dd44d580050e9a2662037c1b5008e0e9c5938941011211a44ff406d82ae05544ed405784861ca201cc02b020500860fe806f00422cbc01c8b4d00562d1c0448a0300ae021201cc06d004301bc0188b4f001e021c5a680210aba2d6a010c06f0042003c5a88031169e2d6454680ef16ae038c03f825308da10e40f9833b06a500860438b4d00de003c5a88b5300722d6c0458b470cee280c5a9802116aa2154354408b80de00e45ad808701162d32043c087074e01ba043c06f16a600e4042c70716b501be0438b4b00622d3c0468b4d00de0212046c087169600c45a78377011a025c5ab84230e6a023a04bc1fd0092251404b8b5b00fe10643698b50812f00c45a78717072a023e0c78a02811b2d2c5a68b53006218245a7408b80622d3c3f48b58810f2d2c597808b010e2d6a045cb5500622d3c5a581fd00562d1c14d808b169a1acc2128a8c81170bcc24284de810f07f4043802700620dc45a7408780622d3c042c94516a2236c546403980722d1c5a88087165e003c04284191aee10b41c5835510c22d52043c1fd005500e614d808700722cba043c00f035502160188b4f010a1acc5a6408596a21afc35d87d916a901be0188b4f000e06d40e68b4a80db0064597405980262d5a015c059005630fc6238c4b004e25dc0368c4d188620cc2f7406d80623104247813b0522061c0c585ef188501ae47281cb116501660158027003225ec56180558fe63182015c02b00aa0224514812f074e311437581b50eba25da02ac02b187a2afc0188331188100ae02a802b011204bc37c8ac913d61bac0da87768057015437c8ac1159200ac37b80bd042601ac4958d4b00b227aa035cac101ce2b1a02ec3d702260bcc363848501d101663c583a303421064435853480ab015401881d480ab0f5c08982f3074e0e2c24286f905ea2b0201dc70d0156157c38586e280571adc566400580b2001402a806500560cc467f814b0075016601d800500aa00ac05d8015004e26ac4ce82c7125d0156015803b000a00c402a8ce319ea00541ff899f149e352c32c811880ab00ac0188086805700ec002802b00aa01946a580590cb20cc400a81691271016600a80651a9602ec02c894113ca1b9c6a3848500d60a440e2405980ca352c021805900ba24ec49987d30fa2073c2a7865102fe1c5c359817b07960f3400b8461052a0a6425d818d011a0bb412580c880bb0b1c21281210dce1f9419c8337080a122424683e308c60e9202cc38f01f6055c4df4055805600ec002803100aa196402c8d4b002a27344e78195039e04e42b3817880b300c40654055805600ec15380bb006200544ea89bd0eae35344e7854f1a8e0f24148826f00aa031a015c03b000a016400d805d00ca00ac198806d0f22278a036c2b108b227ea015c14b00b2019400d80bb00da00ac5408459151101b630b845914d900ae02c8017058e183c32883c9088a0d4c1b7802b13cd017601d803100ba1e441ff8d3480bb00ec0188a7714e6073c0bf8d6b0f26159a02cc0310296005448c8059122e0cc44844059829600543e580bb124a1f3401889190ca21acc1c787170c1e005c09e846109c2107c1c68191031a023430f80c9123d001602e803b0176001402c8ce100da009c32c8cdb19be33640e788e519ad01b6002805911d1017600280590076292c3c88cd680b301740068059007602ec0448027002a26ac2ae899c80bb01d401d801512261e444d04059806200540ed899f036a338a002c03b00ba01640368005002e1f046a5406d800a008c00a82ef013e138c09b8213041e0a441224005801a35546a68089000a02ec035855d1709016601d814b00da016453181cf11da297c0ab817f0ace04da036ca1b002a055c00b8791123e242c09b81cf02fe027c2b3405d80760174153803100b234541ff8a5c80bb00c40a08031007601740188015156501760068d4d0ead01460088bea80770144011803b00ba0cc4068405d8046004403881b50c090146011804b8076012c03280511a96016e008860480a3012c011801101a2288447b8c048097008c0088071180a008c0bb8604808f008c037403b804600ce01880908047008c0198047009603cc00581c88047008c023804b0cee014401d808916cd014602380230096002c0288031000600ec04480151161014602387070046011c025803b006603cc00581c9011201440e7801500b500ee1eb808f0076354418286dc80b726e44dd88e5136500ee005803b036e08dc0b240518096002c00b82768097011c028804b036201740c382f3022603e41d582270db9012e019804b0066011c028819f0e5a001c00b805b000e000c032879680b7005c019877316e10146023805100da016c04281b502c602f457f408580a203dc02dc051008e016c0428007036a0372042c0510062008c0238085065e0054484893b126e0f5c08983a30a321a1c36385d110420d4a042c0510046011c04280970559)) (q (ReplayFast.packedGroup 6 0x12400080210fc601dc0264079804202640518079004e1bc203cc099000200840328c53036a1bc203bc0210002112c0248405083212e2024c0a30002100c024809900f1012604c80490012028c01081b50451012604c80a30092026c4bb406d82aa214a000c0310042000404787f0800314b40488023017a3144638802318da000403b82130292051c0c58153024e31bc358806d185e06ac63b409b80260082047c031011e14b204cc0170041023e10d80778f6e008604e80770042028c047802712960054058408f817a01dc0518b7100ca023a03bc0a30162008c07680bb0042028c000807716e62e042ae808e80ef0084051801500ee08e2049c21d11f901de011801901d9008604d80770046008203bc09b0042024c383809b0a2603b404c80a300ee09542c286f90b4501de049809b0a2601dc59f85db153901de0498011002a176c493808900ed026e0518093169200540da8948813302643b18aa3153a065414d81cf02f1026610d86730ede2ec2049c0931526028c5b88b4b00462cd410d8707172219cc37c8b5e8127019405e8796811f00c45ba408d836a262203bc1b5018601dc0ad85ca810f0a4409d8c5680df25dc2fd8c4280c300c40378087011e1c1c05d808d00c2009c036809312c6005c4a189711abe0a440e284850dce24a2049c01500dd023e03780bb00c21c1c013808d152d01be0308707004e00c4036806f188230f462189770da61064211807f18910236011806f00c2310c018806d00f230f40b18977011e1b4a043c0230e0e0824046407981423102037c03100da023c03780610e0e00c4004802700f23144049897c80f310142228407090a01e4161809880f325e439a890e80df1fb4004806f003204cc081406f80c21fb4013806d017a0274085406d81ca01bc004806d003201b403080e500de009c4bb8c430bde062c3388c290326004c51480a9169101b6037806d020501be03680e500c202ec02d406d806201b41b4867e80db0394030802707f60dd4007800300da021c0dc831306361aa4037809b04c201e407a80b5020214dc3a540619b82169c13d80b900c206ea05cc0ff04da18840518dc10be2352c33c40b583f60d242628552813f07642928031158a2b3c54683771092013404f8027107d027e2f4816a80ab02e40348055159d01a6552806900322afa034cacf1aa600c4562848f15a200b416b8abc80ab00c456281d9026627ac4288485091e2b4402a8069057e2af204cc013004102560048395017e035c51740938da631b203dc74d00550116022838903a603e4357807a80db01fc23688970169019e133800880af00c408e8c2e80ab0714546404d80aa01345ab8013130a00c46a582a718e6019401381b518b101560268b57146e0154009898500621c1c00480270146360c62c87a70e6901566498a3700aa30dc02b8bcd032605f439282910536084c2d28c48809b019c036804d146d01b60188c7318b202746a58985159a236c63e404d80da072c15b808300aa30dc02b8bcd032605f4148804d020e031a036c055186e015c42f8bcc80cf027402b8bcd00aa30dc6c18d55146e22b422340598032002202bc05700b20024018806d18e5016602b8c5900b2261403386a518f9019e02b8c5907160e4c1ca8c85146e002c205800280b3001c6e4809480af09a402b8027130a003c3b9805880af1c1c04980571022100c62c87a700ca000c00389850da631f202bcc911926100c02a8c3716ae043c6248dc9001e1e9c32d405580ae2d5c02a80090e9a025443140578e9a00c4639802b179a015400480570ee60afc0078c930f4e1aca02bc74d00562f3433b8a3718fa322c02a80090942061c42a8c8480ab00c4639805518b20cc45664055991600c463980570a4a02645e686bb011201541c5836118f9015e642806700ad026604c8c49006231cc6458067013e324c15d87330d3a062c0e581d118f9027e04c8c49006231cc0338525159a322c0978c91066231640448a370dd631f4456815311ca03140e5868281331be45664093806231ca033cc850806019c44580ab080601b63d3821680cf31cc032851318b1015e033802b1799015651b8c85031601b40cc8bcd0d7e30da020c781032a20ba004c10918c200240498c4f00ae319c02a8bc30056010202bcac3001230fc10f8d7b084e15ec10184850ba20a442dc85cd18d500260498c4f158600245e1805700aa2d34633842709e500260498c4f158631840048213044a319c39e8040801331840498c4f0132319c004871b12f502666308ac3084e0332049c09317863184561842511b625ec01380570131024e04980c1106a027c5a640c1854e032204fc09f12f60304064ca2d00ca1d3447a8c2c813f31841af80cb02ba1b4c38d852309ea319a049cc61004e25ec1af815d013e108c3b88c6680ab002432b883510f501060208a2d185a00244bd81930bdd01060208c3f00aa318c004897b019230b40e180410125032663085fb01922f0a02ac041187e2b0c00481af178601544bd40419aaa07f41cf871d00130024067877b0082317a067c031004e317c0fe80cf073d034e0fe8026819f0db439588f318d1032e21180ca813f009c065897a80af204404f8c61189e015c63380d3000e2b0c4bd803111b6317a02bc109189e027c6308423019e1b4c4bd800700ad) (ReplayFast.packedGroup 6 0xb601682b5009900b603f8419080e1014165833680570064622402180aa00ac0108025005e27ac3fd87fd06ee28c402b8a2b084a1e8c37384050fde0ce41ab802c80af00941d38a3280ab0084015802f0cb201060128ac9004a01944c0888511060ddc0448c55084a1e8c3738339080a0d641ae802d896e13641d24021805601040108ac1005a013456389eb0b76017a016c04100420024016808b158220dc017404180ae015402b802f008200ac0178067008a27ac00d812f146205b4046840680cf00ac0178045164a243a02bc02b004a01145194055808a00bc020804d00561872010c009005a022c015802f004a0b1c43788710042108420e8c570c1e1c5c1e583cd0645014e018832703de0b0a015c02f0006028c029808b0056013402a8057084e008202ac0a300062af2015c0a300062af401780a30006012461a8053011630e42f9809d04261c6c4ba80550d6600240da8331005501560018419084a172c61540538146000c012806118650106004848f012d00be018802f18a2000c6178045014628ba017c031005e01340018c2f014628bc032897d0b7631b2017c031158a00c43a18c6c805b00b4018802500c231ba016c02d005e01840128ac8805f109401280610e6a28cc0328054805b00940308c54804b00bc0168041004a00e43b78ac0805b00b400480410112014c3b780410e0e27ac0af808a80a700bc02081b500dd00b60178041025e0064625802d011609040228a28805f00bc020c00300a6289c0248041040e25d2020c00300a6289c0248c350a4a01040128c2b0c4a06d40044053800600940228c2a804b014c0018025144e01940524053805e009409780530ede03ec4f580650eed014e0128a2900ca14940504025825e000c0298067074604e419a8533026a09cc0f28025034e30d2033c031074604bc00180530086149403e80090a8a0c340338c2e80fb000c020807d0f92012203ec3d702f6072c03e808301d5029661a80490faa25d2050c003185201bc622409780c2022a04ac1e10b49024e0118961017626aa048c091130e06d462d4091800a02440da8029195d024601489968093000c618400f8092003a03dc031014901b603080a880d72af40118069154e02ec00a8ae5125a123c428806513d901a60188ad880c701944cc405f80ca24aa01cc005187900a601a800300461c1c0148039006200ec04b8090807300a401a870700761d3437c82f3090a000c018803900be01a41988cdb00c6335a034c031000633d467880638276055c2ea40298e9a00a202fc70719f60cc4670402980061c1c01a8023005200440188113015e0bcc04886bd090a005c2038d7b167e106461180a1050d00a6001803107ae044c17984850df2005402f81b500ca00a41b780631045017e0018707135201b44d189ab134a01ac4d040398df233e419886f919bd00d6001802301a202ec01c805f006a2c745918b2115da095417e8723042a2a6202fc0350006005c02f8a98807300c401a8b14806f005400140358006008c0688157006a04d40c58700806b000c01180d10176055c09a818b0062005401a8185030e072c148803715ee2bc457a86ed05e500de0ab80bb012618fc5948b1b165a085c1798419090a0de201ac027125e006449940218d660022001c00300f6040a007c0691591000e0ba812f0006026c01b4003800600240188677145e026c0ba8021012a00040098b4f011e21441bd8485079200d2001c031000602dc6288039145e19dc5e2800f18de31b40328c710faa25f205bc003007201145174001800202da05cc0010db102d6000844e8163000424b40a98002037a051c00111e90286000828c805f0004017409f8002360a04ec0010f1102660008526811f00040b140398006003c637807b178a31c401c808f18a21afc0c5836118d9023e001807b178a00e400080b3016d00e6001800f18de0e2c1d186bb18a1003e0018031001e01ec5e2400f8062000c0fa897d04a2314463686a507160e142b486c480071d3401c8001025e05d4001800f006d022e0188085810a002463b808b01322f42045c08b011e2b42045c0450115023e0478001011631dc6c189890026101c2028b5b090a1114161408f825e022c63b8419084e01342e58989190205b4046c15d015a1c6a045cc5d18ee023c5684085806231dc042808b18b902160468001010a28ec00183a7001e32245e8820719010216022808518b9026604c8c5d0137003c02e4099800204cc51d88f715a1023e0428a3b084a1cd4198800881170cc45684087800204ca042cc81000202146a586d313110216018828118ed02062a181ea80f3008c004407783fa0012032c0011a9501760008002808b00046aa4037800200ac02e810302c604cc01b8009030e0f5c0228112806f00040998163006e0004099806513d619c41638a3a80cb0e5438b867115a210943698c8080bb040c0008163026606c402e8009000206c40b18049084a17e402ac9810da631e2024cac900aa027a01bc90f11ee24aa015cc2b00420f946298c5b18ae1d342cd8c5d00562f0401b8189030e072c0d888e518a900de2cd8c5d010e316a010c00118561d34013802b12f22f0433b80131696046c154808102b2041404281810286022c01b400180020194024809918b601240108351014601d2024c09900f2))) (q (q (ReplayFast.packedGroup 5 0xae018801f0632267a012c017003e005c0018023003a0094008896c804b000c5bb8034803f00a4013401d806e005e02e8017003e008c00e401f802e2ef40038025003e012455e88db12e90096018801717b2008c617401f803e005c5ea80231855007e00b809b003b2f6c0088017804a0074010801716cd00760108015003e007400b8043004202ec0f48910803b007c18c8017004a010200dc3d70039005e00f8017003600ac017833115a500be017801b0056007c010833115b62b7c5718d6b0be6084c10b809d0efd00be010801b003e00ac05d833115c900ae00d802f003d006e00d8025004202ec658801f1946123c0218a3f194e1c5c0ab81610716079c09a818b0a7e32ac0788cae8037009400b8c97004202ec658801b15aa32ac6538157026e19941098cad012217cc04e40178042034c00b8b7707ae2a3c56d815715c60ca431f4025807600940138021007600ac0ab803d0eea304a01ecd61004100ae6ab8020804b00ec0da83a70056008402188af0eea0092015c043005624b201dc03b0042005404f8992807700840ab801f008602ec09b8213007627b45728adf15c61bac2f98add074e027456b8ae1091e35d42de403b804200ec00a809f132d00ee010804302ae02ec09b8225042600ec01e8a4701561bac666403d804202ec02381b5002a02742f98994807700840ab8137044a084c00a85a5052200ec04f812f0042055c00f8043017605b44c78999015a1aca01dc01f004202ec6678cd111f232ea00fc03b0062007c02b809f1321007e0188b63004202ec6658043148232940228cc11ad6084c01e807b196601a4389837b003e013a01ec03105e61694242803c808b00c464d80211982055c4814043808a00c4021805700ca2642021c04300aa00ba02bc015004101561988021002a019449640438086010400d80b080832d9c010402f865e00bc21280210176010465f8cbd080a1e8c222835506a632e465a83c90be603642a4814f0a2a1652020c021017601ac2128735058e00540318a488077005c010402f95ae01ac56a402b804227b42348adc804b008451e898b08d23272010c025000600ac619802f004230a40308019001200ec6158331157900ae01080410012009401580210082002401780610116015402b8a29008a2afc1638c3c80af010402c405580c2022c0c9872100820084013812f12ee1d742234041804200bc0128041188a018401d8c3d06622afa020c04105361c1c0454041805e0094039820304362b2c383808b00aa010451940558cb20bcc3768a38805f00c40108025000604bc6178c6f18820184053808b053605f40c98659145d) (ReplayFast.packedGroup 4 0xc40118009003200c4011810c800300c400040178062008c047897d0062008c089838b0165004e006801d0062008c00b807900ba001c4be800b0026006c5a7401f8466169200ec00d002e0c6403c40178062000c011801704ea0b1c4f5800b0d6618f444f81ab157d005e00180310046005c6208667053605f40e586730316084c0d58143000e002c4be8013022a2d3a00bc0310046005c0268ac50a9600665178031004609b40d28000802f000c01882330b4a0a4401180b5017225f404c817d0026062c5a782af02850036081803300060014006801717e21c1c5ff829b1a8e2fe200bc31900950036001837700ee016a001c025002e000c00f800d0032027c00a89a88033003400b8003004600640088c248033009400b8029004e0034001801916221a344e3400d803e0034015809f0062009400b8037133d003600b8029002e00ac017801f004a00d400b8003004a009c05d801d01261944478805d088a25240068052806b00dc116402f804a005c001802300a100ae00f80170006008c0158011013e1812015c0170006095401280150052006401385db1265007e012801f002e000c0118015005201c4013802b0032266a015c01f002e340c00140258e9a005a00fc0170e9a00c400e80170006009400f8093133e00ac4ce82c70069)) (q (ReplayFast.packedGroup 3 0x2b0407e800a802f000c14d800a802700c4011800f0012018462e84c70062000c628817d0e2e18342e0400f811e00c40118c5107ae0bcc2428c5b02e602045a5400b80c23172003c001001a001c03c802318aa000c011808714560664005804d001e30f40be8291053601b462e400f800608cc04a400b8062008c628811d1581001e00680010006008c62a8c5718a620740438a2a80030034009800f002e008c03c800100ba001c0058331159224ac4f583a30d4a2b1a00bc0310046021403c8001004600b2007c031001a008c009808500c2003400080170bf2008c007401780462b242128339010e00fa000c0170002) (ReplayFast.packedGroup 2 0x1000a001c001800911fa002c09887f90409002e0008007000a000c47e814f03fe05fa004c007000204f40014005800e00140014007804200060018007000200445e58077002a01d44b64007813600060068001000e004c018800300460a4400b8039003e0134007800918a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26925 : (runProg 6 (evenMask 217) (s26925,get4 s26925 0) p26925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h71 h74 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s26925 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z6062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6918,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2079,Z7539,Z2079,Z2079⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),(R (R Z6428 u83 83) u116 116),(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨(R u96 Z1446 96),(R Z7026 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),(R (R Z7622 u83 83) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3716⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z6700 u119 119),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1604 96),(R (R Z7253 u74 74) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),(R Z7723 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5284⟩,⟨⟨Z1070,(R Z6813 u83 83),Z1070,Z1070⟩,⟨Z1899,Z7352,Z1899,Z1899⟩,(R (R Z2993 u114 114) u121 121),Z5686⟩⟩,⟨⟨⟨Z158,(R Z6224 u74 74),Z158,Z158⟩,⟨Z1321,(R Z6955 u119 119),Z1321,Z1321⟩,⟨Z2143,(R Z7557 u119 119),Z2143,Z2143⟩,Z3394⟩,⟨⟨(R u65 Z447 65),(R Z6488 u123 123),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1491 u13 13),(R (R Z7186 u74 74) u123 123),(R Z1491 u13 13),(R Z1491 u13 13)⟩,⟨Z2332,Z7642,Z2332,Z2332⟩,Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6728,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7760,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5389⟩,⟨⟨Z1114,(R Z6833 u116 116),Z1114,Z1114⟩,⟨Z1942,Z7378,Z1942,Z1942⟩,Z3060,Z5787⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6284,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1358 u74 74),Z6975,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2185 u74 74),(R Z7581 u83 83),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3510⟩,⟨⟨Z531,(R Z6553 u119 119),Z531,Z531⟩,⟨Z1514,(R (R Z7217 u74 74) u83 83),Z1514,Z1514⟩,⟨(R u48 Z2363 48),(R Z7667 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4750⟩,⟨⟨(R Z930 u81 81),(R Z6763 u74 74),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1756,Z7317,Z1756,Z1756⟩,⟨(R Z2786 u114 114),(R (R Z7833 u116 116) u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z5526⟩,⟨⟨Z1140,Z6858,Z1140,Z1140⟩,⟨Z1973,(R Z7491 u83 83),Z1973,Z1973⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5868⟩⟩,⟨⟨⟨Z292,(R Z6386 u119 119),Z292,Z292⟩,⟨(R Z1407 u83 83),Z6996,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u48 Z2243 48),(R (R Z7606 u83 83) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3617⟩,⟨⟨Z599,(R Z6640 u119 119),Z599,Z599⟩,⟨(R u96 Z1558 96),(R Z7235 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2406 48),Z7696,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z5026⟩,⟨⟨Z1014,Z6795,Z1014,Z1014⟩,⟨Z1838,Z7335,Z1838,Z1838⟩,Z2882,Z5651⟩,⟨⟨(R u32 Z1216 32),(R Z6876 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),Z7512,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3184,(R Z5979 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1301 u81 81),Z6922,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7544 u123 123),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z377 u7 7),(R (R Z6436 u83 83) u119 119),(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1456 96),(R Z7033 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2301,(R Z7626 u83 83),Z2301,Z2301⟩,Z3741⟩,⟨⟨(R Z694 u13 13),(R Z6714 u74 74),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1608 96),(R (R Z7266 u74 74) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z7742 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5311⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R Z6817 u83 83),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7357,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R Z2998 u114 114),Z5699⟩⟩,⟨⟨⟨Z178,(R Z6242 u83 83),Z178,Z178⟩,⟨Z1333,(R Z6960 u83 83),Z1333,Z1333⟩,⟨Z2151,(R Z7567 u83 83),Z2151,Z2151⟩,Z3432⟩,⟨⟨Z471,Z6505,Z471,Z471⟩,⟨(R u77 Z1500 77),(R Z7204 u74 74),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u77 Z2336 77),Z7647,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6750 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R (R Z7290 u74 74) u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2749,(R (R Z7804 u116 116) u119 119),Z2749,Z2749⟩,Z5417⟩,⟨⟨Z1122,(R Z6837 u123 123),Z1122,Z1122⟩,⟨Z1951,(R (R Z7384 u116 116) u119 119),Z1951,Z1951⟩,Z3077,Z5813⟩⟩,⟨⟨⟨Z263,Z6292,Z263,Z263⟩,⟨Z1364,Z6981,Z1364,Z1364⟩,⟨Z2201,(R Z7585 u83 83),Z2201,Z2201⟩,Z3528⟩,⟨⟨Z545,(R Z6564 u123 123),Z545,Z545⟩,⟨(R u32 Z1523 32),(R (R Z7222 u74 74) u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R Z7671 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4812⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6768,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7321 u83 83),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5541⟩,⟨⟨Z1147,Z6862,Z1147,Z1147⟩,⟨Z1977,(R Z7496 u83 83),Z1977,Z1977⟩,(R (R Z3153 u117 117) u121 121),Z5934⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6404 u83 83),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1411 u83 83) u123 123),Z7009,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u48 Z2253 48),(R (R Z7610 u83 83) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3652⟩,⟨⟨Z616,(R Z6656 u116 116),Z616,Z616⟩,⟨Z1572,(R Z7240 u74 74),Z1572,Z1572⟩,⟨(R u112 Z2430 112),(R Z7708 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z5053⟩,⟨⟨(R Z1036 u83 83),(R Z6800 u116 116),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u99 Z1845 99),(R Z7339 u119 119),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2892 u116 116),Z5656⟩,⟨⟨(R u96 Z1229 96),(R Z6903 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),Z7517,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3206,(R Z6008 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z6177 u74 74),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6930 u123 123),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R Z2131 u97 97),(R Z7548 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3333⟩,⟨⟨(R u71 Z382 71),(R (R Z6444 u83 83) u123 123),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1466,(R Z7177 u74 74),Z1466,Z1466⟩,⟨(R Z2318 u13 13),(R (R Z7630 u83 83) u123 123),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3761⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z6719,(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,⟨(R u96 Z1643 96),(R (R Z7270 u74 74) u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R Z7748 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5340⟩,⟨⟨Z1100,Z6822,Z1100,Z1100⟩,⟨Z1929,Z7361,Z1929,Z1929⟩,Z3018,Z5707⟩⟩,⟨⟨⟨Z183,Z6249,Z183,Z183⟩,⟨Z1340,(R (R Z6965 u83 83) u116 116),Z1340,Z1340⟩,⟨Z2165,(R (R Z7572 u83 83) u116 116),Z2165,Z2165⟩,Z3439⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z6520 u119 119),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1505,(R (R Z7209 u74 74) u116 116),Z1505,Z1505⟩,⟨(R u77 Z2341 77),Z7651,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3875⟩,⟨⟨Z894,(R Z6754 u74 74),Z894,Z894⟩,⟨Z1723,Z7308,Z1723,Z1723⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7812 u119 119),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5480⟩,⟨⟨Z1128,(R Z6842 u116 116),Z1128,Z1128⟩,⟨Z1957,Z7391,Z1957,Z1957⟩,(R Z3101 u123 123),Z5842⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6352 u83 83),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1373,(R Z6986 u116 116),Z1373,Z1373⟩,⟨(R Z2214 u35 35),(R Z7590 u83 83),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3564⟩,⟨⟨(R Z562 u67 67),Z6612,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),(R (R Z7226 u74 74) u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),Z7686,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4893⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6773 u116 116),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R Z7326 u83 83) u116 116),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,Z2841,Z5583⟩,⟨⟨Z1163,Z6866,Z1163,Z1163⟩,⟨(R u99 Z2004 99),(R Z7500 u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3158,(R Z5961 u74 74)⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z6411 u83 83),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u32 Z1420 32),Z7015,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),(R (R Z7614 u83 83) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3660⟩,⟨⟨(R u77 Z650 77),(R Z6672 u116 116),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1577 32),(R (R Z7244 u74 74) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R Z7712 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z5126⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6804 u123 123),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u99 Z1853 99),Z7343,(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2962,Z5661⟩,⟨⟨(R u96 Z1238 96),(R Z6907 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z7523,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3211,(R Z6036 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u7 7) u35 35),(R Z6208 u74 74),(R (R (R u3 Z113 3) u7 7) u35 35),(R (R (R u3 Z113 3) u7 7) u35 35)⟩,⟨Z1313,Z6948,Z1313,Z1313⟩,⟨Z2136,(R Z7552 u116 116),Z2136,Z2136⟩,Z3341⟩,⟨⟨(R u71 Z389 71),(R Z6472 u116 116),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1481,(R (R Z7182 u74 74) u116 116),Z1481,Z1481⟩,⟨(R u77 Z2328 77),Z7635,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3827⟩,⟨⟨(R Z749 u7 7),Z6724,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1647 96),(R Z7275 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2647,(R Z7752 u123 123),Z2647,Z2647⟩,Z5360⟩,⟨⟨Z1105,Z6828,Z1105,Z1105⟩,⟨Z1934,(R Z7373 u119 119),Z1934,Z1934⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5752⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6264,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1354 u74 74),(R (R Z6969 u83 83) u123 123),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2176,(R (R Z7576 u83 83) u123 123),Z2176,Z2176⟩,Z3456⟩,⟨⟨Z512,Z6541,Z512,Z512⟩,⟨(R u77 Z1509 77),(R (R Z7213 u74 74) u123 123),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2351 48),(R Z7663 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3879⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6759 u74 74),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7313,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7821 u116 116) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z5507⟩,⟨⟨Z1134,(R Z6846 u123 123),Z1134,Z1134⟩,⟨Z1967,Z7396,Z1967,Z1967⟩,Z3115,Z5859⟩⟩,⟨⟨⟨Z286,Z6375,Z286,Z286⟩,⟨Z1378,(R Z6990 u123 123),Z1378,Z1378⟩,⟨Z2228,(R Z7594 u83 83),Z2228,Z2228⟩,Z3596⟩,⟨⟨Z569,Z6627,Z569,Z569⟩,⟨(R u96 Z1548 96),(R Z7231 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),Z7692,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4905⟩,⟨⟨Z999,(R Z6777 u123 123),Z999,Z999⟩,⟨Z1831,(R (R Z7330 u83 83) u123 123),Z1831,Z1831⟩,Z2853,Z5624⟩,⟨⟨(R u32 Z1206 32),(R (R Z6870 u116 116) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u71 Z2018 71),Z7505,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3177,Z5968⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),(R Z6423 u83 83),(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,⟨(R u32 Z1432 32),Z7019,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R (R Z7618 u83 83) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3684⟩,⟨⟨(R u77 Z660 77),(R Z6689 u119 119),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1600 96),(R Z7249 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),(R Z7716 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5182⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R Z6808 u83 83),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1873,Z7348,Z1873,Z1873⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5671⟩,⟨⟨(R u96 Z1245 96),(R Z6912 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R Z7527 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3235,Z6048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z6064,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6919 u83 83),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,(R Z7540 u116 116),Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z353,(R Z6429 u83 83),Z353,Z353⟩,⟨(R u96 Z1450 96),(R Z7027 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R (R Z7623 u83 83) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3719⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z6708,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1605 96),(R Z7254 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R Z7725 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5297⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6814 u83 83) u119 119),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7354,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R (R Z2994 u114 114) u121 121),Z5692⟩⟩,⟨⟨⟨Z159,(R (R Z6228 u74 74) u123 123),Z159,Z159⟩,⟨Z1326,Z6956,Z1326,Z1326⟩,⟨Z2144,(R Z7561 u119 119),Z2144,Z2144⟩,Z3395⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z6492,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1497,(R Z7187 u74 74),Z1497,Z1497⟩,⟨Z2333,Z7644,Z2333,Z2333⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6729 u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R (R Z7282 u74 74) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7797 u116 116),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5407⟩,⟨⟨Z1115,Z6834,Z1115,Z1115⟩,⟨Z1943,(R Z7379 u119 119),Z1943,Z1943⟩,Z3061,Z5788⟩⟩,⟨⟨⟨Z247,(R Z6285 u123 123),Z247,Z247⟩,⟨(R Z1359 u74 74),(R Z6976 u116 116),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R (R Z7582 u83 83) u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3512⟩,⟨⟨Z541,(R Z6555 u119 119),Z541,Z541⟩,⟨(R u32 Z1520 32),(R (R Z7219 u74 74) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),Z7668,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4767⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6765,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7318 u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2795,(R (R Z7837 u116 116) u119 119),Z2795,Z2795⟩,Z5528⟩,⟨⟨Z1142,(R Z6859 u119 119),Z1142,Z1142⟩,⟨Z1974,(R Z7493 u83 83),Z1974,Z1974⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5870⟩⟩,⟨⟨⟨Z293,(R Z6388 u119 119),Z293,Z293⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z6997 u119 119),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u48 Z2247 48),(R Z7607 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3618⟩,⟨⟨Z600,Z6644,Z600,Z600⟩,⟨(R u96 Z1559 96),(R (R Z7236 u74 74) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),Z7705,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z5028⟩,⟨⟨Z1015,Z6796,Z1015,Z1015⟩,⟨(R Z1840 u35 35),Z7336,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R (R Z2887 u116 116) u119 119),Z5652⟩,⟨⟨(R u32 Z1218 32),(R Z6878 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z7514,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3189,(R Z5980 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6088 u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6926 u116 116),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2110,Z7545,Z2110,Z2110⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z378 u7 7),(R Z6440 u83 83),(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u96 Z1457 96),(R Z7174 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2306,(R (R Z7627 u83 83) u119 119),Z2306,Z2306⟩,Z3758⟩,⟨⟨(R Z695 u13 13),Z6715,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1628 32),(R Z7267 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z7743,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5312⟩,⟨⟨Z1095,Z6818,Z1095,Z1095⟩,⟨Z1924,(R Z7358 u119 119),Z1924,Z1924⟩,Z3005,Z5702⟩⟩,⟨⟨⟨Z180,(R Z6243 u83 83),Z180,Z180⟩,⟨Z1335,(R Z6961 u83 83),Z1335,Z1335⟩,⟨Z2156,(R Z7568 u83 83),Z2156,Z2156⟩,Z3433⟩,⟨⟨Z472,Z6507,Z472,Z472⟩,⟨Z1501,(R Z7205 u74 74),Z1501,Z1501⟩,⟨Z2338,(R Z7648 u119 119),Z2338,Z2338⟩,Z3862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6751 u74 74) u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R Z7291 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2750,(R (R Z7806 u116 116) u123 123),Z2750,Z2750⟩,Z5430⟩,⟨⟨Z1125,Z6838,Z1125,Z1125⟩,⟨Z1953,(R (R Z7386 u116 116) u123 123),Z1953,Z1953⟩,Z3078,Z5815⟩⟩,⟨⟨⟨Z267,(R Z6349 u83 83),Z267,Z267⟩,⟨Z1369,Z6982,Z1369,Z1369⟩,⟨Z2205,(R (R Z7586 u83 83) u123 123),Z2205,Z2205⟩,Z3531⟩,⟨⟨Z548,(R Z6605 u116 116),Z548,Z548⟩,⟨(R u32 Z1531 32),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),Z7672,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4837⟩,⟨⟨(R u3 Z942 3),Z6769,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u99 Z1796 99),(R Z7322 u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5574⟩,⟨⟨Z1148,(R Z6863 u116 116),Z1148,Z1148⟩,⟨Z1980,(R (R Z7497 u83 83) u119 119),Z1980,Z1980⟩,(R Z3155 u117 117),Z5953⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6405 u83 83),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1412 u83 83) u123 123),(R Z7010 u116 116),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u48 Z2254 48),(R Z7611 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3654⟩,⟨⟨(R Z617 u74 74),(R (R Z6660 u116 116) u119 119),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1574 32),(R Z7241 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),Z7709,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z5055⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6801,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u99 Z1846 99),Z7340,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2946,Z5658⟩,⟨⟨(R u96 Z1232 96),(R (R Z6904 u74 74) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),(R Z7518 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3207,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R Z6184 u74 74) u83 83),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1307,Z6931,Z1307,Z1307⟩,⟨(R (R Z2133 u97 97) u121 121),Z7549,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3335⟩,⟨⟨(R u71 Z383 71),(R Z6448 u83 83),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1471,(R Z7178 u74 74),Z1471,Z1471⟩,⟨(R Z2319 u13 13),(R Z7631 u83 83),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3762⟩,⟨⟨(R (R Z746 u7 7) u13 13),Z6720,(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,⟨(R u96 Z1644 96),(R Z7271 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),Z7749,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5352⟩,⟨⟨Z1101,(R Z6823 u116 116),Z1101,Z1101⟩,⟨Z1930,Z7370,Z1930,Z1930⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5724⟩⟩,⟨⟨⟨Z185,Z6251,Z185,Z185⟩,⟨Z1342,(R Z6966 u83 83),Z1342,Z1342⟩,⟨Z2167,(R Z7573 u83 83),Z2167,Z2167⟩,Z3451⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z6524,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u77 Z1506 77),(R Z7210 u74 74),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2342,Z7660,Z2342,Z2342⟩,Z3876⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6756 u74 74),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7309,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7818 u116 116),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5493⟩,⟨⟨Z1130,Z6843,Z1130,Z1130⟩,⟨Z1960,(R Z7392 u119 119),Z1960,Z1960⟩,(R (R Z3103 u116 116) u123 123),Z5849⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z6361,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1374,Z6987,Z1374,Z1374⟩,⟨(R u99 Z2217 99),(R (R Z7591 u83 83) u116 116),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3566⟩,⟨⟨(R Z563 u67 67),(R Z6616 u119 119),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),(R Z7227 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),Z7689,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4900⟩,⟨⟨Z989,Z6774,Z989,Z989⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z7327 u83 83),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,Z2843,Z5585⟩,⟨⟨(R u71 Z1177 71),(R Z6867 u123 123),(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7501,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3163,(R Z5963 u74 74)⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z6420 u83 83),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u32 Z1424 32),(R Z7016 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),(R Z7615 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3672⟩,⟨⟨(R u77 Z651 77),(R Z6676 u119 119),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1578 32),(R Z7245 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),Z7713,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z5137⟩,⟨⟨(R Z1041 u116 116),Z6805,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1857,Z7345,Z1857,Z1857⟩,Z2965,Z5662⟩,⟨⟨(R u96 Z1241 96),(R Z6909 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z7524,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3222,Z6040⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6212 u74 74) u116 116),Z141,Z141⟩,⟨Z1315,Z6949,Z1315,Z1315⟩,⟨Z2138,(R (R Z7553 u116 116) u119 119),Z2138,Z2138⟩,Z3343⟩,⟨⟨Z405,Z6476,Z405,Z405⟩,⟨Z1484,(R Z7183 u74 74),Z1484,Z1484⟩,⟨Z2329,Z7636,Z2329,Z2329⟩,Z3828⟩,⟨⟨(R u77 (R u71 Z761 71) 77),(R Z6725 u116 116),(R u77 (R u71 Z761 71) 77),(R u77 (R u71 Z761 71) 77)⟩,⟨(R u96 Z1648 96),(R (R Z7276 u74 74) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,(R (R Z7755 u116 116) u119 119),Z2648,Z2648⟩,Z5362⟩,⟨⟨Z1107,Z6829,Z1107,Z1107⟩,⟨Z1937,Z7374,Z1937,Z1937⟩,Z3052,Z5760⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6272 u116 116),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1355,(R Z6970 u83 83),Z1355,Z1355⟩,⟨Z2179,(R Z7577 u83 83),Z2179,Z2179⟩,Z3458⟩,⟨⟨Z518,Z6543,Z518,Z518⟩,⟨Z1510,(R Z7214 u74 74),Z1510,Z1510⟩,⟨(R u48 Z2359 48),Z7664,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3880⟩,⟨⟨Z920,(R (R Z6760 u74 74) u119 119),Z920,Z920⟩,⟨Z1749,(R Z7314 u116 116),Z1749,Z1749⟩,⟨(R (R Z2782 u114 114) u117 117),Z7824,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z5508⟩,⟨⟨Z1137,Z6847,Z1137,Z1137⟩,⟨Z1968,(R Z7397 u123 123),Z1968,Z1968⟩,Z3121,Z5861⟩⟩,⟨⟨⟨Z287,(R Z6377 u116 116),Z287,Z287⟩,⟨Z1380,Z6991,Z1380,Z1380⟩,⟨(R u99 Z2230 99),(R (R Z7595 u83 83) u123 123),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3614⟩,⟨⟨Z588,Z6628,Z588,Z588⟩,⟨(R u96 Z1549 96),(R (R Z7232 u74 74) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2403 48),(R Z7693 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4920⟩,⟨⟨Z1002,Z6778,Z1002,Z1002⟩,⟨Z1832,(R Z7331 u83 83),Z1832,Z1832⟩,Z2864,Z5637⟩,⟨⟨(R u32 Z1210 32),(R Z6873 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7508 u119 119),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3180,Z5973⟩⟩,⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),(R Z6424 u83 83),(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,⟨(R u96 Z1440 96),Z7021,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3707⟩,⟨⟨(R u77 Z663 77),(R Z6691 u119 119),(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1601 96),(R Z7250 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),Z7717,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5189⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6810 u83 83),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7349 u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5679⟩,⟨⟨(R u96 Z1247 96),(R (R Z6913 u74 74) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z7528,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3262 u119 119) u123 123),(R Z6049 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z6076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6920,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7542 u119 119),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z366,(R Z6431 u83 83),Z366,Z366⟩,⟨(R u96 Z1451 96),(R Z7031 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z7624 u83 83),Z2295,Z2295⟩,Z3733⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R Z6709 u123 123),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1606 96),(R Z7256 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z7729 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5302⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R Z6815 u83 83),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7355,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R (R Z2996 u114 114) u121 121),Z5694⟩⟩,⟨⟨⟨Z160,Z6240,Z160,Z160⟩,⟨Z1327,Z6958,Z1327,Z1327⟩,⟨Z2145,(R (R Z7562 u119 119) u123 123),Z2145,Z2145⟩,Z3397⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z6501,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u77 Z1498 77),(R (R Z7202 u74 74) u83 83),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u77 Z2334 77),Z7645,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3859⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6730,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),(R Z7284 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2734,Z7798,Z2734,Z2734⟩,Z5414⟩,⟨⟨Z1119,(R Z6835 u119 119),Z1119,Z1119⟩,⟨Z1948,Z7380,Z1948,Z1948⟩,Z3073,Z5801⟩⟩,⟨⟨⟨Z261,(R Z6287 u123 123),Z261,Z261⟩,⟨Z1360,(R Z6978 u119 119),Z1360,Z1360⟩,⟨Z2189,(R Z7583 u83 83),Z2189,Z2189⟩,Z3515⟩,⟨⟨Z542,(R Z6556 u119 119),Z542,Z542⟩,⟨(R u32 Z1521 32),(R (R Z7220 u74 74) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R Z7669 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4783⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6766 u83 83),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1761 u97 97) u114 114),Z7319,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,Z2797,Z5529⟩,⟨⟨Z1143,Z6860,Z1143,Z1143⟩,⟨Z1975,(R Z7494 u83 83),Z1975,Z1975⟩,Z3141,Z5871⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6392,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1409 u123 123),Z6998,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u48 Z2248 48),(R (R Z7608 u83 83) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3619⟩,⟨⟨(R Z613 u74 74),(R Z6646 u123 123),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1560 96),(R Z7237 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z7706 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z5039⟩,⟨⟨Z1027,Z6798,Z1027,Z1027⟩,⟨(R Z1843 u35 35),(R Z7337 u116 116),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R (R Z2888 u116 116) u119 119),Z5653⟩,⟨⟨(R u32 Z1219 32),(R Z6880 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),Z7515,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3191,Z5999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6092,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6928 u119 119),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2113,(R Z7546 u116 116),Z2113,Z2113⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z379,(R (R Z6441 u83 83) u123 123),Z379,Z379⟩,⟨(R u96 Z1458 96),(R (R Z7175 u74 74) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2307,(R (R (R Z7628 u83 83) u119 119) u123 123),Z2307,Z2307⟩,Z3759⟩,⟨⟨Z697,Z6717,Z697,Z697⟩,⟨(R u32 Z1636 32),(R (R Z7268 u74 74) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),Z7745,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5328⟩,⟨⟨Z1096,Z6819,Z1096,Z1096⟩,⟨Z1925,Z7359,Z1925,Z1925⟩,Z3006,Z5704⟩⟩,⟨⟨⟨Z181,(R Z6244 u83 83),Z181,Z181⟩,⟨Z1337,(R Z6963 u83 83),Z1337,Z1337⟩,⟨Z2162,(R Z7570 u83 83),Z2162,Z2162⟩,Z3434⟩,⟨⟨Z475,(R Z6512 u116 116),Z475,Z475⟩,⟨(R u77 Z1502 77),(R Z7207 u74 74),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2339 77),Z7649,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3863⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6752 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z7292 u74 74) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2754,(R Z7807 u116 116),Z2754,Z2754⟩,Z5453⟩,⟨⟨Z1126,Z6840,Z1126,Z1126⟩,⟨Z1955,(R Z7388 u119 119),Z1955,Z1955⟩,Z3094,Z5816⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z6350 u83 83),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1370,Z6984,Z1370,Z1370⟩,⟨Z2208,(R Z7587 u83 83),Z2208,Z2208⟩,Z3533⟩,⟨⟨(R Z559 u67 67),(R Z6607 u116 116),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),(R (R Z7224 u74 74) u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),Z7679,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4848⟩,⟨⟨(R u3 Z944 3),Z6771,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u115 (R u99 Z1797 99) 115),(R Z7324 u83 83),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5576⟩,⟨⟨Z1152,Z6864,Z1152,Z1152⟩,⟨Z1991,(R Z7498 u83 83),Z1991,Z1991⟩,(R (R Z3156 u117 117) u121 121),Z5955⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6408 u83 83),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1414 32),(R Z7012 u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),(R (R Z7612 u83 83) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3656⟩,⟨⟨(R u77 Z645 77),(R Z6664 u116 116),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1575 32),(R (R Z7242 u74 74) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2435 112),(R Z7710 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5056⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6802 u119 119),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u99 Z1848 99),(R Z7341 u123 123),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2958,Z5659⟩,⟨⟨(R u96 Z1235 96),(R Z6905 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R Z7520 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3208,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6192 u74 74),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1309,(R Z6946 u83 83),Z1309,Z1309⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7550 u123 123),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3337⟩,⟨⟨(R u71 Z385 71),Z6450,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1475,(R Z7180 u74 74),Z1475,Z1475⟩,⟨Z2326,(R (R Z7632 u83 83) u123 123),Z2326,Z2326⟩,Z3763⟩,⟨⟨(R Z747 u13 13),Z6721,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1645 96),(R (R Z7272 u74 74) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2645,(R Z7750 u119 119),Z2645,Z2645⟩,Z5353⟩,⟨⟨Z1102,(R Z6825 u119 119),Z1102,Z1102⟩,⟨Z1931,(R Z7371 u116 116),Z1931,Z1931⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5748⟩⟩,⟨⟨⟨Z186,Z6252,Z186,Z186⟩,⟨Z1348,(R (R Z6967 u83 83) u119 119),Z1348,Z1348⟩,⟨Z2168,(R (R Z7574 u83 83) u119 119),Z2168,Z2168⟩,Z3452⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6528 u123 123),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1507,(R (R Z7211 u74 74) u119 119),Z1507,Z1507⟩,⟨(R u48 Z2349 48),(R Z7661 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3877⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6757 u74 74),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7310,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7819 u116 116) u119 119),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z5498⟩,⟨⟨Z1131,(R Z6844 u119 119),Z1131,Z1131⟩,⟨Z1962,(R (R Z7393 u119 119) u123 123),Z1962,Z1962⟩,Z3105,Z5851⟩⟩,⟨⟨⟨Z284,Z6363,Z284,Z284⟩,⟨Z1375,(R Z6988 u119 119),Z1375,Z1375⟩,⟨(R u99 Z2224 99),(R Z7592 u83 83),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3589⟩,⟨⟨(R Z564 u67 67),(R Z6624 u123 123),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7228 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),Z7690,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4902⟩,⟨⟨Z992,(R Z6775 u119 119),Z992,Z992⟩,⟨Z1818,(R (R Z7328 u83 83) u119 119),Z1818,Z1818⟩,Z2844,Z5586⟩,⟨⟨(R u71 Z1188 71),Z6868,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R u99 Z2014 99),Z7502,(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3165,(R Z5964 u74 74)⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z6421 u83 83),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u32 Z1426 32),Z7017,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R (R Z7616 u83 83) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3677⟩,⟨⟨(R u77 Z656 77),Z6680,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u32 Z1581 32),(R (R Z7246 u74 74) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2460 48),(R Z7714 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z5164⟩,⟨⟨Z1042,(R Z6806 u83 83),Z1042,Z1042⟩,⟨(R Z1870 u116 116),Z7346,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5668⟩,⟨⟨(R u96 Z1242 96),(R Z6910 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),(R Z7525 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3229,Z6045⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),(R Z6216 u74 74),(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1316,Z6952,Z1316,Z1316⟩,⟨Z2140,(R (R Z7555 u116 116) u123 123),Z2140,Z2140⟩,Z3392⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z6480 u119 119),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1489 u13 13),(R (R Z7184 u74 74) u119 119),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u77 Z2330 77),Z7638,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3829⟩,⟨⟨(R u77 (R u71 Z764 71) 77),Z6726,(R u77 (R u71 Z764 71) 77),(R u77 (R u71 Z764 71) 77)⟩,⟨(R u96 Z1649 96),(R (R (R Z7279 u74 74) u116 116) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7757 u116 116) u123 123),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5372⟩,⟨⟨Z1111,Z6831,Z1111,Z1111⟩,⟨Z1940,(R Z7375 u123 123),Z1940,Z1940⟩,Z3054,Z5778⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6276,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1356 u74 74),Z6971,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2183,(R Z7578 u83 83),Z2183,Z2183⟩,Z3460⟩,⟨⟨(R u3 Z521 3),(R Z6548 u116 116),(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u77 Z1511 77),(R (R Z7215 u74 74) u83 83),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2360 48),(R Z7665 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3881⟩,⟨⟨Z923,(R Z6761 u74 74),Z923,Z923⟩,⟨Z1751,Z7315,Z1751,Z1751⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7825 u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z5520⟩,⟨⟨Z1138,Z6856,Z1138,Z1138⟩,⟨Z1969,(R Z7489 u83 83),Z1969,Z1969⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5862⟩⟩,⟨⟨⟨Z289,(R Z6380 u116 116),Z289,Z289⟩,⟨Z1389,Z6994,Z1389,Z1389⟩,⟨(R Z2238 u123 123),(R Z7596 u83 83),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3615⟩,⟨⟨Z590,(R Z6632 u116 116),Z590,Z590⟩,⟨(R u96 Z1556 96),(R Z7233 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),Z7694,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4965⟩,⟨⟨Z1005,(R Z6793 u83 83),Z1005,Z1005⟩,⟨Z1833,Z7332,Z1833,Z1833⟩,Z2865,Z5642⟩,⟨⟨(R u32 Z1212 32),(R Z6874 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z7510 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3181,(R Z5977 u83 83)⟩⟩,⟨⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),(R (R Z6425 u83 83) u116 116),(R u71 (R (R Z349 u67 67) u69 69) 71),(R u71 (R (R Z349 u67 67) u69 69) 71)⟩,⟨(R u96 Z1444 96),(R (R Z7023 u116 116) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R (R Z7620 u83 83) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3708⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z6692 u119 119),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1602 96),(R (R Z7251 u74 74) u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R (R Z7719 u116 116) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5191⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6811 u83 83),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7350,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2988,Z5681⟩,⟨⟨Z1254,(R Z6914 u74 74),Z1254,Z1254⟩,⟨(R u112 Z2074 112),(R Z7529 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3264,(R Z6051 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),(R Z6080 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1281,Z6921,Z1281,Z1281⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7543,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z374 u7 7),(R Z6432 u83 83),(R Z374 u7 7),(R Z374 u7 7)⟩,⟨(R u96 Z1452 96),(R (R Z7032 u119 119) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2300,(R (R Z7625 u83 83) u123 123),Z2300,Z2300⟩,Z3735⟩,⟨⟨Z671,(R Z6712 u123 123),Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z7265 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z7741,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5309⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R Z6816 u83 83) u123 123),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7356 u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R Z2997 u114 114) u121 121),Z5697⟩⟩,⟨⟨⟨Z161,(R Z6241 u83 83),Z161,Z161⟩,⟨Z1329,(R Z6959 u83 83),Z1329,Z1329⟩,⟨Z2146,(R Z7563 u119 119),Z2146,Z2146⟩,Z3399⟩,⟨⟨(R u65 Z452 65),Z6503,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R Z7203 u74 74),Z1499,Z1499⟩,⟨Z2335,(R Z7646 u116 116),Z2335,Z2335⟩,Z3860⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6748 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R Z7286 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2748,(R Z7803 u116 116),Z2748,Z2748⟩,Z5416⟩,⟨⟨Z1121,Z6836,Z1121,Z1121⟩,⟨Z1950,(R Z7381 u123 123),Z1950,Z1950⟩,Z3075,Z5810⟩⟩,⟨⟨⟨Z262,(R Z6288 u123 123),Z262,Z262⟩,⟨Z1362,Z6979,Z1362,Z1362⟩,⟨Z2192,(R (R Z7584 u83 83) u119 119),Z2192,Z2192⟩,Z3527⟩,⟨⟨Z544,Z6560,Z544,Z544⟩,⟨(R u32 Z1522 32),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),Z7670,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4798⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6767,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7320 u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,Z2807,Z5538⟩,⟨⟨Z1145,(R Z6861 u123 123),Z1145,Z1145⟩,⟨Z1976,(R (R Z7495 u83 83) u116 116),Z1976,Z1976⟩,(R (R Z3152 u117 117) u121 121),Z5872⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6402 u83 83),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z6999 u123 123),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u48 Z2249 48),(R Z7609 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3620⟩,⟨⟨(R Z614 u74 74),(R Z6648 u123 123),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1561 96),(R Z7238 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),Z7707,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z5046⟩,⟨⟨Z1029,Z6799,Z1029,Z1029⟩,⟨Z1844,Z7338,Z1844,Z1844⟩,(R (R Z2891 u116 116) u119 119),Z5654⟩,⟨⟨(R u32 Z1221 32),(R Z6901 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R Z7516 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3193,Z6004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6172 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1305 u81 81) u121 121),Z6929,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2116,Z7547,Z2116,Z2116⟩,Z3331⟩,⟨⟨(R u71 Z380 71),(R (R Z6443 u83 83) u123 123),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1463,(R Z7176 u74 74),Z1463,Z1463⟩,⟨Z2312,(R (R Z7629 u83 83) u119 119),Z2312,Z2312⟩,Z3760⟩,⟨⟨(R Z723 u74 74),(R Z6718 u83 83),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),(R Z7269 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),(R Z7746 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5339⟩,⟨⟨Z1099,Z6821,Z1099,Z1099⟩,⟨Z1927,(R Z7360 u123 123),Z1927,Z1927⟩,Z3009,Z5706⟩⟩,⟨⟨⟨Z182,Z6248,Z182,Z182⟩,⟨Z1338,(R Z6964 u83 83),Z1338,Z1338⟩,⟨Z2164,(R Z7571 u83 83),Z2164,Z2164⟩,Z3437⟩,⟨⟨Z478,Z6516,Z478,Z478⟩,⟨(R u77 Z1504 77),(R Z7208 u74 74),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u77 Z2340 77),(R Z7650 u123 123),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3874⟩,⟨⟨Z883,(R Z6753 u74 74),Z883,Z883⟩,⟨Z1712,(R Z7307 u83 83),Z1712,Z1712⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7810 u123 123),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5472⟩,⟨⟨Z1127,Z6841,Z1127,Z1127⟩,⟨Z1956,(R Z7390 u123 123),Z1956,Z1956⟩,(R (R Z3099 u116 116) u123 123),Z5834⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z6351 u83 83),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1371,Z6985,Z1371,Z1371⟩,⟨(R Z2211 u35 35),(R Z7589 u83 83),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3563⟩,⟨⟨(R Z560 u67 67),(R Z6608 u116 116),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z7682 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4875⟩,⟨⟨(R u3 Z953 3),Z6772,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z7325 u83 83),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5580⟩,⟨⟨Z1161,(R Z6865 u119 119),Z1161,Z1161⟩,⟨(R (R Z2002 u7 7) u35 35),(R (R Z7499 u83 83) u123 123),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,(R (R Z3157 u117 117) u121 121),Z5956⟩⟩,⟨⟨⟨Z299,(R Z6409 u83 83),Z299,Z299⟩,⟨(R u32 Z1419 32),(R Z7014 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),(R Z7613 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3658⟩,⟨⟨(R u77 Z647 77),(R (R Z6668 u116 116) u123 123),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1576 32),(R Z7243 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),Z7711,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5101⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z6803,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u99 Z1851 99),Z7342,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2959,Z5660⟩,⟨⟨(R u96 Z1236 96),(R Z6906 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z7521,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3210,(R Z6024 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z6196 u74 74),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1310,Z6947,Z1310,Z1310⟩,⟨(R (R Z2135 u97 97) u121 121),Z7551,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3339⟩,⟨⟨(R u71 Z386 71),Z6452,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1477,(R Z7181 u74 74),Z1477,Z1477⟩,⟨Z2327,Z7633,Z2327,Z2327⟩,Z3764⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z6723,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1646 96),(R Z7273 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,Z7751,Z2646,Z2646⟩,Z5359⟩,⟨⟨Z1104,(R Z6827 u123 123),Z1104,Z1104⟩,⟨Z1932,Z7372,Z1932,Z1932⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5751⟩⟩,⟨⟨⟨Z187,Z6261,Z187,Z187⟩,⟨Z1351,(R Z6968 u83 83),Z1351,Z1351⟩,⟨Z2170,(R Z7575 u83 83),Z2170,Z2170⟩,Z3454⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z6532,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u77 Z1508 77),(R Z7212 u74 74),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2350 48),Z7662,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3878⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z6758 u74 74) u116 116),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7312,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2780,(R Z7820 u116 116),Z2780,Z2780⟩,Z5505⟩,⟨⟨Z1133,Z6845,Z1133,Z1133⟩,⟨Z1963,(R Z7395 u123 123),Z1963,Z1963⟩,Z3108,Z5852⟩⟩,⟨⟨⟨Z285,Z6373,Z285,Z285⟩,⟨Z1376,Z6989,Z1376,Z1376⟩,⟨(R u99 Z2226 99),(R (R Z7593 u83 83) u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3591⟩,⟨⟨Z567,Z6625,Z567,Z567⟩,⟨(R u96 Z1547 96),(R Z7230 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),(R Z7691 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4903⟩,⟨⟨Z993,Z6776,Z993,Z993⟩,⟨Z1830,(R Z7329 u83 83),Z1830,Z1830⟩,Z2852,Z5597⟩,⟨⟨(R (R Z1196 u83 83) u119 119),(R Z6869 u116 116),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7504,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3176,Z5966⟩⟩,⟨⟨⟨(R u71 Z346 71),(R Z6422 u83 83),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u32 Z1431 32),(R Z7018 u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R Z7617 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3680⟩,⟨⟨(R u77 Z657 77),(R Z6684 u123 123),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1599 96),(R Z7247 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),Z7715,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z5177⟩,⟨⟨Z1044,(R Z6807 u83 83),Z1044,Z1044⟩,⟨Z1871,(R Z7347 u116 116),Z1871,Z1871⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5669⟩,⟨⟨(R u96 Z1244 96),(R (R Z6911 u74 74) u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z7526,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3234,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),(R (R Z6220 u74 74) u119 119),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1317,(R Z6953 u116 116),Z1317,Z1317⟩,⟨Z2141,(R Z7556 u116 116),Z2141,Z2141⟩,Z3393⟩,⟨⟨(R u65 Z446 65),Z6484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1490 u13 13),(R Z7185 u74 74),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u77 Z2331 77),Z7640,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3830⟩,⟨⟨(R u77 (R u71 Z765 71) 77),(R Z6727 u119 119),(R u77 (R u71 Z765 71) 77),(R u77 (R u71 Z765 71) 77)⟩,⟨(R u96 Z1651 96),(R (R Z7280 u74 74) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7758 u116 116),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5381⟩,⟨⟨Z1112,Z6832,Z1112,Z1112⟩,⟨Z1941,(R Z7377 u116 116),Z1941,Z1941⟩,Z3056,Z5785⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6280 u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1357 u74 74),Z6972,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2184 u74 74),(R Z7580 u83 83),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3462⟩,⟨⟨Z522,Z6552,Z522,Z522⟩,⟨(R u77 Z1512 77),(R (R Z7216 u74 74) u83 83),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2362 48),Z7666,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3882⟩,⟨⟨Z926,(R (R Z6762 u74 74) u123 123),Z926,Z926⟩,⟨Z1753,(R Z7316 u119 119),Z1753,Z1753⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7829 u119 119),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z5521⟩,⟨⟨Z1139,(R Z6857 u116 116),Z1139,Z1139⟩,⟨Z1972,(R Z7490 u83 83),Z1972,Z1972⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5865⟩⟩,⟨⟨⟨Z290,Z6384,Z290,Z290⟩,⟨Z1398,(R Z6995 u116 116),Z1398,Z1398⟩,⟨Z2242,(R Z7605 u83 83),Z2242,Z2242⟩,Z3616⟩,⟨⟨Z591,Z6636,Z591,Z591⟩,⟨(R u96 Z1557 96),(R (R Z7234 u74 74) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),(R Z7695 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z5001⟩,⟨⟨Z1009,Z6794,Z1009,Z1009⟩,⟨Z1834,Z7333,Z1834,Z1834⟩,Z2866,Z5649⟩,⟨⟨(R u32 Z1215 32),Z6875,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z7511,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3182,(R Z5978 u83 83)⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),(R (R Z6427 u83 83) u116 116),(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u96 Z1445 96),(R Z7024 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7621 u83 83) u116 116) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3710⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z6696 u119 119) u123 123),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1603 96),(R Z7252 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),(R Z7720 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5192⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6812 u83 83) u116 116),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7351 u123 123),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2991,Z5684⟩,⟨⟨Z1255,(R Z6916 u74 74),Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z7530,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3274 32) 48),Z6060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26925 ok26925)
