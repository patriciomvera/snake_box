import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s26151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043483056850111528976) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 7896134291938117009438) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 111061479538710) (lf 61028197556295) (lf 61028197556295)) (lf 140204444672243)) (node (node (lf 2885902347) (lf 7822131139562495524888) (lf 2885902347) (lf 2885902347)) (node (lf 16174686377) (lf 9371783754641110941742) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 141300532297770) (lf 65426781003799) (lf 65426781003799)) (lf 2105585)) (node (node (lf 82209907429036952849055752) (lf 9150485864056349065240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924883483) (lf 9372026963314640552008) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832738461) (lf 693631311784656908) (lf 14832738461) (lf 14832738461)) (lf 3260715)) (node (node (lf 102814874558611) (lf 9371864809538799108124) (lf 102814874558611) (lf 102814874558611)) (node (lf 1450145) (lf 1157503178955145228) (lf 1450145) (lf 1450145)) (lf 16980517069) (lf 3408241))) (node (node (node (lf 1105927) (lf 7600842263873569800208) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 7600842277067709333544) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 88521021210650) (lf 5436465169) (lf 5436465169)) (lf 13872528070710259286072)) (node (node (lf 42334217707533) (lf 7895963151853741735960) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154597) (lf 8043618184630142189620) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 130852689133618) (lf 8120901657) (lf 8120901657)) (lf 3383707)) (node (node (lf 12147957907) (lf 9371909843336049639448) (lf 12147957907) (lf 12147957907)) (node (lf 8389107757) (lf 9372062995410194464846) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 1107962482066276364) (lf 2105565) (lf 2105565)) (lf 3424567)) (node (node (lf 51129237069837) (lf 6420223629252828135454) (lf 51129237069837) (lf 51129237069837)) (node (lf 113812943986823) (lf 909815644810723340) (lf 113812943986823) (lf 113812943986823)) (lf 140203907735759) (lf 3309947))) (node (node (node (lf 13356032135) (lf 9371783738148436525072) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 9150485872852442087464) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1522266157846528083) (lf 141298250367012) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 9372081034555501134042)) (node (node (lf 1171471) (lf 7600842268271616311320) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 9371864823832450269238) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626341195803) (lf 1157560357452955718) (lf 67626341195803) (lf 67626341195803)) (lf 3457297)) (node (node (lf 47830433718291) (lf 9297870667660967264284) (lf 47830433718291) (lf 47830433718291)) (node (lf 8523341879) (lf 88520216551438) (lf 8523341879) (lf 8523341879)) (lf 1958119) (lf 3408201)) (node (node (lf 34636696838159) (lf 6715398556030482104350) (lf 34636696838159) (lf 34636696838159)) (node (lf 1712329) (lf 738678859104550926) (lf 1712329) (lf 1712329)) (lf 1974511) (lf 900809545872900120))) (node (node (node (lf 92919001391241) (lf 6715317487938654404632) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731410598) (lf 9371873825534146887724) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262711230546) (lf 141298384650278) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827243663423)) (node (node (lf 113811198697611) (lf 7896026202248525037592) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639129) (lf 9371864826031473524794) (lf 12416639129) (lf 12416639129)) (node (lf 6241869909) (lf 1108000967859552338) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 1269787) (lf 8855220867485170778140) (lf 1269787) (lf 1269787)) (node (lf 499769) (lf 88519813185544) (lf 499769) (lf 499769)) (lf 16711753897) (lf 3342675)) (node (node (lf 1319065) (lf 7822257243650597011486) (lf 1319065) (lf 1319065)) (node (lf 1053955576194228362) (lf 1157559254183215118) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68727329169461) (lf 981897979403911246)))) (node (node (node (node (lf 155659) (lf 7600770206279531741200) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 8855419026968287068190) (lf 100617059360903) (lf 100617059360903)) (node (lf 100948774286038799349235726) (lf 130852689133590) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204310421687)) (node (node (lf 10403029131) (lf 9150296712871999160344) (lf 10403029131) (lf 10403029131)) (node (lf 1378131176279400466) (lf 8043708253324154880046) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1108004270019068102) (lf 130852689133610) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 7896125281440327368728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004373065261210) (lf 9371900864724097204300) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604059) (lf 9076491715581447454732) (lf 8523604059) (lf 8523604059)) (lf 3391789)) (node (node (lf 120407194820755) (lf 8043735265026314502172) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295867593) (lf 1157509776025010188) (lf 14295867593) (lf 14295867593)) (lf 138554573144268) (lf 3506545))) (node (node (node (lf 4764803079) (lf 9371756716550672252944) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 7379517376979811090472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416017) (lf 909815645750247450) (lf 5436416017) (lf 5436416017)) (lf 2056315)) (node (node (lf 95117487743115) (lf 9297915701458217795608) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796951) (lf 9371900851529957670964) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384921) (lf 135250735710258) (lf 14564384921) (lf 14564384921)) (lf 3260681)) (node (node (lf 14295670931) (lf 6198817663272125448220) (lf 14295670931) (lf 14295670931)) (node (lf 12685107357) (lf 9372026969911710318676) (lf 12685107357) (lf 12685107357)) (node (lf 1777825) (lf 90163309264932) (lf 1777825) (lf 1777825)) (lf 3408193)) (node (node (lf 10478164998020239958042) (lf 7379454321087469649950) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1035945575865450695) (lf 1071945231396356108) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 140203773452463) (lf 3441021))) (node (node (node (lf 22541129293829) (lf 9371864802941729341456) (lf 22541129293829) (lf 22541129293829)) (node (lf 26941189349415) (lf 9150512894450206359592) (lf 26941189349415) (lf 26941189349415)) (node (lf 1522266157846519826) (lf 909817295487451172) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9372076526007534436538)) (node (node (lf 43432789794827) (lf 9150368770466037219352) (lf 43432789794827) (lf 43432789794827)) (node (lf 1107989974287311014) (lf 9371873831031705026614) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072629275) (lf 1071967772794011722) (lf 67626072629275) (lf 67626072629275)) (lf 3277079)) (node (node (lf 47832447000599) (lf 6862945485923151052828) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 141300800765985) (lf 12819325111) (lf 12819325111)) (lf 16577847527) (lf 3244363)) (node (node (lf 855771900802187406) (lf 8855220868584682405918) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 50033081294923) (lf 88520215838734) (lf 50033081294923) (lf 50033081294923)) (lf 16443662547) (lf 981874339434151964))) (node (node (node (lf 756688309946753158) (lf 7600761203478323494936) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288719405) (lf 9372080991117006307372) (lf 3288719405) (lf 3288719405)) (node (lf 1745107) (lf 1157536166049300518) (lf 1745107) (lf 1745107)) (lf 140204578889967)) (node (node (lf 7600770206283894702214) (lf 9371765728147973521432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622837) (lf 9371873833230728282170) (lf 16711622837) (lf 16711622837)) (node (lf 6241820749) (lf 1157559260625666158) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 1157533965012746248) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136355549610152) (lf 3318163)) (node (node (lf 1351717) (lf 9150422816960100646942) (lf 1351717) (lf 1351717)) (node (lf 1495245659191222346) (lf 1157562552718147598) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 139104933028053) (lf 5756068777307456864272)))) (node (node (node (node (lf 1335431) (lf 6715371526736136437776) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9372026940224896368670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 135250735710230) (lf 131405532717199) (lf 131405532717199)) (lf 9372063017957968232630)) (node (node (lf 13624369291) (lf 6420223625954293252120) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 9150548926545760272430) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 135250735710250) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 5570224147) (lf 8043708241229526974488) (lf 5570224147) (lf 5570224147)) (node (lf 4094124085) (lf 9372081008709192351820) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 7748371178268217606156) (lf 8523604047) (lf 8523604047)) (lf 3359023)) (node (node (lf 120409073868939) (lf 8855419025868775440412) (lf 120409073868939) (lf 120409073868939)) (node (lf 1630279) (lf 747686058225090572) (lf 1630279) (lf 1630279)) (lf 138554572898476) (lf 3375481))) (node (node (node (lf 2617434119) (lf 9371765723749927010320) (lf 2617434119) (lf 2617434119)) (node (lf 1342097980676988938) (lf 7600896320263237877800) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16174948559) (lf 1071945232335880218) (lf 16174948559) (lf 16174948559)) (lf 69827243499579)) (node (node (lf 95118293082253) (lf 7527046284777389129752) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307680279) (lf 7600896327959819272246) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885001) (lf 909835987185123398) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 14295670941) (lf 6862900449926877265948) (lf 14295670941) (lf 14295670941)) (node (lf 16980091053) (lf 9372062999808240975958) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3522881)) (node (node (lf 14832345243) (lf 8043537107742221467678) (lf 14832345243) (lf 14832345243)) (node (lf 1035945575865442438) (lf 1107974028415385612) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9372026984762366017710) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 8043744265628499492880) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 7600842279266732589100) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361344659) (lf 1098968479837356068) (lf 133605361344659) (lf 133605361344659)) (lf 114852675792889672658288700)) (node (node (lf 81605370723245044522893318) (lf 7379508360984463310872) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639543) (lf 9371909859828724056118) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855771) (lf 1107996569813041226) (lf 138003407855771) (lf 138003407855771)) (lf 3473689)) (node (node (lf 84023517438318590189256710) (lf 6862963500321660567580) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292335) (lf 1157502079175065608) (lf 12819292335) (lf 12819292335)) (lf 16577781927) (lf 3391821)) (node (node (lf 104464343359630) (lf 8043591150937750011934) (lf 104464343359630) (lf 104464343359630)) (node (lf 120410416455883) (lf 891801246435426318) (lf 120410416455883) (lf 120410416455883)) (lf 1126035163149394130) (lf 981874339568369694))) (node (node (node (lf 1138699) (lf 6346391613663047041048) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 7896026214343152943150) (lf 7583703085) (lf 7583703085)) (node (lf 2007253) (lf 1098969579348983846) (lf 2007253) (lf 2007253)) (lf 2105473)) (node (node (lf 7600842271574514024582) (lf 8043618169236979400728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1108019659557224564) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 50031738707979) (lf 7600896313666168111132) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 1157540562082611208) (lf 1564833) (lf 1564833)) (lf 16846282987) (lf 3473761)) (node (node (lf 98967322140834) (lf 7822320294045380313118) (lf 98967322140834) (lf 98967322140834)) (node (lf 1679563) (lf 91270269943830) (lf 1679563) (lf 1679563)) (lf 1135043461982863540) (lf 6862873421732043227152)))) (node (node (node (node (lf 89070240874630) (lf 7895981161854204739600) (lf 89070240874630) (lf 89070240874630)) (node (lf 10920724719606218129416) (lf 7379472340983537303592) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1071971074416656526) (lf 1157515274522755098) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 66528440393817)) (node (node (lf 42333143932939) (lf 7379454317788934766616) (lf 42333143932939) (lf 42333143932939)) (node (lf 11363716799950966136882) (lf 9372026949020989390894) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120901717) (lf 108862456250418) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 1269907) (lf 7896161310237346398232) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 9298140911126400680014) (lf 4094074925) (lf 4094074925)) (node (lf 761937) (lf 747674506776330252) (lf 761937) (lf 761937)) (lf 3309875)) (node (node (lf 8043618172539944263818) (lf 9372026939125384740892) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1468216364308684806) (lf 88520081686540) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 62129856700463) (lf 3473785))) (node (node (node (lf 11208302727) (lf 7896044212248988041232) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 7600959370658021179432) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399313) (lf 1107974029354909722) (lf 14027399313) (lf 14027399313)) (lf 139105067032763)) (node (node (lf 774704907479523466) (lf 6715398552731947221016) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307581975) (lf 9297996782744185028662) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278219) (lf 1157555959406379078) (lf 51133398278219) (lf 51133398278219)) (lf 3293455)) (node (node (lf 116560313417874) (lf 7895918118056491204636) (lf 116560313417874) (lf 116560313417874)) (node (lf 4228341791) (lf 9372081016405773746266) (lf 4228341791) (lf 4228341791)) (lf 1925283) (lf 3227975)) (node (node (lf 8117414157133615939724) (lf 7379472335485979164702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564270279) (lf 88520215674894) (lf 14564270279) (lf 14564270279)) (lf 9372022478413690945710) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 5829873772398985314328) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943850287122169894) (lf 7527109346167288709164) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089990970819895442) (lf 1157562554194542628) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9445872513900345000124)) (node (node (lf 113810124972175) (lf 7379517368183718068248) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639529) (lf 9372080996614564446262) (lf 8120639529) (lf 8120639529)) (node (lf 1126020867820241050) (lf 1071972170840522834) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3277083)) (node (node (lf 10330573028833030774806) (lf 9297933718055750565916) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325167) (lf 725164211529007112) (lf 17114325167) (lf 17114325167)) (lf 15503794345) (lf 3195219)) (node (node (lf 270361) (lf 7896026205547059920926) (lf 270361) (lf 270361)) (node (lf 129207314800843) (lf 945844441963970574) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867061) (lf 981886984287633466))) (node (node (node (lf 5033271307) (lf 6862900447727854010392) (lf 5033271307) (lf 5033271307)) (node (lf 11879702701) (lf 8043618181331607306286) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 1157562554328760358) (lf 52232641470535) (lf 52232641470535)) (lf 1056881)) (node (node (lf 26939175854089) (lf 7822320290746845429784) (lf 26939175854089) (lf 26939175854089)) (node (lf 67624193450027) (lf 9372026955618059157562) (lf 67624193450027) (lf 67624193450027)) (node (lf 16980353243) (lf 1157562559697469558) (lf 16980353243) (lf 16980353243)) (lf 3424553)) (node (node (lf 87421711769747) (lf 9297996768450533867548) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105533) (lf 1157559253780561928) (lf 2105533) (lf 2105533)) (lf 16175161517) (lf 3211631)) (node (node (lf 1324083581899038726) (lf 9298059819944828796958) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1810637) (lf 10804936726) (lf 1810637) (lf 1810637)) (lf 69827109511223) (lf 6420169578360718196752))))) (node (node (node (node (node (lf 90117) (lf 6346391609265000529936) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 8855364983772758523934) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 141300800765974) (lf 43435743043599) (lf 43435743043599)) (lf 140204444672231)) (node (node (lf 5033385995) (lf 7895918115857467949080) (lf 5033385995) (lf 5033385995)) (node (lf 32439284441139) (lf 9371846805035894243374) (lf 32439284441139) (lf 32439284441139)) (node (lf 65427317907479) (lf 111061479538730) (lf 65427317907479) (lf 65427317907479)) (lf 3195139)) (node (node (lf 79724190736521) (lf 9298059816646293913624) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 9372062992111659581512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 7305604284502109274124) (lf 16980353181) (lf 16980353181)) (lf 3309867)) (node (node (lf 102814874558603) (lf 7896134290838605381660) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105521) (lf 88520081457164) (lf 2105521) (lf 2105521)) (lf 16980517037) (lf 3441009))) (node (node (node (lf 1006706695) (lf 8855220860888101011472) (lf 1006706695) (lf 1006706695)) (node (lf 11879653543) (lf 9150368779262130241576) (lf 11879653543) (lf 11879653543)) (node (lf 7583965261) (lf 141297579343898) (lf 7583965261) (lf 7583965261)) (lf 13872528070710125068344)) (node (node (lf 24740957888517) (lf 8043537104443686584344) (lf 24740957888517) (lf 24740957888517)) (node (lf 1098981675520925860) (lf 9371783757939645825076) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384981) (lf 141303216980018) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 14295441555) (lf 9372026936926361485336) (lf 14295441555) (lf 14295441555)) (node (lf 8389107741) (lf 9372081009808703979598) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 9076689873965052117004) (lf 1810593) (lf 1810593)) (lf 3359035)) (node (node (lf 51131384569883) (lf 6641584558137745408030) (lf 51131384569883) (lf 51131384569883)) (node (lf 127008023060679) (lf 1157536164304470028) (lf 127008023060679) (lf 127008023060679)) (lf 132507191861423) (lf 3375485))) (node (node (node (lf 891803995215036551) (lf 8043681215233716191248) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11611185293) (lf 9298059825442386935848) (lf 11611185293) (lf 11611185293)) (node (lf 12470404365078758055954) (lf 90170758414372) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 9372081034555501134010)) (node (node (lf 25840603766799) (lf 7822203197156533583896) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168998) (lf 7896134305132256542774) (lf 104465954168998) (lf 104465954168998)) (node (lf 67626072694859) (lf 1157562556476244038) (lf 67626072694859) (lf 67626072694859)) (lf 3490065)) (node (node (lf 17044108140551) (lf 9371657643955939688476) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228243487) (lf 10805583894) (lf 4228243487) (lf 4228243487)) (lf 2023655) (lf 3490121)) (node (node (lf 52228882882575) (lf 6862972508620426952734) (lf 52228882882575) (lf 52228882882575)) (node (lf 1777865) (lf 1157515273717448718) (lf 1777865) (lf 1777865)) (lf 1974481) (lf 734173611149213724))) (node (node (node (lf 110511187435657) (lf 6862891440528599253016) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071953480082833550) (lf 9298140892434703007788) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1531287651155091538) (lf 891803996489564198) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 115457138711704186634616894)) (node (node (lf 113810124955783) (lf 8043600154838469885976) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622839) (lf 7896134307331279798330) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1157560358258262098) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 17044376608779) (lf 9371729701549977747484) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056829) (lf 141296371318792) (lf 1056829) (lf 1056829)) (lf 136355549855944) (lf 3391829)) (node (node (lf 1319057) (lf 7896044219945569435678) (lf 1319057) (lf 1319057)) (node (lf 1053962173263995018) (lf 1107974028549603342) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 7852433461) (lf 1144046257687216240)))) (node (node (node (node (lf 1161938600137375748) (lf 7895918111459421437968) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8486322024707362447522) (lf 9150566932148176764958) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 141303216979990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 135805995245751)) (node (node (lf 13624254603) (lf 9297870665461944008728) (lf 13624254603) (lf 13624254603)) (node (lf 1378133375302656018) (lf 9150512897748741242926) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 118761685926086) (lf 141303216980010) (lf 118761685926086) (lf 118761685926086)) (lf 3260675)) (node (node (lf 1204243) (lf 9371864807339775852568) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261210) (lf 9371927886321861476428) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087583) (lf 6125057699778824273932) (lf 6376087583) (lf 6376087583)) (lf 3440941)) (node (node (lf 102815008776331) (lf 9371900838335818137628) (lf 102815008776331) (lf 102815008776331)) (node (lf 1671368) (lf 738678858970333196) (lf 1671368) (lf 1671368)) (lf 138554573144236) (lf 3539313))) (node (node (node (lf 1543626759) (lf 6863008529720864587792) (lf 1543626759) (lf 1543626759)) (node (lf 32438747504683) (lf 7600878305864728363048) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 1157536165243994138) (lf 7583965201) (lf 7583965201)) (lf 69827377979483)) (node (node (lf 95118293049483) (lf 9371702677753190219800) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 141303753916466) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 12147990681) (lf 6346391615862070296604) (lf 12147990681) (lf 12147990681)) (node (lf 12685058221) (lf 9372062998708729348180) (lf 12685058221) (lf 12685058221)) (node (lf 2105553) (lf 9076689887159191650340) (lf 2105553) (lf 2105553)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 7527028273677414498334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583378350214) (lf 1157555955514064908) (lf 963883583378350214) (lf 963883583378350214)) (lf 131407143362735) (lf 3473789))) (node (node (node (lf 40133315338245) (lf 7896134284241535614992) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026184060967) (lf 9372026945722454507560) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410953392339) (lf 1157536165915082788) (lf 120410953392339) (lf 120410953392339)) (lf 68727732084797)) (node (node (lf 43433863667727) (lf 9297942723055982067736) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 9371900852629469298742) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1157555959674814538) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375385)) (node (node (lf 47830836371475) (lf 7379454319987958022172) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819325103) (lf 141303216980001) (lf 12819325103) (lf 12819325103)) (lf 16040911047) (lf 3260747)) (node (node (lf 87971601793166) (lf 9371729702649489375262) (lf 87971601793166) (lf 87971601793166)) (node (lf 1486230763086635018) (lf 141296773971982) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16846348531) (lf 756694358199435294))) (node (node (node (lf 900803498022609030) (lf 7895909108658213191704) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288719377) (lf 9371756733043346669614) (lf 3288719377) (lf 3288719377)) (node (lf 16443416787) (lf 945847192018108454) (lf 16443416787) (lf 16443416787)) (lf 1153061709118619838)) (node (node (lf 7600842263877932630150) (lf 7379535382582227583000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416524441) (lf 8043735281518988918842) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 1108016361022341230) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 32437673615371) (lf 7896026204447548293148) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564861) (lf 909815644542287880) (lf 1564861) (lf 1564861)) (lf 1958123) (lf 3375457)) (node (node (lf 99517413531813) (lf 9297996769550045495326) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249052440094493458444) (lf 88521021014038) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104933028021) (lf 5829855753602429288464)))) (node (node (node (node (lf 1204363) (lf 6420241635954756255760) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9372062969021915398174) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 141303753916438) (lf 131405532684431) (lf 131405532684431)) (lf 9372063017957162926262)) (node (node (lf 909811796654784651) (lf 6641584554839210524696) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 64325524299827) (lf 9371909855430677545006) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401685) (lf 141303753916458) (lf 5973401685) (lf 5973401685)) (lf 3326211)) (node (node (lf 3422773267) (lf 9150512885654113337368) (lf 3422773267) (lf 3422773267)) (node (lf 4094124077) (lf 8855401038958056620110) (lf 4094124077) (lf 4094124077)) (node (lf 6375989279) (lf 9002749775282748817420) (lf 6375989279) (lf 6375989279)) (lf 3195187)) (node (node (lf 6862900449933387776138) (lf 9150566931048665137180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 47834058006599) (lf 1157516373094875148) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 3408249))) (node (node (node (lf 4764917767) (lf 7527109330774125920272) (lf 4764917767) (lf 4764917767)) (node (lf 1342104577746755594) (lf 8043618178033072422952) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027432137) (lf 1157555956453589018) (lf 14027432137) (lf 14027432137)) (lf 1702429936633724986)) (node (node (lf 112710479126669) (lf 7600833261072361553944) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 7896044233139708969014) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270233) (lf 1157536168196784198) (lf 14564270233) (lf 14564270233)) (lf 3293453)) (node (node (lf 98966516727954) (lf 7379409283991684235292) (lf 98966516727954) (lf 98966516727954)) (node (lf 16980091037) (lf 9372081014206750490710) (lf 16980091037) (lf 16980091037)) (lf 1990887) (lf 3547567)) (node (node (lf 121506572230797) (lf 9150341752166807830558) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 1157560353560641548) (lf 1646665) (lf 1646665)) (lf 8855513644349823500462) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 9372026932528314974224) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743823) (lf 8855220876281263800364) (lf 34637770743823) (lf 34637770743823)) (node (lf 1089990970954121427) (lf 1157559255659610148) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 14020102025499227422780)) (node (node (lf 113809185431691) (lf 7600869289869380583448) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639449) (lf 9371927874227233570870) (lf 3825639449) (lf 3825639449)) (node (lf 138003407790235) (lf 1157560357721391178) (lf 138003407790235) (lf 138003407790235)) (lf 3490073)) (node (node (lf 84023517546404981246148614) (lf 7600833263271384809500) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292319) (lf 725157614459142152) (lf 12819292319) (lf 12819292319)) (lf 15503777959) (lf 3457357)) (node (node (lf 1318945) (lf 9371756724247253647390) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 1157533965415399438) (lf 129206509478091) (lf 129206509478091)) (lf 2007157) (lf 837765199141748782))) (node (node (node (lf 1006739467) (lf 6420178589958019465240) (lf 1006739467) (lf 1006739467)) (node (lf 3288670225) (lf 9150404811357684154414) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 1157559255793827878) (lf 1761367) (lf 1761367)) (lf 1056895)) (node (node (lf 1187857) (lf 9297996766251510611992) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 9298140900131284402234) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369885) (lf 1157560360539963508) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2105535) (lf 1071945231127920648) (lf 2105535) (lf 2105535)) (lf 16040943819) (lf 3490145)) (node (node (lf 98967590576290) (lf 7896107270340352737310) (lf 98967590576290) (lf 98967590576290)) (node (lf 13758980237) (lf 141298384551958) (lf 13758980237) (lf 13758980237)) (lf 1135043461982617780) (lf 7526956208386795044880)))) (node (node (node (node (lf 872488965) (lf 8043555114444149587984) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 7600833269868454576168) (lf 97318121824421) (lf 97318121824421)) (node (lf 1071971074416623758) (lf 747686059164614682) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 66528305946681)) (node (node (lf 15944059559941) (lf 7527028270378879615000) (lf 15944059559941) (lf 15944059559941)) (node (lf 11363716799950966136868) (lf 9372062977818008420398) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385241) (lf 111061479538738) (lf 5973385241) (lf 5973385241)) (lf 3482023)) (node (node (lf 1728659) (lf 9371900836136794882072) (lf 1728659) (lf 1728659)) (node (lf 4094074909) (lf 9371927887421373104206) (lf 4094074909) (lf 4094074909)) (node (lf 1056861) (lf 747674507313201164) (lf 1056861) (lf 1056861)) (lf 3326259)) (node (node (lf 8043618171440365453450) (lf 9372062967922403770396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468220762355195910) (lf 141296639819788) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 69826438094895) (lf 3506553))) (node (node (node (lf 13355786375) (lf 8043618164838932889616) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 7822320299542938452008) (lf 33538124898317) (lf 33538124898317)) (node (lf 8855378520966094717072) (lf 1157560354500165658) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 140204578857179)) (node (node (lf 918820095555379338) (lf 6862972505321892069400) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65425170161687) (lf 9371783759039157452854) (lf 65425170161687) (lf 65425170161687)) (node (lf 67626206978075) (lf 1098987171535028294) (lf 67626206978075) (lf 67626206978075)) (lf 3375377)) (node (node (lf 116560313417880) (lf 8043492070646436053020) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341883) (lf 9372063014101892137072) (lf 8523341883) (lf 8523341883)) (lf 1990819) (lf 3260743)) (node (node (lf 17044242358287) (lf 7527046288075924013086) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646791) (lf 141296773808142) (lf 1646791) (lf 1646791)) (lf 1974385) (lf 734173610880778264))) (node (node (node (lf 110510650499207) (lf 6198808653873847435288) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403519221927) (lf 8043618180232095678508) (lf 131403519221927) (lf 131403519221927)) (node (lf 1089990970954113170) (lf 91270269976614) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2089087)) (node (node (lf 113811198713999) (lf 7527091320773662916632) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 8043681238323460374586) (lf 8120639513) (lf 8120639513)) (node (lf 1126020867820175514) (lf 1157555960211685458) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3375389)) (node (node (lf 84628054252200188107210760) (lf 6862972507520915324956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325151) (lf 738678858701897736) (lf 17114325151) (lf 17114325151)) (lf 16712081609) (lf 3227987)) (node (node (lf 270353) (lf 9371765731446508404766) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 1071945231530573838) (lf 120410416439435) (lf 120410416439435)) (lf 8121131061) (lf 1135009371618508858))) (node (node (node (lf 1812062219) (lf 7379409281792660979736) (lf 1812062219) (lf 1812062219)) (node (lf 11879702697) (lf 8855274920576303972398) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470487) (lf 10804936746) (lf 52232641470487) (lf 52232641470487)) (lf 2105599)) (node (node (lf 44531361898505) (lf 7896107267041817853976) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439015923739) (lf 9298276008120105762874) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (lf 3457321)) (node (node (lf 87421711769739) (lf 9371783744745506291740) (lf 87421711769739) (lf 87421711769739)) (node (lf 1515697) (lf 1107974028146950152) (lf 1515697) (lf 1515697)) (lf 16980467917) (lf 3285391)) (node (node (lf 1324087979945549830) (lf 7600977379558972555294) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14832738445) (lf 17247387670) (lf 14832738445) (lf 14832738445)) (lf 66528440148023) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 155653) (lf 6862900443329807499280) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 9371873817837565493278) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556239) (lf 115459526115350) (lf 61028197556239) (lf 61028197556239)) (lf 140204444672183)) (node (node (lf 5033517067) (lf 8043492068447412797464) (lf 5033517067) (lf 5033517067)) (node (lf 11289668611578937106450) (lf 9371864819434403758126) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426780905495) (lf 141300800765994) (lf 65426780905495) (lf 65426780905495)) (lf 3219847)) (node (node (lf 7674638256168252850316) (lf 9371846792941266337816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 9372081006510169096264) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376087639) (lf 7748326142271943819276) (lf 6376087639) (lf 6376087639)) (lf 3326251)) (node (node (lf 120407060603019) (lf 8043708243428550230044) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105505) (lf 725164211797442572) (lf 2105505) (lf 2105505)) (lf 16174915757) (lf 3457393))) (node (node (node (lf 1543577607) (lf 9371729694952907980816) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 7379508369780556333096) (lf 11342766217) (lf 11342766217)) (node (lf 5436448785) (lf 891801247240732698) (lf 5436448785) (lf 5436448785)) (lf 16712130805)) (node (node (lf 42334217805837) (lf 8855193843688383250456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 134151224066098) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 12147990675) (lf 9372062965723380514840) (lf 12147990675) (lf 12147990675)) (node (lf 12685107381) (lf 9371909876321398472788) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 9076743917160580661260) (lf 1777873) (lf 1777873)) (lf 3350935)) (node (node (lf 10478020867438799962124) (lf 6715371534432717832222) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118210990497927) (lf 945844441829752844) (lf 118210990497927) (lf 118210990497927)) (lf 140203773485231) (lf 3391869))) (node (node (node (lf 1122313) (lf 7600977371862391160848) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 9371864816135868874792) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522263958689046546) (lf 891802896977936420) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 9372081034554964132026)) (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287311014) (lf 8855364996966898057270) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 50033349713947) (lf 945866983227408458) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 30238650343447) (lf 6346436651858344083484) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 88521021857818) (lf 8523341871) (lf 8523341871)) (lf 1892551) (lf 3162443)) (node (node (lf 86441664369572614550798358) (lf 7379481342685233922078) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646729) (lf 747686058359308302) (lf 1646729) (lf 1646729)) (lf 16577896691) (lf 837759151358033948))) (node (node (node (lf 110512261177481) (lf 7379400274593406222360) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731410574) (lf 9372026947921477763116) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1531287651155116117) (lf 1157533967026012198) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 115457138711704186097745982)) (node (node (lf 113811198697607) (lf 9150404799263056248856) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622761) (lf 8043708259921224646714) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 1126015366369067090) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 88519813251080) (lf 466993) (lf 466993)) (lf 136355549855912) (lf 3424597)) (node (node (lf 1351843) (lf 8043618172535514284062) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212746) (lf 1157560353694859278) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 139104664576181) (lf 1144050655733727352)))) (node (node (node (node (lf 1138823) (lf 8043492064049366286352) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9298140884738121613342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 134151224066070) (lf 131405532717255) (lf 131405532717255)) (lf 9372063017957968363734)) (node (node (lf 10403045515) (lf 9371657641756916432920) (lf 10403045515) (lf 10403045515)) (node (lf 1378133375436873746) (lf 9298086850338686091310) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 135254427492562) (lf 134151224066090) (lf 135254427492562) (lf 135254427492562)) (lf 3285391)) (node (node (lf 1812127763) (lf 7822347312344609701912) (lf 1812127763) (lf 1812127763)) (node (lf 137451571470490) (lf 9372026965513663807564) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376054863) (lf 738667307521572876) (lf 6376054863) (lf 6376054863)) (lf 3457325)) (node (node (lf 120407194820747) (lf 8043744272225569259548) (lf 120407194820747) (lf 120407194820747)) (node (lf 1736904) (lf 738667313360044044) (lf 1736904) (lf 1736904)) (lf 131957100478636) (lf 3211639))) (node (node (node (lf 2617368583) (lf 7527091316375616405520) (lf 2617368583) (lf 2617368583)) (node (lf 10994520702001000833034) (lf 9371765736944066543656) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448525) (lf 945844442769276954) (lf 14027448525) (lf 14027448525)) (lf 69827377979451)) (node (node (lf 112710479093899) (lf 6420241640352802766872) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 9371927873127721943092) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885013) (lf 137449758998578) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 14295474329) (lf 6641539521041959993372) (lf 14295474329) (lf 14295474329)) (node (lf 12685058205) (lf 9372081013107238862932) (lf 12685058205) (lf 12685058205)) (node (lf 1712289) (lf 9076743930354720194596) (lf 1712289) (lf 1712289)) (lf 3473729)) (node (node (lf 10478164998020239958028) (lf 7600815249972386922526) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1035941177416278150) (lf 1098966829160628236) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140203773255855) (lf 3506557))) (node (node (node (lf 22541666164741) (lf 9371873810140984098832) (lf 22541666164741) (lf 22541666164741)) (node (lf 34637770743847) (lf 9372080988917983051816) (lf 34637770743847) (lf 34637770743847)) (node (lf 133605361361107) (lf 1071946882073083940) (lf 133605361361107) (lf 133605361361107)) (lf 14020102025499227619420)) (node (node (lf 81605370651179753903570950) (lf 9371729699350954491928) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855819) (lf 1098989370558283850) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 47832447049751) (lf 7600815248872875294748) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325087) (lf 141303619682337) (lf 12819325087) (lf 12819325087)) (lf 16040911015) (lf 3293515)) (node (node (lf 104464343359642) (lf 6862999530218191224862) (lf 104464343359642) (lf 104464343359642)) (node (lf 1486237360156401674) (lf 88520215904270) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 16577880275) (lf 837759151492251678))) (node (node (node (lf 900812294652502150) (lf 8043483061248158040088) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288703017) (lf 6863008546213539004462) (lf 3288703017) (lf 3288703017)) (node (lf 1777877) (lf 1071947981584711718) (lf 1777877) (lf 1777877)) (lf 1153061709118554302)) (node (node (lf 7600842271574581174410) (lf 7600896311467144855576) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622825) (lf 8043744288718243676218) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 1157560360137310318) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 50029859659787) (lf 9371765730346996776988) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564857) (lf 1157536164036034568) (lf 1564857) (lf 1564857)) (lf 2056427) (lf 3408225)) (node (node (lf 810742502202319010) (lf 9371783745845017919518) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12249052440094493458444) (lf 141297579147286) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104664330421) (lf 6346364587667236257808)))) (node (node (node (node (lf 1335435) (lf 6862963493724590800912) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 9372080983420424912926) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071971074416656582) (lf 137449758998550) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9372058511608756486326)) (node (node (lf 1155085) (lf 6715371531134182948888) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8855419035764380090414) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 137449758998570) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 5570256915) (lf 9298086838244058185752) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 9150548944137946316878) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 9076536751577721241612) (lf 8523603999) (lf 8523603999)) (lf 3227955)) (node (node (lf 8043492070650799079562) (lf 9298140883638609985564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1468220762757857351) (lf 88520081621004) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69826572574799) (lf 3424633))) (node (node (node (lf 4765048839) (lf 7600896307069098344464) (lf 4765048839) (lf 4765048839)) (node (lf 1342104577880973322) (lf 9371783751342576058408) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027432081) (lf 1098966830100152346) (lf 14027432081) (lf 14027432081)) (lf 140204713140467)) (node (node (lf 112711552868493) (lf 7895981166252251250712) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 8043618185729653817398) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711884953) (lf 945864784204152902) (lf 16711884953) (lf 16711884953)) (lf 3211535)) (node (node (lf 116558702772370) (lf 7526983236581629083676) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564735) (lf 9372026973210245202010) (lf 1564735) (lf 1564735)) (lf 1892515) (lf 3162439)) (node (node (lf 12684861581) (lf 6420241643651337650206) (lf 12684861581) (lf 12684861581)) (node (lf 1477229061658452038) (lf 1125988426924900364) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 9372026984762365821102) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 9372062961325334003728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 9371729710346070769708) (lf 61026049810447) (lf 61026049810447)) (node (lf 981902380739747986) (lf 1157560355171254308) (lf 981902380739747986) (lf 981902380739747986)) (lf 14020102025498824769596)) (node (node (lf 87420906365063) (lf 7896017195049270280216) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639541) (lf 9372026953419035902006) (lf 8120639541) (lf 8120639541)) (node (lf 1126020867820241098) (lf 1126010968322555978) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195163)) (node (node (lf 84023517546408279781031942) (lf 7895981168451274506268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325175) (lf 1157503178686709768) (lf 17114325175) (lf 17114325175)) (lf 16175128777) (lf 3490125)) (node (node (lf 270367) (lf 6863008537417445982238) (lf 270367) (lf 270367)) (node (lf 113813212455051) (lf 909815644944941070) (lf 113813212455051) (lf 113813212455051)) (lf 8389599349) (lf 1144014371850010678))) (node (node (node (lf 1812045835) (lf 6641539518842936737816) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 9371765740242601426990) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587207) (lf 1107976778603741222) (lf 48934106587207) (lf 48934106587207)) (lf 1056893)) (node (node (lf 9346855575561) (lf 9371783742546483036184) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232283) (lf 9371927876426256826426) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853205) (lf 1126034058066739316) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 8855274910680699322396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548473) (lf 1157555955245629448) (lf 1548473) (lf 1548473)) (lf 16846250187) (lf 3514795)) (node (node (lf 1368103) (lf 8043681222930297585694) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 10804871190) (lf 13758980237) (lf 13758980237)) (lf 2023543) (lf 7895891089861657165840)))) (node (node (node (node (lf 2483101701) (lf 6715398548333900709904) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 6641611585233067819048) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465229) (lf 88521021145114) (lf 5436465229) (lf 5436465229)) (lf 13872528070710259515448)) (node (node (lf 24740957921293) (lf 7600815246673852039192) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622757) (lf 9372080992216517935150) (lf 12416622757) (lf 12416622757)) (node (lf 8120901705) (lf 141300800766002) (lf 8120901705) (lf 8120901705)) (lf 3514795)) (node (node (lf 14161240211) (lf 8043744270026546003992) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 9298239990318203011150) (lf 8389107765) (lf 8389107765)) (node (lf 106390194915959185433296928) (lf 9224119711366920847372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797)) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1286173) (lf 1286173)) (node (lf 1468220762757849094) (lf 891801246301208588) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1648379043718479918) (lf 3187075))) (node (node (node (lf 11208351879) (lf 8855274904083629555728) (lf 11208351879) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 7896107275837910876200) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728595) (lf 1125988427864424474) (lf 1728595) (lf 1728595)) (lf 140204578660539)) (node (node (lf 918828891648401546) (lf 7379481339386699038744) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1157559257941311558) (lf 52232909905995) (lf 52232909905995)) (lf 3408145)) (node (node (lf 17044108140563) (lf 8855148809891132719132) (lf 17044108140563) (lf 17044108140563)) (node (lf 4228309039) (lf 9372081028500401651824) (lf 4228309039) (lf 4228309039)) (lf 133056612319394) (lf 3293511)) (node (node (lf 52228882915351) (lf 7600833264370896437278) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490512009) (lf 725164211931660302) (lf 13490512009) (lf 13490512009)) (lf 13577380161132323012656) (lf 756694357796782104))) (node (node (node (lf 92919001325703) (lf 6346382606463792283672) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 7600977387255553949740) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 141298384584742) (lf 1744981) (lf 1744981)) (lf 69827243729007)) (node (node (lf 96217938911371) (lf 7600878297068635340824) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 8043699252721969889338) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 1098993768604794962) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391773)) (node (node (lf 10330573028833030774792) (lf 7527055294175667142684) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9371806279240076607646) (lf 1157515273314795528) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16712081577) (lf 3277139)) (node (node (lf 1319071) (lf 7379535385880762466334) (lf 1319071) (lf 1319071)) (node (lf 1053962173398221003) (lf 1157555955648282638) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 66528305913909) (lf 1144016570873266234))) (node (node (node (lf 2885804043) (lf 7526983234382605828120) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 9150422825756193669166) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 17247387690) (lf 65426781003847) (lf 65426781003847)) (lf 2105597)) (node (node (lf 82209907429036952849072140) (lf 8043681219631762702360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949035) (lf 9372062984415078187066) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353237) (lf 6125012663782550487052) (lf 16980353237) (lf 16980353237)) (lf 3195179)) (node (node (lf 102815008792731) (lf 7600977378459460927516) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515681) (lf 1125988426656464904) (lf 1515681) (lf 1515681)) (lf 16980467885) (lf 3342703)) (node (node (lf 1324087980348203014) (lf 7896125284738862252062) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1679501) (lf 108862456250390) (lf 1679501) (lf 1679501)) (lf 69826975031351) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 90119) (lf 7526983229984559317008) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 8043744273325080887326) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028197523471) (lf 141301337702422) (lf 61028197523471) (lf 61028197523471)) (lf 140204310421719)) (node (node (lf 9597722763) (lf 8855148807692109463576) (lf 9597722763) (lf 9597722763)) (node (lf 1378133375436881971) (lf 7896134300734210031662) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135804116164807) (lf 115459526115370) (lf 135804116164807) (lf 135804116164807)) (lf 3227907)) (node (node (lf 7674638256168252850312) (lf 7600977376260437671960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 9371873843126332932172) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087631) (lf 9002704739286475030540) (lf 6376087631) (lf 6376087631)) (lf 3375405)) (node (node (lf 120409073885339) (lf 9371873816738053865500) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445588753034933305504) (lf 693631317086257164) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16980222125) (lf 3482023))) (node (node (node (lf 2617319431) (lf 6862999522521609830416) (lf 2617319431) (lf 2617319431)) (node (lf 11342749833) (lf 7600869298665473605672) (lf 11342749833) (lf 11342749833)) (node (lf 7583965257) (lf 1157533966220705818) (lf 7583965257) (lf 7583965257)) (lf 9445854497302812229816)) (node (node (lf 81000834017446539126980612) (lf 9150341748868272947224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796967) (lf 9371873829932193398836) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 141303619682354) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 14295474323) (lf 9372080980121890029592) (lf 14295474323) (lf 14295474323)) (node (lf 12685107373) (lf 9371927890719907987540) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 9076536759274302636058) (lf 2105561) (lf 2105561)) (lf 3375425)) (node (node (lf 10478164982626875817996) (lf 6862945487022662680606) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393151111) (lf 1157540562351046668) (lf 118211393151111) (lf 118211393151111)) (lf 131407411798191) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 7896125277042280857616) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 7822347321140702724136) (lf 1433647) (lf 1433647)) (node (lf 1522266157712302098) (lf 1157533966891794468) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 9298289549712696230074)) (node (node (lf 43433863553039) (lf 8043564126041450856472) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252682408119) (lf 9150512902146787754038) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072694811) (lf 1157540566511796298) (lf 67626072694811) (lf 67626072694811)) (lf 3227927)) (node (node (lf 47830836387863) (lf 6420223628153316507676) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 141300532297761) (lf 8523341855) (lf 8523341855)) (lf 1892519) (lf 3195211)) (node (node (lf 86441664369572614550798350) (lf 7600842271570151194654) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 1157516373229092878) (lf 1663051) (lf 1663051)) (lf 16846332147) (lf 927831143905607708))) (node (node (node (lf 110512261243017) (lf 7526974227183351070744) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 9372062976718496792620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416787) (lf 909818394999078950) (lf 16443416787) (lf 16443416787)) (lf 115457138711701987074490430)) (node (node (lf 6420178585566483398790) (lf 9297978751853001097240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622745) (lf 9298086856935755857978) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 1099009161767583854) (lf 6241869853) (lf 6241869853)) (lf 3408159)) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 891801246032773128) (lf 401441) (lf 401441)) (lf 136354878521512) (lf 3359067)) (node (node (lf 1368227) (lf 8855274911780210950174) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1125988427059118094) (lf 1679437) (lf 1679437)) (lf 134706483601589) (lf 1144052854756982908)))) (node (node (node (node (lf 1204359) (lf 6346436645261274316816) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9371927861033094037534) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 141303619682326) (lf 113813078204559) (lf 113813078204559)) (lf 9372063017957968363702)) (node (node (lf 13624270987) (lf 6346436649659320827928) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 9371873826633658515502) (lf 1482805) (lf 1482805)) (node (lf 135254427492550) (lf 141303619682346) (lf 135254427492550) (lf 135254427492550)) (lf 3293443)) (node (node (lf 3422740499) (lf 7896134288639582126104) (lf 3422740499) (lf 3422740499)) (node (lf 1548349) (lf 9372062994310682837068) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 738667308058443788) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 120409073868947) (lf 9371909845535072895004) (lf 120409073868947) (lf 120409073868947)) (node (lf 1736908) (lf 1157515273583230988) (lf 1736908) (lf 1736908)) (lf 138554170245292) (lf 3252619))) (node (node (node (lf 4764852231) (lf 7896026197850478526480) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577880981547) (lf 7379535391378320605224) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448521) (lf 1157540563290570778) (lf 14027448521) (lf 14027448521)) (lf 68727731871803)) (node (node (lf 112711552835723) (lf 7379472332187444281368) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638307680295) (lf 9372026952319524274228) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 141304022384690) (lf 14564368537) (lf 14564368537)) (lf 3178765)) (node (node (lf 14295670937) (lf 6715326497336932417564) (lf 14295670937) (lf 14295670937)) (node (lf 12684992669) (lf 9372026971011221946454) (lf 12684992669) (lf 12684992669)) (lf 1153042465383121056) (lf 3506497)) (node (node (lf 10537361549) (lf 7822176178857304195102) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575462789254) (lf 1157559254048997388) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 9372026984762366017742) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 9371900831738748370960) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 7527055302971760164908) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 1157555957124677668) (lf 133605361377491) (lf 133605361377491)) (lf 14020102025499227619388)) (node (node (lf 81605370723237347941498886) (lf 6715425574329711493144) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825655833) (lf 9150548930943806783542) (lf 3825655833) (lf 3825655833)) (node (lf 120410684874907) (lf 1157559258209747018) (lf 120410684874907) (lf 120410684874907)) (lf 3424537)) (node (node (lf 84022336846697872777953286) (lf 8043537106642709839900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325179) (lf 725156514947497992) (lf 17114325179) (lf 17114325179)) (lf 16577781959) (lf 3342667)) (node (node (lf 855771900802187406) (lf 7379508364282998194206) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1486237360290619402) (lf 141296774037518) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16846315731) (lf 900809546275553310))) (node (node (node (lf 900812294652559497) (lf 6198817661073102192664) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288702993) (lf 7600878309163263246382) (lf 3288702993) (lf 3288702993)) (node (lf 1810645) (lf 1157555957258895398) (lf 1810645) (lf 1810645)) (lf 1153061708850118846)) (node (node (lf 7600842271574581174406) (lf 7896044216647034552344) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622809) (lf 8855419042361449857082) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 1157562559160598638) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 945844441561317384) (lf 1564849) (lf 1564849)) (lf 1925323) (lf 3440993)) (node (node (lf 94569275629730) (lf 7527172388865490616350) (lf 94569275629730) (lf 94569275629730)) (node (lf 1495245659191222284) (lf 90170758299670) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1135043461982863572) (lf 6715299469142098378768)))) (node (node (node (node (lf 1335443) (lf 7600833256674315042832) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 6715389554328785485864) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 936862535504150670) (lf 738678859909857306) (lf 936862535504150670) (lf 936862535504150670)) (lf 2039929)) (node (node (lf 15944059559947) (lf 6862945483724127797272) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363464596172608782372) (lf 9371927869829187059758) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5973401625) (lf 141304022384682) (lf 5973401625) (lf 5973401625)) (lf 3416479)) (node (node (lf 5570453523) (lf 9371873814539030609944) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 9371909873022863589454) (lf 8389107771) (lf 8389107771)) (node (lf 778329) (lf 9224110704167666089996) (lf 778329) (lf 778329)) (lf 3277107)) (node (node (lf 8043618172539944263826) (lf 9371927859933582409756) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12027664488512367419398) (lf 141296639754252) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 69826572574767) (lf 3449251))) (node (node (node (lf 9597689991) (lf 7822257235954015617040) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 1157559254988521498) (lf 16174948553) (lf 16174948553)) (lf 139105067229371)) (node (node (lf 112711552966797) (lf 6641611576436974796824) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 8855274924974350483510) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 1071965573770756166) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 116560313385106) (lf 7600770212876601507868) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228341815) (lf 9372063002007264231514) (lf 4228341815) (lf 4228341815)) (lf 1990891) (lf 3211591)) (node (node (lf 14832345229) (lf 6862963501421172195358) (lf 14832345229) (lf 14832345229)) (node (lf 12101460473106039095304) (lf 1157562552583929868) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 9372026984762097385646) (lf 3473791))) (node (node (node (lf 79791760605869319544422404) (lf 9372080975723843518480) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 9371765739143089799212) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089988771796639890) (lf 1125990077601628196) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16980599029)) (node (node (lf 113809185431687) (lf 6863008534118911098904) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825541145) (lf 9372062982216054931510) (lf 3825541145) (lf 3825541145)) (node (lf 990912328639266970) (lf 1157562556744679498) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)) (node (node (lf 10330573015638421454856) (lf 8043555121041219354652) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819226783) (lf 88519813021704) (lf 12819226783) (lf 12819226783)) (lf 16175128745) (lf 3359055)) (node (node (lf 270365) (lf 7600878300367170224158) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 1157536164438687758) (lf 120410282221707) (lf 120410282221707)) (lf 68727597867093) (lf 927843788759089210))) (node (node (node (lf 2885787659) (lf 6715326495137909162008) (lf 2885787659) (lf 2885787659)) (node (lf 7583703057) (lf 7600896323561772761134) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 1157560355305472038) (lf 48934106587159) (lf 48934106587159)) (lf 1056889)) (node (node (lf 44531361898509) (lf 7600959361861928157208) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638576115755) (lf 9298239979323086733370) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853197) (lf 1157562559563251828) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548449) (lf 1098966828892192776) (lf 1548449) (lf 1548449)) (lf 16175161549) (lf 3539297)) (node (node (lf 10846928735012546469894) (lf 9150485867354883948574) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1712333) (lf 17247322134) (lf 1712333) (lf 1712333)) (lf 69827109511255) (lf 5829873768000938803216)))) (node (node (node (node (lf 2483134469) (lf 7527055287578597376016) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7379481348182792060968) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965263) (lf 141297579278362) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445950812216)) (node (node (lf 42333143965709) (lf 7822176175558769311768) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058213) (lf 9371765743541136310324) (lf 12685058213) (lf 12685058213)) (node (lf 5973286937) (lf 115459526115378) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 10537345171) (lf 9150548914451132366872) (lf 10537345171) (lf 10537345171)) (node (lf 4094009373) (lf 9372026966613175435342) (lf 4094009373) (lf 4094009373)) (node (lf 1810649) (lf 76969169731596) (lf 1810649) (lf 1810649)) (lf 3424565)) (node (node (lf 33537051025421) (lf 6346436652957855711262) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 1157533965281181708) (lf 118211393167559) (lf 118211393167559)) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 13355835527) (lf 9297996761853464100880) (lf 13355835527) (lf 13355835527)) (node (lf 11068316686594672508940) (lf 8043681228427855724584) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 50033618231379) (lf 1157562553523453978) (lf 50033618231379) (lf 50033618231379)) (lf 138005018534075)) (node (node (lf 918828892453732493) (lf 7527055291976643887128) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93696104730989123407757334) (lf 9371846809433940754486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626341195859) (lf 1107994370789785670) (lf 67626341195859) (lf 67626341195859)) (lf 3440913)) (node (node (lf 30238247673875) (lf 9150296715071022415900) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228309023) (lf 9372081032898448162936) (lf 4228309023) (lf 4228309023)) (lf 958501) (lf 3342663)) (node (node (lf 52231030431771) (lf 8043555122140730982430) (lf 52231030431771) (lf 52231030431771)) (node (lf 13490512009) (lf 1157509776159227918) (lf 13490512009) (lf 13490512009)) (lf 1657395039200477232) (lf 783715955561054232))) (node (node (node (lf 110511187370119) (lf 6420169582758764707864) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780697969049742) (lf 8855364991469339918380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1531274456747122770) (lf 91270270042150) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 69827243728991)) (node (node (lf 113810124955787) (lf 7822239225953552613400) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639145) (lf 9298077849736501100602) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1157559258746617938) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 972878685320454280) (lf 7600842270470639566876) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516157) (lf 1157516372826439688) (lf 516157) (lf 516157)) (lf 16174882985) (lf 3293523)) (node (node (lf 1319069) (lf 7527109338470707314718) (lf 1319069) (lf 1319069)) (node (lf 981897982156300426) (lf 1098966829294845966) (lf 981897982156300426) (lf 981897982156300426)) (lf 8389566517) (lf 1144026466477916236))) (node (node (node (lf 5033287691) (lf 7600770210677578252312) (lf 5033287691) (lf 5033287691)) (node (lf 11879686289) (lf 9297996778346138517550) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 108862456250410) (lf 47834326425623) (lf 47834326425623)) (lf 2105593)) (node (node (lf 82209907429036952849072136) (lf 8855337958876459368472) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 9372080998813587701818) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 693631311247785996) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 120407194837147) (lf 8043699236229295472668) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105529) (lf 725157614727577612) (lf 2105529) (lf 2105529)) (lf 15772262573) (lf 3375473)) (node (node (lf 100617059377319) (lf 8043699237328807100446) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 141300532297750) (lf 1695823) (lf 1695823)) (lf 1684412239320891446) (lf 7895909104260166680592))))))
set_option maxRecDepth 524288 in
private def p26151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21d418d8d1b0662222c33a84f3035a1b8c34e87ad0ca217646d9c5611111346e7048d1b04fa0e1c5c882211715346e43a867d0cfe222c444813b0bb211c45d74d19833a36cc43781331a1b2e6c192829f1a1a21e25cdc1611bde2e6c68c8d1b070e086c686cd0d05f6343a68dcb9905f62e5268ccd1905f6346a5cdcb9b05f62e5a705c56d0b19382613e832b03d6381e5c78b8b070d37d613e832b03d609126d9c19d1bb237d424884af096612d425489b913e627c44fb831f09da19dc0d686dd0dbe1a5c34c876d0eca11dc22f429d9b660a722bec31b0af936ce079819d0026373a62ccdd91b660484259831b139d315e62b8c59070d37e60f08dd90a4e0e1a6d9cdd90242048c25984b5139e27c44fb82d509da17740d6829b0dbe1e5c38f45e78b9614f20e4c161018207746fc81c8853b06ec0b08047009203e40ed80c10036007414e82cb06da0dd46f383051be60c543e7886f05ca0b7c43a857d10ed0a7614e819d0376012c023804901f2076c07980c1003600740228db31bf6179c6fcc1611bf137ee6ec84af1bf536ce0ce81611bce36cc2f3c86f10f604d409985e71c0b37f4700c389017d37f60f5832b054536ce0ce8dd91bea12bc25989b913e20c7c4fac4ed1ab50a760ce81bb02c2011c02480f903b6030400d801d053a0db41ba8de7060a37cc3e789dd90de0b9409947cf862a0b2c17382eb05c2268c4d2857d85060cdc6d98296853b0a740ce81bb0096011c02480f3018201142be80bf0172022c4ee836b0f9e06746ec84af1bfa04e24eec19d02c2379c70081611bce06746ec84af096604e44fa81691bde0c944ee457d82c20304702836b06de0dc42be87cf826a380c099457d9bb212bc25984b5039604e44d487cf054608a42a385ef0afa14f2702cde71bea04d4099832b1c0711c41514df583c2376429384af096604e44d48de1865609f41c3430d9bce37bc1938df4853b0674025804700920114121829d033a03cc05c808b017e06740dd81610182378418681691c0637e470089f5825e376425484570a3e12cc26b89f49c0705846f38de11bfa380609a838910f5379e0ee81c8861b378414f81bb02c203046f78df91bce378414f81e51bfa21e443d830d0ab237fe2b6853c9bfb04bc6ec8dfb89660e326fcc3710182072a6fbc8ed018e22ea6f7c3051bde07246fac8791bb627726f9c9a705d621e26f8c6e306d21a743974def83ba078443c429d83ca0a7409982eb03e137b64548ddb148537ae63e8c7b070d37a662d8c5d070d379e4d48ddb10dd37961a483049bc304cc6f08138938b27146ed88729bc71dec3804de1895e37626a8c3cb1aa208ca6efc54d0a7937762a6820a9bb70784259815e9bb307840af4dbb8aa2153c364c04300310aae0dd80470092006c1558dbb0d92347a6ebc7490eb51b2600280010d9137261918dc888f71e3c35b447788f611dc28e4dd58a9214f26e9c7370d0a1d1c1e54dd1890e116a6e7c3fd017537362a086690c29199e33985110ccd372e33986669b9319d42798369035a371e3948dc58f4e1b726e1c6790b7a37061b487850f0e1cb26ddc2ab0376011c0248005000236ec364c2b30d9136ee0ce801d01e636ea3a5c005000605dc36c868d0e960f3a6dfc7a70f0136ee6dd8dbd87fa02fa6ddc2431a5136e61dd83a88d93053c364868d0de607ea6dbc00d076136d63bf87b10ead146e6a883cc85570aac024824f0006000428d8230855703e40ed801b003a0c7c1558d5b835a1b8434d870d0481146e6ad86fc85730a840f942ab8376011c024824f1b620aac15c831f003a006c0ed80f90a360da439486970e1209026d9c71d0e3e1a5c34c87290dbe0da428d81ac9b63001400081f7029e1bcc6d7c77b0d912c76340867d0cf62c8c2cb8b1c9b5b094412b8bca83130e141b98189039935d62e68d748e7b1da439e4dab879e354411a4da980fa093c11a4705806e03a234ac6950e09369e381869180161a3e348868e9b4b1a5437b4da38dee0e746d0c6950e7d1ad63cf86b49ae335c40fe4d9f806a1a0433f85630aca0ecc109839903f21cf43b486f49b3b15042b14d9b88ba0e3a69fcd3f073136662248d979ae60e726cac5410a7935ce39b879f0eb11d263c787489aa719f433d856d1ae6354c3224d93856a0a326c8c4811815363e1dd83ae9ae714846b984d70ada35fa6c6c3f3071d2b162cd85971589362e2a18cf308fa151465e4d89851635ec2234d878ed21d7a6c2c77b0eb9360e1e885889b0300d40fd4d7f8d0219f41f885889afb11241468d7b8ebe1da438c4d79805a095c0fe4d7799da10046604d758cfe19ec1bf83730586183a6b9c56d0b9e19f433d8d530c8535c637786850e260a326b7cd390e2535b61598c129ad7151420a4d698a7e333a6b3c29505151abe3ce86ae9acb19fc33e846b0bdd358e3bd87169ac3002c3a4878f0d0d357e02d81068207040c01b8d5d810e03aa6adcd3903f135662a18cec9aaf17f454d43cd810a0f326aac5fb1641354e1bc8373060935463818d4f8ed21d326a6c3cf1a970e746a287469a931a0433f85629a8f1c0c11a4d458f3e1cda6a1c78f0dfd35061cd8d3f8766158a69ac2511a6a34f60fe8d3b8dfa34e63cf86ee9a6f302c1288bf69a6b020412882349a6704542244d31806a07f2603c117021e301a697c1e704bd) (q (ReplayFast.packedGroup 6 0x21ec0da8b8d138a031c43f842f06e621640ef8005000600040db80b710fa13a462c834905e20d54446835d0ce60a940a786c50d0a1b540ba85091a22220c252852e9a23124c21f851d08be343e3b68d0b8f4e1d8a1aac42f06e60cd41aa88770a5e0c34258867711110d2619a80050006000443c817306920d3c36a8877111a1a1416686730d8a0da40a8872f0926143c3b9c69d0ee614725c6c34b171a21e262cc4e9036a0cd40e48045003a006c0ed80fb01f20124023804b02c206ec0f68253000a000c0008363062221e40b98349069e0d2c36a8877111a271434280c70d8a0544249850f0bfa14743b5876d0d421a5c3d787510cc60fac264874a844706d41b9836b0376011c022801d0036076c07d80f90092012c0b081ed04a6072442c81df10f61eec27f84ab024e06e4055801904462e344e280c710fe2e6e217852e971b0cd41a8835910ee22343aac6730619088e022801d0036076c07d80f90092011c0258161037607b412981c910f606d443780c1000a000c000887902e60d241a7834b0daa21dc44689c50d0a031c362887f02a20e844fc84730bfa081c2b0822108d2184c695847f1a5906d60dd8047008a007400d81db01f603e4024804b02c207b412981c910b206d419681df10f621bc3dd80c1024a04c4440832f10e21c2c1c3827b138a031c43f87550e1e21f4280822303711c3e274870e844702b400c822313f30e840214755808a011c025804910de2164196801d003604c4197887102c20c4c6f7470b8cfa19fc445888909d60c842eb849908ca09043b287970e150cbe7048281816e0e3a0dac1bb008e011400e801b03b603ec07c8049009605840f68253039221d443d886f0f762164140830f065e0ccc0da887111161d5443e8389110207cc2f08d130ac217ca4f7c491094a12c425588831112220416a85dd09d60aaa3aac4ef0e1f09041f7870f0eea1d52140c1db01f2011c0dd81ed008a007400d80fb0092012c0b08253039221d44f7885903be21ec43780f3070e09f4140827b10e2221c4e283190cf2031c43f89f10372137c27f85031102222c2f082410caa1c343c387aa93e3077c0db89f093ef1c9c4f9c7b10f5d27c621788750a5e124425284b10956220c444813711020b54009811b0bba0aac05e84e1110a0f4426b49ef803a001400180010ce219ec33e867f111a222c444831d0bb20b5414d871d0d2e1ca41b4833b068205cc0a786d513bb1e7c36249cf8ce219ec33e867f111a222c444834513730c7416a84838bb2120a4d3c8bd018e23da499c5f90bfa247a466c6c9015a0e3a186c311059a0a0c1b4830d052d217e3d3871c8f9f233406389168daf22e406388dc8d93079411083bb0d9115f645b80c711a5137642f80c710d1094e06081e11bb2124428f8527095e12cc25a84a9039626a44f989f113ee24cc33b812b139e177416a8253055613a427589ef13f20ccc1c381b9066a02dc4dc831909070a6c1b4830d8e3a1e9c39442ab8cee11943b186970eda1e4c28e84830c3d094e13e827b1372271418c829b0e3a1c7c34b86990e521c2c1b48253047907b60dd8161008e012407c81db0182006c00e81ed0c520aac165836d06ea379c186886f05ca0b7c43a88770afa0c246f9430d86ea0db417587cf0612269a155c1ed055606ec0258047009203e407d81db018201140e48dfb10de137443d862900360074186836b1c161b5c5c689dd0ac222044448d1913eb174c15146d79c1618a40ce81eb10e227d462c430d80360074022830d17360c9414f887905fe343a186c19d003600740228005000604cc09d811b08ba0c346878d1105fe131c22381770eb61e3c36b430d82c2346c186830105fe347a26ec045008e07240dd804b003603cc0ed80fb009207b46fd887b10de13740ce8e0b0abe158444388890cf2342c00981291102346405c85d31bf9346624c84ed08ca1d8c3b286970d321e4c36f862306c206b2685c629033a316609a89dd86e60dac23784711a321964191888a89bb011c0e4804b10f601240ce80f3003a277462c84dd064a21e418082ff1a511376314819d02c2342c09a8d8d071e046c1fd84dc9a1706740b0838908d211bc05d808b09bb0c2c26e887902d2221262cc87b10de06740f580bf0172004c1c4813493bb011c025887b01e61f2e099813b0663004c14ec389017507b615581bb02c2012c023804901f203ec0ed80c10036007414e833106da379c3e581ed10de21ec1728e0a83db005c007837b06ea0b9c17582e1134a345c0f68d0b1a1e316410747cb833a27741bd8375033a0b9c17587cb1352268c18d81391a2e267c1c48d1d1355345e0f8824498b30adc2a88d1486630a740ce81bb0096011c02480f901f6076c00d801d008a07241988c5910de21ec70688711a2e27d618f812913ea2202706cdf50376316443d8e0b90ea0c6c0ce813b1a330e2443e84f1035a3436370869b0ea60fba198c045003a006c0ed80fb0092011c02582ab053a0724198836b037637ec437887b1a1a067409981351c06088468c4d5b863e0e2443e8d1d89e2356a68cce0b1a3934360238045039206ec0248dfb10de0674686813508e237f2686c0451bf606740994331833a06ec0608d1918b221bc43d83311a1a345e68d8d170276382e1c4855f1c15346e00b81f28663316443d819d1c12) (ReplayFast.packedGroup 6 0xa2438986850d8a1bbc0a9814f0902030c68481f7058233f2131c34f026a1b5c1ad836f02f206d402380f90182006c00e80450f2233ec0f5835d06b21b2434f822104c615642af85730b5d1a7e060809286bb076c26e869f1ab6030c1ae4791826a03cc2388e048daf0d3c0994613829a2372256c33503b613742be831b034a1b7434b872906d20b54689435b869e05e40da804b008e03e40ed80c1003600741ad887b10ca030c0e081c3018a22f447b8133055a22bc0f58c1906ad0ab613d831f034a1b6c36e86a10d2e1ebc394825f04ca07fc2c985ad11b224143398dcb055a0da21adc34f02f206d4023801b003a0d6c09944a7885e11564d5852e86b703cc09a835b170a2e2467d821b853e0e1c680827b043633f416182b3086321dc06188b886b710c41ad8c1888630d5c700435d818a23021adc1eb1c010d5e0f58c171bc10d4e22a84570b9e136a1a7c0451bf508ae0f580b8840f003404884170832152c1d741cb817207cc67d4179818207741a781788363198c0cdc9f706d105ee111801882f30d740ee804b008e012406080450c260d4c1ab819b036222643de8891018e227421781cb02f205ec45680190836377402141b18336184c1ad835706a60d341b9836f066a0d740ee804b008e03e407d81db0182007402287230456072c0bc817b02fe081c48288eb117a236423188fd0ce618c428481b1086214bc24884a7120217e416886630f5e1a84393879106d2187c18985d31bfa22ba253c4ad094e23e40e488fa88631424339843111fe165c33283b98f5e1a843bf85bc840f10bc4568417083615cc00c89f9040e3162154c8cd1a4d08ae023835d0c260d5c00e81db01f20d346fb83530dae0d6c3e78673047a15f402589a703360dcc0ee80c10036072c0bc817f0552129425889330c2206bc25584a51bee34541dc81eb08aa348c34f8d251a4211fc11588c485530aa421983028e4707940f3822889f318446dd860f0b9a00641d2848a860704c41c742a9836214ba0cdc61306b60d5c1a9834d06e60cd41ae81dd036a012c023804901f2076c00d819b1132216c4558897112a22443398315018e069444e86db0dba10bc35086970e461ca41b482d10552229c18184b10c6218b429788a309f222a20cdc61306b60d4c1a6837306d60cd41ae81dd036a012c02380f903b6030400d8d111a3634640cd81ca9a330d6c1ab8353069a0cd468c4d1b90ca241447588d90ce60c540d286db0dba1a8434b87230e520da416882a912020c0c31486310c5a23f448185eb09f219620cdc19b0232346a68ec481056e238268dc4ab0269066e217852f0e0e04640cd4707885e0244383419b833613d409a4d1983b61b5c4d387cf1bee13743398315034a1b7434b872906d20b44689c5611226031c4644d1186ba0304688446388c62412688c1dd0eee072a4d5c3b9082d22b61d080188eef04640994711882e106c387c5730b611c1e1dd84168c27077406081d08c23184429986128dab022405c469f915a031c45945e18ce619dc492450f8d3e1dda281c22104bd118e339836287a707fc161436391b2234411e88ea86bb077406080451bf60d3e1b681d0866f003400a830d84be09942a6820e8577188412cc6990f29094e0d3851d0dba1e9c3b641c989c207220f6cdf1034907262828d10836b076c07d80f90092011c0dd81ed036a03040b0836d1bce072443782ed11120074172887505be21dc33b823d1be60dd4182423d866e0c32111c20104bd07261ba82cb02c20074002800300020b9c17582e105de24a44d289a3136604b44d785dd093206dc18c8311133e05cc1a486d513561a1427486c5055605420dbc67705361c7434b87290f260da415d861e836b088c0da836b0376011c022801d0036076c07d80f90092012c0b081ed04a6072442c81df026222041ae8871047a21f43878321036e222c28181b8836f03cc11e8045003a006c023804b03b603ec07c804902c206ec0f68253039221640da836b04460d7405e808b036e04c4440887d09d221c4002800300020d8c189832110f205cc445834f0daa223434286c502a2143c68888850c72136a11ec1bb008e011400e801b03b603ec07c8049009605840f682530392216443781b506d6088c1ae8871024a0cd40ef887b0f7603042808433037202b400c84630bc221fc1d089f903ea081c10089c507a608ac11e870708361a842c9871104b10f4e43c834f0866105c20d83d318b3157c2d845e1866a21ec0ed80c7138a0d441ac8877111a157c2b08887111216541688dc288c7011400e801b03b603ec07c8049008e012c0b081bb03da094c0e48859044604943dd81b506d6077c28081b9015a00641ae887110f60304189887906962714063887f074210cc1fa841686bb04c40b08355871e0d260ef8501016e06e2111c045003a006c0ed80fb01f20124023804b02c206ec0f68253039221ec0da8875171a2714063887f06e60dac42c81df01e6088c438831913e206e427f850111021c3c43e4223836a0dac0dd8047008a007400d81db01f603e4024804b02c207b412981c910b2077c111888106aa06e426f84fb0a02140c442887d1116316433a85e1069218bc32887a90f561a6434d87650ea6118c26283ea86ab06ec02381c9008a007400d81db01f603e4024804b02c207b412982231102))) (q (ReplayFast.packedGroup 6 0xbde27d84ff118e072446141b186d20aec395419b85aa19dc0d84151885e0e7c24782e9082e106c2a1867b0d021c3a09bc045003a03ec07c8047009605e40a7829103b621d409b824704f62e341e988771b66053c0ef8179008e03e40ed801d000a000c000867705aa08f40cd887901a20ca435b83870d1219f4363888b02a20c742ec8495036d066e16a867703be08f443c8329070e19ec33e8681111a222c44383410bf20c742ca819b0ccd04de0ed80f30332271443a89cf03be158444482d505ee124428f84a5095627bc44181371102222c08c85dd066606e415589f109d20c361a4887c85ef21d44e782e883630c4431881b085d310bc0ef852f09fe0ab6280838e852f10bc0ef84ff0a5d0a466ed812d071907de1a883d283db0d4c26b414f82f206d40258047009203e40ed801b029e0b2c0f681f7113226a44a582e705de07045128291148107de16582e505d60bb4468887b10ca0ab448041ed829e0dec1b682cb02f206d4023804901f2076c060801b003a01140fb829710de1ef442d80c303820314448889d056207b418d889305ba0ba444a825f04ca05342a685ad1142083c252839f091e003400784f8856319dc33c88a70ab6229214bc37f06fa0dec1b682cb03b603cc06084b305ce0b8417782f7052e070406282b1061a046419b81cb03290c36195830d03e233ea186c32b06fe0df41bd836d064e02ec006830c86570dec1b68d2e864f10bc1fd852e864b0dd41b683048563289c524829112990a5e49489a31366269418d8677034a1b7436f86970d321ca438f836905620a5a17bc1db05ee030c0e08a1d128e0a4451142f79252268c4d989a513420c6c33b833d03d90ab60e08291863619dc0f64253818e031443941f7829e0bac16f82e506f60db40bc81b5008e03cc060801b003a1ddc099813b001e004c00b8389017633ec6808291043a097a0a7c179036a012c023804901f6076c00d8045029e07dc44c89a9129637640e18491095e12d451d8a4109da19dc12941f7829e05e40da8047009203e407d81db01e6030400d801d008a376c43780c30382070c062889103ee227214fc34b070d0a762e3853c83ef376c42d886f03ee0a7408c81350712226c2788d0d034d0a763de8b85171233ec5c381f103de072c14f827911460e1c68084e706b20d2c1a881a71156225c44a86db0c620adc35087af0cc507de6ed82ad03ee0464044829d02690ab6217837106e60d4444a814d114212941cf852f082e11bc6c641f7885e376c42d87cb03ee225c18a81a50db61b7437086a10d2e1a6c3d787290eda1c341568013023602ec1fd83f309ae106445185930b4616b445288ab0cf218c433242ad9bb6216c3e581f7112e0c5409a829d05ee02bc1568471113619c433f8c3709e20da4453861b0a390bde120888e855b022c2178279065602bc1c384691136105c6168b4509e20e7c23b88a083ef0c94182414f82f206d4025804701f2076c060801b003a0d3c0a781f710f6030c0e081c3018a22f447b88650f8204643bb82f7055a0dac1b9835906960d4468d42ad855a382445742f784f6022400c81930696088a160c737073507de1a7814f023204d40bc82f7008a011c02582c103ee0244193834b032e0dcc1b884f509560dba193c19906e60dc4060846f094d07de08c813501820c9c0c9419983ee098a0cbc1990026065a0e5c42f0396129c29783d109560e3a17bc2c1029e0d3c0bc804b008e03cc060801b003a011408c813505ee0cc41ad8197026a13d425580c106ba2e3c5c5836f878214ba1aec27b0a050d6e13d801d00360c9412f82211c0d0d5e13d87230d92006410082288663046406081f704c60cc438381928663046409a80c10e0e0464193c32508e21b2415142f781120a72160c14f069e1dda10dc42f06e60dc427b83d108a907de06380c51389072e27a84f7071d054e1e88416829f0d3c0bc81b50096011c07c81db01e6006c00e81f7029e21ec06181c1117a054c094838c82a7005c00981cb040623440a9886484070d641a5835108c5054e18d81a50dba1a5c39483d311b20b346e48369120619e42c188fe829f086c147820303ee005c009800f069e05e40da8047009203cc00d811b1b9e3404682814f05220d64682856107860eec2458152852310c415982b719fa34242a8821084c721fc06188c084571ca41b4421b84060dcc1b8834f027612ac2378b9b036a006c10d834f1a022e1c00e8cfb0406011c02480f9095a091c1a88263044233f210dc34f027607dc0798330840707dc009834f02f206d402380f300360074101822b06ae02e467d8b85043508ae60c822b1711080e00d81b501e607dc009834f027612ac237838901762e145c48b9b036a006c07981f700260d3c09d801d002e072c13e8389017633fc08d8d0508ba08dc007804701f2030400280030522091c12f823104061bfc344875b088a11cc23f83b11a050a46079813b071202ec5c48b85070e0c3c0ed84dd0afa06946e384dd0636076c0798471071202ec5c28b89170e3404683838705220c9c1b48cff05ee37da0fbc34f02f206d4025804701f2076c00d801d06b60cd41b5837303ee21ec06188bd06b20d2c1a88d1b08c5098e1598db1018a23720fbc35b06e60dc41a781350956098c217846f0a5d054e3088d1d1a11053e0028001054a) (q (ReplayFast.packedGroup 6 0x236a021c37f03be13fc25581c317360cac17682df05ca234c46e8913121e19dc11e88ed024e0c940c180430031070e25584ff05be0dfc0ef814d173623720bdc0c105da0b7c172837b06ea0db416581db10ea21dc4448677047a37cc0bd8881093217740db831910e2066e12f821d05020912021c3a5008505ee060832b06f60db40938325030605ea0a8c2df026e0304129843104c6066c061814d117a23142528150833704dc129826305be10c417682e506fe0dd416581db10f621d44448677047a37cc0cd8881093217740db831910e20ba4252888303920aac44284e9030e0c320cdc25304c60666217837f03be13fc255852e826f0dfc1bd83750596076c06082e705d60b8417781370656066c06281c3144a28a45208677047a28bc0968a3b093217740db8319033228620e1c2ef05c20bac173837f096604b40fb832b06f60dd41658a49144e28ac52386770932177411e81b714620c640cc8a1a83370cac17782e105d60b9c1bd83750596268c4d289b30cee08f40968df3135e12642ee81b70632267c0ccc325035e345a09bc1371352030c50f4137826e12cc09681f6826f04dc06180c5144104de4d080c7135902f60a781790096011c02480f901f6076c07980c1003a011409b819b10de226406181c103860314448889d033202f4338867d0cfe37b4453813105ee227a05ec32d0f7a077c1588131113e07dc28f84a5114205340e4889511460d44092838704f202f40c28019041227e205ec1df03da06e41ed83d10179066644981990ce219f433f8ded1372229a0ccc893113210bc0ef82b10396227c0fb8491094a12c445088a7029a072416a85dd112a228c155835109d613a445481991135072e44c84ab039507de21781df055a14ba0e5c2971131066e0ef81db018237646ed812b025a12442928527096a12a44d48a251476290451e80c3018a177433b82d5029a072450f8a39055628a451f84eb09d20d445218a3703330ccc1e883870832096c1614137829e05e4025804701f2076c00e8045052204dc43d80c3038222f40cd8198836b0e9c021c2010085066e098838c833309ec0ef88d1040606641c386710cfa19fc48189b9120106661948333120619d40fb8362826f011400e801b01f603e4023804b02f2053c14881df036a076c0608137065a072c0e081c3018a066c248851f0a4e129425884ab033209ec198838706b20d2c1a882bb053e238449088ef12660cbc10d891c853f0d641a885e1066a086e10d83028333030c0ed80c103321efc46288c91186053433b84310392231c092830e833703140e181c103b6030414f827b0e46066c338867d0cfe04c4154833d1226245448682f789320bda154c1f70cfe19ec30882a911c22484499836e855319fc33d8521029a23a447281250bee0dac15442bb91be053448c419b84f61c8c19681df070e0d641a583510ac217840cd833d122e23b446e89130bf20b44098890d09320cbc48884fb0a5e10cc48384e90a3a0aec3b7419b865a077c13d838706b20d2c1a885610bc20cc4217819b02620cd4470891f124223bc48c891d093224cc1974335829a237c0e488e2853f070c06181db018206640a888c50262230c249829f0ce219f433f88cb11920bde2eb84eb0a3a343c232429f885e066c46381c90cee158446441cb865a076c06081cb053e147c25284b10956220c44488810cee0724442812506a6077c0dc81ed01160d5a14fc1f710ee1eec19a887f067a220c2b088890bf60bdc14f8882866b07dc43b83350ce219ec33f8681111a22244438511068217e42ca83b91b950cd60fb887704f60cb40ef8387066a0d641a5888d10f214442b088890bf204c44408499069e0cbc1ae8884865f19cc27086310a3a0cbc3314353830a0d5a154c32d03be0aa40dc434f8a2219cc219843710fa221c27485950a3a372c197c9f30ed5072e0ed80c103320cbc29384a5096212ac4418889110219dc0e481cb11090c3e187818507b607b20e5c1df03950cbe2178151110615844448677026222040e4888503360dcc385832f10e10c3e4568019040a010a17bc67b0c220dba14fc8890cee10bc0cd8885039204c4440419b83be0d7209bc045003a006c07d80f9008e012c0bc814f052206d40ed80c1026e07040e180c505ee066c2488527094a12c4255834f066207dc13d81df06a6238448f8919059a19dc2ee823d036e23bc187829e86a709ec0ef814d11ca237c33b82d506b617740e483870556238c274821b11b50cc648781f70c25066e13d872306a60cc42178561067a07dc0ef819b11c2247c33b823d11de0ca41a583870cf6184449085f906dd066e0a688e506b6066c33d88e90c2217dc1b7cc3b06d706bc5d9419b83be0e1c1ac834b11d2235c2fb819b11c60d7627d852e86b70b5433b830f06660da447387290bb21a5c38e829a866309ec0ef81f711ba0b341ad8561122619dc11e88ed06520e1c33e833112290d6e1ac834b122e1d54476435384f61c8c469833d069f23540a681f7119d0cf6217839f0916123c20d85cd0a86169c29e42f78186077c0ed80c1033222dc17b84910a3e149c25284b10956231446488c30cee0b542ee81c90556231c27488bf064f0f4425342f7885e030c0e081db01821584464867705aa054446282f7064e19f44658331863a120a193c1df0a5d) (ReplayFast.packedGroup 6 0xbae3c9862280cb14ac1c2838300ca0422174c6810cfe151c110856485c30b1416ec2b501a909d616e82750cfa1a042c8867f055a07ac2c485310ac90b7613a867d0cf61f7c33f8b0f16222a9417385d9055a07dc0f8822119d2323c33d838306e60984639825115090ab633e8681055a164213ac09504ea011417082dc85cf1a0433f867d0be214dc2c442e18cfe19ec587867d162217642eb8aa5161204c409789811216075c2798323035a128416d815d05bf1b743d386cc84eb19fc33d8b0f0cfa2c4416e85d904ea2a9216ec67d0d02164404a867b161a19c4295838306e616240fb856d0ade0b744c080b11092076c13b842b0b7e1e2434e86c301fa03041328419150a031c58342dd8cf619f458886710a420de41b981d709e60c8c32a87ad0d3a1b8c0d581610616136c570816916150aee34d878484eb19f43408591012a19ec3ef867f161e2c4458686710a560e141c185d7161204a4098812f1302242c0eb84f3064606b425082db0dba1a5c366878102ba0aec5228275009e16fc424841f0152041c58380d700310aee33d867d162219fc58785d716120dfc34085910262260419184f30ce2075c04a81ad0dc61a743d6865302521f7c2958385070604dc2c4856f0576022400c80bb059700f408342bb8c5219ec33e8b110a420de41b9830b09b62b843178b0a855b0e0c1bc8244852f1a0433f867d0bde14cc2b1424b815e006206ac0d50cf619fc56b86810cfa16241258499093a0a5c56542a984ee16fa125c24b0d0219f406a85890cf619fc56b8ad90ce2148415485d70bb22b2c54f812f02620fc41c488e912da2afc0ec84f306460ab434b86dd0f4a06a4329816109ae2b4c26384c9198d0ab633d868115aa109c33f8ad705b6076433885270d9a1d043c98159076a188424285f5091a2b42154c67b0cfe2b5c3408ad50cfa2b64338852b070a0e0c154896d03ae13cc191829b0caa0d9416c82db0f4a1eb451688e90d2e1a743c086e30b7e06b4213842b012a2afc418806702110aa6340867d01aa16242c5867b0cfe2b5c56a86710552188c3c987950f361a5c34c869d0f4a1e0c36982ad11d207640ae8045016a20c4158c277085616fa156c67d0cf62b64338812d02562b2c54f84eb05570c7432a42a985b60b54474812b153d0a6e19184f30c4619543c982918f4e1e92125c67b0cfe2b5c1258a2d05b210f433e8ad90ce20a442348aca816b14ac1c2838301690a5e1c48abe816b02d408442918bae1264275862308c2342c3c9424b8496094e2e48d64849719ec12986810cfa03542c5837f049637f454f424b8cf619fc56b8abf093a1a0456a84270cfa2b64338838306e6176416a86230ac6151c2a0879518e633a434c87830b7e092c1308a7484a71a0433e80d50b1619ec33f8ad715b21f541bf837906e60a5c2ac853d0b9e37f454f85d90522094a14bc5c90ab214f2140c7970f5105ee29886810cfe19f42b2856303d60e242c840d58cf619fc56b867d15b21f5433880d503d205ec54f81f30bb20c7416a857f05362b0438f84ef0d321ea432a417b81aa05ec2b685310cf619fc56b86810cfa2b641bc8373060e2aec14885d7159635241c4859103d615920bdc53702f103562b685370cf619fc56b867d15b219c41bc837302f6035454f85f10bb20c7416a8cf7191e0a042bf8ac109de19543d486990e3e0a6417e8253860e2aea0bdc5370cfe19f40bd829704a5035629b867f0cfa0dfc1bc80d50bde0a8a06ac56d0ade19f433d8ad90a420de41b98129025e04c4474896d01aa0c2c26d8abb15a60a7e0b4862f187d0a5e33d867f15ae19f456c837f06f217641518a9e81ab19ec33f8ad709420b6c0ec867d15b225b4279832302c206a436e86970d9a0574022876d0d022b543ea86710a560e141c1808900320a042bf8ac10176108c083851d01ae0354564851313b50a4667b8c8f05fa329a140c2810cfa1a041fe8590850319ec33f8ad70cfa2b64340838306f209142c585910a6214dc2b183890bde2b2c2eb825284fb16dc29885b484c714841c28379023206e2129cc8f175e19ec1c1837904a6314a12dc1a90dc61a743d6865484a7091411c8a56847b173c0cd421d80fe0f2a10dccc3080233ba101c1171af907de340867d0ad616220f6c4490397002c3ae877b0d15070e2a583b0836f046400c41b58f3a1a8a0cdc67d0cf619042688d5283331bdc0c5cda1073506161598d7083070474046801882f711c42f741798cfe19f415085f082a313ec0c281b8829f0d340c581ce826f09f40f5822881f703ec18b831312b103ee4a8832112f103e633b84950a0a147205ec67b0e21012e1b981ce8087012c023804901f203ec0ed80c1003a01140bc814f03be02f4165837f026e010c4378899018a22741588199113e07dc248851f094a12c445088a7029a072444a88a305ba224c2ee82ab09d20c9c44d4043826e076c06082e505be0bb40a8832b02f6031402188d911ee24040a6867711f60d8c0da83250303060c0c0801880870cac17682df05ca0dfc16580430386072c0f682bb11c2235448f84990bba06dc18c88b506f60dd41b6819a83db129419e41cb85da0b7c172837b06ea0db416588d311ba244c48684990bba06dc18c819b1165070e0ef8473029a0aec46e88cf11ca12642ee82ab0cee137c2748335064e)))) (q (q (ReplayFast.packedGroup 6 0xa04340867f0cf614ac293838306fe0dcc05a838b071a158c2b480e307e211a42a085470a86105409b848904c203e415482f7067a0d042cc8b0107262cba1a0c67b162e2a9c2ec8d8b19bd0cf633d8ce919b633b42ec847d15550bde5418a8f07262a4a154c3730706098433d8cbd1972319464085d904a229aa07cc6810cfe19ec59d8b0316422cc454d83930b3232e205ac0630d0219fc33e867b0a5614841c18373016a2cec3f28b2b071211a413a858903ee15b42b7841509aa2c8459b83c91966335c6638ccb098e101c2cc8c2b17ae2a6c08c808d04c200f400c40b580c61a0433d86710a56149c1c2838306fe02d407c827507fa0e240848b29164a213c21582770b7e1e0c34c879505ee0cf416d82a8867b19c429386210bea123a17bc67b0a4e0dfc25082a99bb2246a07cc2810d0219fc33e852b0a420e141c1837907ce16441c7858903ee11a4298856d0ade10542b284d506820cf434b878101f20bdc08482451bea0ba415485d9197a333c6478ce918e609442008d9e85531a0433d867110520aa455742f789de19ec3388527012a0fbc3a9869b0dc21eac15582cb09162aac098898e85970c8c0d640f98a561054340867b0ce20d9c5a38b49169616fc2008b1e816b018c14080b50d0219fc33e867b0ce214ac290838507060dcc17b838908d209d42c8858903ee13bc29885390ada15bc20a856509aa0d0419e86970eda1e041a481090152025412183ef05961d4c00c869b023204a43d581cd05562ab44e981d501f10d2624a86810cf619c41a4850d0a3a076c1b385bf10a50d2658d884d03b603e219ec34109de19ec33887510f4a0aac19e83ef07d202541e48df5154d0d06340867b0846107458f433d8d0219ec59a8aad084637d404a83ee85ef11cc340867d0cf619c42958521070a0e0c594838f07e20ff4084884f03b610ac13b85bf0f021e1434b869b0dba1dc407c8b2705ee135426b856d0c8605840c3898b09e60c8c0d442f78236115a05ac6810cfe19f433d86710a6614dc2b285890b160e2405a8b29109e10ac13b85bf0f021e0c34b86990f4a1e5419e82f716490cf633d86710a4e0dfc19e84890bea182c6fe80d515520b442ec861c867b19ec338837f089e2c9c6fe84e515520aae2ec82aa85ef19ec338837f092a37f455485d905aa188a07cc4e501f10a0603186810cfe19f433d86710a56149c290838507060c6423883f107fa2ca459585ef021217142e385c9109e122426a81db085609dc2df8b25164e1e14272869b0ee203e20e4cca718e60dfc1b98c0f05860bda0bfc6810cfe19f42f785370b15038e340867f0cfa158c298858a81af14ac1c2838301ae0412069c527070a0dfc1b98dd9006e074202fc05f00ba15a2031cd9b08ba19fc33d852b070a0e0c1fe838d067a034c0ec81db124a2154031810881a719fc33d833d0fca11741c68d9b07fa0fc4275852b0a4e0e141bf837901a6145c249849b1662249406c80e302c2123c2458dd90b9a017c0318459003221540bf815103220234509899b15fa105c19c832303522c8436d80c50d421b940e340e38cf60cf433f80d309262cc422e8d9b07e21484071817d9aa6136a071c0d90a4e123c24585cd08b1036e3d886e481b3149c08d848a81a719fc33d833d0fca1a0459d8d9b07fa0fc427586710a56149c29081c9069205f457e80e30a3a107c21583411642215420a841701b6034c2b580d90b62006450985490232046c13184d70912266c59b8b3102ca10fc61740e39b360fc419e81c908ba0e34140867f0cf61f94340852b0232038c59b817f1426144c5908415082e15ac046801901ca0d2e2a085b082ff0464293837f031a05fc00c813500be3762071c67f0cf61f9429585070a162c84509841701c6037c00c417d9b360fc419e81c906920ff4275867f0cf619c4290817d13360d2c28e828102c206a436f86e30d321a743b287ad08be194c21e8629097e135459b428189d619fc33d86710a420d3459b84d709b610f4314845f0ca60a043b2434d8cfe19ec1c283730a160734509434b8cfe19ec3f28681167619f4295852106f20dcc20f842b06822c8442a8415082e036c2b580d30b620064299811902360c2426b864082fb19fc33d87e50ce214841c283790372061c0be8181166e284c1a0850b0a390d26275867f0cf619c429385210eda1a5c3b187a508be194c21e862909aa2cdc21f848b1661072633f867b0fca13ac338852706f20c8c18b832113362bf45338349030e05f40c08b371426142c1a0851d03921db459886970ec6117c21e848a868319ec33f8681167614ac20f842b1642215406b8416867b13ac33885d7093211943b187650d2e1a643c987a90caa0d8431143358f3e1e32199c089009507c63798d63051104b60f281f0825719fc33e812d025617ca198c5fb165d0cbe33f867d0cf62cfc2fd8b32865b147431182590edd0cae008800f054204cc02e81f086530e0c1bf837906e600e46fc4327995635b463b43258d0219fc2b442978a621622092c67f0cfa049c09285f284e31a0433f867d052e158c0988270863311c41c742cb8a560e141c1837f00b20b2c114430f86fe0de4701430d878a0e2a181c6810cfe151c112856485ef0acc06a42718a6617c2120c271064209042df8dbf0e110bbe1b4872b0d321e5431142ed8ce2) (q (ReplayFast.packedGroup 6 0x4be33d86810f4a19f459e832309e619fc59d86710bae1952092c67b0d0214ac1c1838500be042442980b30d2e1d4436e867d167a0c8c27981d70a420e2413a809f084a06ac1f581611aa60f1c5db84db050102ce33d868103ae19fc59d86cd0166248c25082db02b102ce33d868101662abc3c9867f167619f41bf8373015e04bc6078b290932049416880d5058e17142f7412586fe02bc60783730cf619fc3408b3b0ce2187c2fa82c701aa094c19840b38cfa19ec3408b3d0cfe2cec2ec80b309322ca42388c0e816719ec340867f16760b5433e8b3d0bb20bb202fc67d0cf61a0459e867f1676025402f892303b2128416d831d06b20c7433e867b0d022cf433f8b3b067a2abc2ec80b30fc6019c00c8125181d0c7633e867b0d022cf433f8b3b067a2abc2ec83491422017c49182db09420254338837f06e6051406a82c70bea187c3c986970dba0d8c4cc81af06390d8e0ec84f305950c7633d867f0d022cec02f892305b61284338867d167a0cf455785d9069228440a280d506fe0dcc16385f50c3e1e4c34b87a50e3a0c7405987e306f20a640338019024a049c61b8b2909d6194431482ff06810d863c386fa867b0dfc1b0833d06f20ba41514361854219ec34083491422017c491867f0cfa0dfc1b9830f04a617bc2e282c701aa0514198c67b0cfe1a0459d852718261234198435d811200621adc7970d9d0d2619980b30cf61a043f1801902320d221acc99909e60b2c16f815886ab1cac1b44333870a021c1994349870a0dcc0e6434186122be2175c69705d50cf6059867b0d02017c49187e3067a0d041aa80190d0219ec1c2837f06e604641a4435786fe0de415143558cfa19ec3408b3d0a420de41b980870112022c6a9830b09b62fa457c834f8c5e2cd21a0c33d0cf61a0402f8923070a0dfc1b980c103a20d0219ec34f06790d4e1df806a869f2fcc340867b17ee0d3c5dd8353153234dc209827c86a72fcc5fb834f177619ec340838306e60984209854b06990d3e340867b07060dcc060824f04be2a6219ec33d06e60e0c130824717e62ffc340867b0a82367c1ff834d8ad616ba19ecbf30cf61a0454c8d370a82016e2b585b080b319fc340852b070a0e0c083805b00b215a2190c6810cf614ac05e827c84db1a0433f8d9c842f0e0c1b982228383003c00686810cf61f8c33f838506e600fc0e88a110a8a0cf42b18b2f115a051c58f80c5177502de139804f0cf619fc3408b3b05b612840ec86710d9e1be43ca815b016e085c31081f50bea048205bc00f001a1a0433d87e3070a0dcc456803f163e2d540e880c5142102d62a08564816719ec340867d167a0de40598323063a0c844cc8aaf14ca06bc0988354816719ec33f86811676017c49182db0942025433e8b3d0ce20e1405a851909e613ac2778999165209d40d78131016e02cc5578a6510a61764137826d009628440e0862284e307640ae81010d9e1e5c35f41c183b21e543cd86990d3a1afc39586d301fa0da40e0815884db19f433d8681167a19fc59d8131155e1764491803707122c04138805116f102d633d867f0d022cec02f892305b6128433880b5007e00f41a686210c4617d42e9812104d90d3633d867f0d022cec02f892305b612840ec80950cfa2cf41c2837f06e61e4c3cd86970d3a1b7436982cb02b226640d78349839a0d065088145058603520fbcb2902622aba090c6810cf6149c1bf8373091e0b24597814901a902d633d868100be248c293838506e6074450881210682051c597833d091e17d433d867f0d022cec02f892305b612840ec80950cfa2cf433880b500c601140fb8b28868319ec33f86811676017c49182db0942076404a867d167a19c42908c0302b209b436685d30d2e1b743d282cb0ca2266431481af09b62fb4140c4c9166904861fa812083ef057414086cd0bb207da19ec6810cf614ac1c28383074e00ec1d28b1f020e2c044298051018a2d52090c67b0d020dcc1c281d11422003402f89230cfe0c641368147165e0cf41ef83e1024214c41d28562867b003429583a70242106c2b983e284db19ec33f86811676017c49182db0942076404a867d167a303c0ac85d70bb21b3459481f7955e1a5c09886dd05962662090c67b0d020dcc1c281d1142219f459e867f1676149c245844b099e2ca42eb8c3717c206ec60740af8cfa19ec3408b3d0cfe2cec2eb85d9165204bc55740ad84aa31ba02fc38306fe0de41b9805f1bf1019e33e86810159017e04a86810cf61f8c33f8067015e017c00c40af870a19f433d8681167a19fc59d86710a420dcc08c811b0246048408f81cd16522abc2f98999142213ac2eb831d169a0b2c61b86e302ce1a7459a87ad09b218a43284067870a19f433d868106e6021c0e88a1100ce2664056c0ad01561642033c1d50112025433e867b0d022cf433f8b3b0ce20de4279832305961b7434b8729015e29940338a4b05b209b41b4833f067203546f28af880cf19ec340806700c22c04429826f067902be33e867b0d022cf427981d5012a0b2c36e86970d7a021c022838306e602a4057885304ea1094080826b153207dc132433d8d0219ec21481d70d7a149c1bf8101008a01446ec892285ef32f460786810cf6149c66f848b055311fc597428185b6187c0ae879b026f1dd436940f998ca32041288cb8816b) (ReplayFast.packedGroup 6 0x1a04057899906f2017c1c18131054209140bf40d38cf61a042958383070a017c0848853016e2de407a8be10cf61a041c2805f016e14841bc80af133206e404682630fc6006401e81c8816f19ec34080af133219f459e867f1676175c2ec81f6815f017c33e867b0d022cf433f8b3b0a560e141c1837f06f20dcc05b81091bf2214c49180af04ea027c5a8804f14960c645d785d9155e37d42c840af8cf619fc3408b3b07060dcc1bc837f016e37e449182db094214ac1c2805f0212214c33e8b3d064613cc06985d7165202bc1c48b010167014405940d38cf619fc3408b3b07060dcc1bc837f016e37e449182db094219f459e8671053502de33d8681008a02dc59480d7124619f459e84f3064602bc33f8b3b0942034a059c1d70165035e057867d0cf61a0459e832309e6075c3388124815f02bc340867b0a420e141b98161039a28440b38b3508d2135a05bc0af0cfa19ec3408b3d064613cc33f8b3b0ce214841c283730bae126405b8161039a28440b38b3509b6135c314843d0ca21ea434c8122816f19ec33f8681167619f459e85d7064613cc0eb867104b502be05b8119015d034e0eb82db0167057416f81a8815f19ec33f8681167602bc59484990cfa2cf42eb80d3016e02440b0832309e6075c0ce87e30ce206a400c81350dba017434b8a4b0f260b6431140af81a602dc340867b02422cd4267809101660464340867b0fc6149c1c28373003200dc01d81d1091628445978147124602bc23882f681a71a0433d8121166a02cc3f1838306fe0de41b98df91246034c0c48a11028a051c06a8b2f058e035c305856f0a79034e340867b016e05840978b2901a619fc59d838306e60de41bf8df912460b6c2508121166a133c269867d167a0c8c27981d70ce206a436e86970f26188c31085d30bea1742097c67b0cfe1a0459d838306e60de41bf8df912460b6c250867d167a19c42eb82eb025d034e33d868107060dcc1bc837f016637e4491852b070a017c0848853016e048459a84cf01221f8c293801905520aac0278a4b0382156424580d3165e051c50842ab8cf61a042958383070a017c084885316a2027c1c48274855319ec340838306e60de41bf8df9124614ac1c2805f0212214c2938b0100a207045b8848b05522da2142c2450b15048625b828481a70dcc1c281d10d0219fc33d852701a600fc01e8923091618340904285816e0244140c56f03170fc41f140d786fe0dcc1618551058d02de1e386810cf602dc59a867b0d020dcc1c281cd1422142c0b3867d167a0c8c27981d706f206a436d86a10ece132c314862f068102de33e867b0d022cf419184f303ae19c405b80d712460496057825a81af02dc33d868106e602cc1c281cd142219f459e867f1676149c2908147028a2cbc06a80d7024a2ca422584d9091a15d43058642824b0b6c250832309e6075c338837f06e6175c0d486dd05020b1a06bc0b30cf61a041b98385039a28440a28147027a19fc59d84a1016e12dc33e8b3d064613cc0eb82f101ae049459485d703521b7c61186991afa048e3b28460816f19ec3408373070a0734508837902ca2be405b8b29031618a418540b78cf61a041b980b3070a0734508816515f2035c0928923037602bc05b808f07ae0c645f040b7824619ec3408373070a0734508816515f2035c3f180b70031049633d868106e602cc1c281cd14221f8c2938147028a2cbc06a844b024a1232091c67b0d020dcc0598385039a28440b28af90cfa2cf419184f30cfe2cec338852706f20c2431484cd03162ca40948123155e248c2ec82d50942051c3288b2f0f4a1234140c6970bea1e4c30f418b8cfa19ec3408b3d064613cc33f8b3b0ce2175c24c86510f52058e34c876508c9035e1bc83730aea0c2a05bc67b0d020dcc0598385039a28440dd805f07060dfc1bc8163016e09d41f080d710a6027c5c08037007a37e45a882290502248a05bc3c70d0219ec1e880b7163d058e05981bb033a149c1bf818b02c63764057832b17c1058e01086810cf602cc08681630a560e0c1c2805f020a214c0dd8b810136002c345868d0e2e003c0b2819d124604cc0a2828f050a2f3a0c5c6810cf61f8c1c1837f06f20dcc01b803f007a37e44918147028a048459780d5024b150c305853c816f008433d868106e602cc1c281cd1422058c08681bd0376017c295838306fe0de409287a30f4a1ea435086970d321d5c3b6818b006e00f40848df90452214c4918a4b016e0c920c5c67d0cf61a0459e84f303ae017c33f8b3b0ce214ac1c28383020a2e045e18853003e1084005851d08121a4c24a849d0315049633e867b0d022cf419184f30cfe2cec338837f06f20aac32a89f5155d02ce33e867b0d022cf427980b30d2e0494338867f16761e941558aaf064619542e98356824b02cc34b87a50dba19f433d8681167a0c8c27986710ca604942c4856f0c5219f433d8681167a0c8c27981d70a420de41b981a9060e058457c84db069d0496340867b0cfa2cf433f8b3b064602cc34b87a509e619c432a85d716520e2409282270649049605986970dba19f433d8681167a13cc0eb805f0cfe2cec29583850706042442982ed0bb22abc165809d14ca07ac192867b0d0202cc34b812f024a2ca2176c6810cf602cc34b87a50cfa2cf419184f30ce21952140c04f1495))) (q (ReplayFast.packedGroup 6 0x307c340867d0a6216241f88c850a82322c1c1837303ea354c1308c970616136c26481ad035f19742a18c92835b023433d805f016e04842cc80df163506061c1837f06f20dcc0458087033209942a38543030106961fe8588833314c4295817d0a96105a0c0cde91926322c33d852b0116021c0448c8508322f2c6d68d53080a2a3c32e8c9682fb1a0433d838306e609f42d7854d04bd057e13f810482b729cc6ab8a9082a70ad417e81fd1a7608ba09cc42d02a504be21984f70a5d04ae33c85bc823f17b427e865882130c8c32940e38b96150c6ff40d983b6027c27881ac8153075c18f809d0359019e2e4811b08d61162022c67b0cfa14840228067011a0de41c280870372267429583830cfe1a04054810910ae017c0eb80c10ce20ac43c487750d8603f404e8a69013e2c4400980d901c615941c48df50271038e02f867b0cfa14ac1c18385008a019c04383790a4219fc340808f0152042442b842b04ee02340dc899d03ae017459f83730a8e15042ac8261082a293454e8b2305b216645d58c3318de322c0cf824d1b8503660228067011e017433e867b0d0219fc295852707060dcc582838d0ac611a42a185470a821224130841516662a74591839301f102a61e285690ac6089c298828480cf19f433d87e700ce02a400c40b5833207ea054c67b0cfa0e141bf80450a4e00dc0af8927007a017433f8b3f06e60b0c56c80a902922ccc245848f0a8635d2054c4a105b60764338815917f62fcc36982b50eea1e6c310406780ba19f433d838506f20dcc08d811901b2073450a825b0556172c184812515fd0166095812e808b011402c83bb008901761dd80598d0219fc2a28562808b1a0433f805d00ce151c02280590ac501161c183730cf619f42958385008a041c42b841b04ca060202cc6810cf619f42958383070a0114083885700ba19fc03385470aca016402f842b04ee2cfc33885270b260c842de81ff0f0a2b643c382d1055a1e641c48b2d093218842fa848f065d019e33d867d0a560e0c1c28045020e215c340867f06fe02a411480b480bb19ec33e852b07060e14022810710ae0dcc17480a90a82097c190405980b219f433d87e7070a0dcc02e80671429017602e852b07060e140228107017a19f433d805d133a025402f852b07060e14022810710ae10ac13b8521082e2c8c0d2816102ce05f459c40bd87e6022c05d4067839e0ccc0db405d80b219f433d87e700ce006408f89270cf619f42958383070a01140838857012a017c13b842b0cfe2cfc25082db04e2013c5268373035e073c50a812701b2046c02e8d8d04b618440ff8417030101161e28044815314ac1c18373041101862678488808b19ec33e804500b21f9c340867f0ad20894054806b00c20062054c67d0cf60dcc1c281d100ba2852030c52b07060e1408280a901c5011633e867b06e60e140e88a1503aa017c5828427008a1a0433f86710ad20894030885704ee02f407f86c30eea1e2415840bd8cfa19ec1c183730186097c54e405d8cfe19ec1bf837302360364161861104b5016633e867b06e60e1410081d1142a075401c803b008a017c33f80bd160a109c34086710a560e0c02c856910ae017413b892702b616f42c982098836099c0c0415b8cfa19ec33f8b3f05b6127402f84270ce2149c3c287890f0e1dd43cc86d10e8618840ad83b70bea121416542018cfa19ec05e8b05070a14ac293838306fe0dcc0838857040201040af81d1124e28540288b55018609b41338a9c840319ec33e852b07060e140838857017a1a0433f83730ad209b420d81810402099a0c0c67d0cf62c8c02f8a9d0b32082205ec6810a5606041d082d50a8202f4340867f07060dcc1118564841319f433d8b230d022a7413e80c717b9060633e867b16460bac0c0820910ae1a041c2852706fe0dcc0af81d1124e28540628b5517ba013c13e821714990bae0c0805f083e19ec33e820910ae09dc0ed8671070a0dcc02281d1142a03142de80ff0f120b7e3ba86c284130e1429583831abd0606007800d0cfa19ec3f3805f0cfe149c1c183730b26166454e82670652082401c8041124e2b6427c818085ab14ac1d0841a81fb09dc21580fc8597123c59942ab8cfe19ec2a1860c8303123c0c042a988e20a7e1e2838c84eb1714131c5430a7906960ed80c50a2603f435d86c10f621e1c37286e1038e0d7c0d2425b8cfa19ec33f8b3f0a4e0dfc1b9848d058e2ccc06a85fb029a304a0c0c67d0cf60cbc0c08b3283ef07940db41c98f5a07063ba86e2833b171429e41818292304a090c121132e25ec0b78942824304844f6816715e905462a2853c824b04940a882ff060231f20a8cc9705f632ba098c16f187d04be33e867b01ad04ae33e867b0a42136c26b856d0b9e190a092cc1f187e0bf461141239b8216fa090c16902ca283a069c56f1afd02de33d89630cfa19ec54e8a97053e2a02057c169187d018e1dd838c80bf1a0433d852b0a420e141c183790fc6017c057899904c606e406980b70256018c01d8019011a04141a940638cf61a0405b867d167a11c40318b28816f034c05b812100720722090c37900be14841c2867b0d0202bc4cc80b70372098c3f1867d167a00640c0815115f22cd43178cf701af15b432240d3816e017c06b80d3175d035e33e867f01ae11c42f940d78cf6) (q (ReplayFast.packedGroup 6 0xb1467c815b0912133c0bc41ad99de150c1bf8373058a33b4293848f03590626207803f07ca03c40c48018829f151c2a1838306e615041308379061606041e3837f058a04942a2827104920b2c0c6814f18de0b66630865d01aa0adc5f942d5873a002c39b879f0d050b2e29886810cfa19ec5408a7f0c56360c53c414f86e60dfc16285310d0219f40c6825119460ad46c1814e84930dcc1bf82c50cf60b040c6824918de197410b8ae885831a0433f867b14ee2a0453e8a7b14da17e42ca8cec84930dcc1bf82c50d0219c40c682510492328c15a80d5156e2ac432f841f0b7a36d4205427198f2330c129803504e10ab63cf82c084ff0c9c15a82bd17f509c661f8cf9195e044c15a8d70830306042a085470a861514138427d99260e0c1b9837f06f237a41708dea84e3324c1c1837306fe0de46f48c8b190a14ac2938c81082a10045fb848f05920af42428ac2830306042a385430a82332c634825107060dcc1308cd30a8a09b6293837f06e6123c164815a8303150c0c0425b810a19f433d8a8f151a18b43158daa84a733bc1288c788303151c0c041b9890a0adc561415b8cfe19ec0ad41ad9972302c651848505fa0adc5594199962e165c58941818a8219fc33d852b0a4e0e0c1bf837304c206042a28415091e0b240cc81ad02b7056c0dc85f90bee29c20dcc67b0cfe056c06a85fb152506b61bf8373059235dc1938a6e83330dfc1b982c90a4e123c0c680f90cf60de41b983070332094410b865d18c20bf4574419998de328c60582b505fa121455941918f3e1de20c6cced04a231da0c0c67f0cf614ac6778c7919f209442a284151986086c01a8a8b151e17e42fb817d9b4607f20bcc5330a4e0474247845a829f19f406a8131956a18ac55c40458c6218bc0224105815e2c6c3168b1881bb085c33d8b1d0c5a2c6a057c67d0cf62b94574862b15cd017e0428d5080b301640d68d5280b3016413e817d00be024466580dd04aa335c060818107060e142958089020a0dcc132867b015e150c669865d151e209405b80c5029e272a05bc67b008a2a5c3178a80815f024466b80c107060e142958089020a1a0433e8521032213540c68253199e02bc0558a8d0c5a29da057c67f0cf601142ea8a9a80bf14c4340867d00be162a055c595104603144e4409394a61654528405f81ba030429886810cfa017c12d818080bf06641bc837306160e1406e80c100960e0c0be826500b219f4290805f011606e404980b7015e02ac0bc8a8d151204c453b40af8cfa33bc1008270815702dc34080af0b2a2a52049c17d01ba09b402c405f86f20dcc185838301ba03040be826504fa016466580930156017a0ccc5310d0219f429084db07ae16220bec0dd018214c4340867d0332096c0be427d8a621a0433e858b01ba03041e3819900b201c429886810cfa08dc2c483e704fe09f410e427f81ba03041e38199080a100c2a28cb884fb1d343b48703046209b612a824f0a8e31ba0d7c38301820dcc13283c70a420de418584db035e09b453b8ae504aa0822136c3c70a42136c1c280c10096101410489e5019629e20d7c3c70a42136c1c280c1009619f433d820104aa10140bc8a8f151a2a24098c62d02610376136808d1aa6037206fc55308290376136808f010e14ac2908379011a03740d78c2b070a06e406f867b06e60c2c26d8cd70242150466584150cba153c669426d81ba06bc29886810cfa2f5c12dc3d50b1106be29583c70a8235aa0c0c52b0332106206ec5310d0219f40c0825b0b16023c046823704da354c0478ccb011a30ac2908379070a021c0dc80590cf60e0c1b9830b09b6335c02f826101ba06ba02fcc2b19ae0c0429084db0cfa017c32e8cd30aa231a4128827194f218ac53f405f8cf6017c05b859915d109b602c86810cf615342a4854b04fa31a46698cb3048e354c01a8cd702a6327212dc1810a6205f45ee8bd701222efc1c2804b0a420de404581b90a6614c4340867d0cf60dcc2c483d70c822fa418581210cba150c5f241818a621a0433e81810b15088e315863115bd074652d862d14c506060e880891aa607440438089177e15041e380590a420de41b9830b09b62fa40c0830109922b920e8c541046e016403885330a621a0433e867b0b120f9c0e882230c86190417884b7049b146c1194223870615041b982230a8e0982111c521011a0de41b9830b070a06e4340867d0a6216241f38541046e016403882230e9a1da438181250465088e1e3852109b60f341e58209015f02bc10bc59b0b32017a057c681016e165453d89610c6202ba104cc33099233ba100cc33060233ba0e8c07117ba07441e584010a8a2f4a0e8c05900e21d343b48703046236b42a38bc6839f207c42280cb100d06be09085510cba334a0c0c67b07060dcc5ee8bbf17d210042648bd30aa6153c1338be50cba017c2cc8a9682f31a0433d8a051406165c4e340598a6614c4340867d0a560e0c1bc81810b12162c1f88245190a150464580591796024c20c8405035a325c0d78179191d06be0d7867f0cf601142ea8b20835b14cc298867d0cf6190c0c8864080b31a0433e85310b120fc4642854119160de42958373011a06b462e85530aa2320420a8c930802073c1828058839f307c642867b0a42325c26d84c90cba2c6a0d6c52106f20e140c0808d0372) (ReplayFast.packedGroup 6 0xa320bac10506d205d225fc54b075912d65d38ba5070d12ce6178c2d070d12c60f282b8895f369c11844ad856a0a22255c28f025912762a3849c84b309640eb44a9806207ea253c08d03ed1276110820c87bf1174223431d822e021418e87030e320f7a24cc3e7071d118e231874e892b0ecc1c64493848e08d2248cd630209120e086800a85c70b8c1a44325864a0a2a23bc3bb071511d61d9838a88b7173c22d446b80520e6a0d9c19503be06cc29743d7898a0f5a064c0c90e05118e34a823088c315146c7439588020e5222fc9dd02a9116615a832688ab0e9c1ab4441896e0f3a0fec24f005a07f221fcd3d046110de01a839a886711c41c6443185221e02213c4450766108622e838c883f093c118441d871e1174220431d9b0e353c26281150639102e01784031a960f2a204c6910e320a221fdc6350a790fce07a80a687df00cc1cd43af898a0eb41d783ff08e60f5e1e78dd707ad0fae26283d71bae0f321b3c02301ea006c1658367014d0fa617d833087bf0bec1458233051e08dc0f943d587fe0f2a156c2ad03a90ef601783d480770ef401d806a87af131469943d588060e721b1c12b05760d8a055c59b01550a6e33a829a84fb164c13e42418cea0902103c08d040d0cde0468336821319d408441d78cee188a0d5c1d7035506a60eb81a8834f075c0d343d38ce6198a1dfc6730cc9076e33a864e8203076c08041d98cf216fa0aec1d902b9055e0ec815682b307640ac43b98cea19521dbc6750c990ed633a8652874f1dd4376400b8e4a002a1d2c7250e350e8639286ac87271da435943858ed21aaa1bdc7870ea50dd63c3870c86df1e5c3b2436d8f2e1c821b5c7a70ea10da63bd86d886cf1e3c35843658f3e1a921b1c7710a390d7e3b7851c86b31db428e43578e5e0da21a9c72d06d1002e349800a83ab1a0c00541c583aa07120e3c1d5038d03fe0ed80fe823f19f408f415f83c6057a07ec1db01f90ac633c82b085cb0b946fe410783c6041a0e6c1dd039908360f3820c841f079c107421183ce0842105c1e704150d3e33d866e869319fc31341ef83ca07ba0f9c1e503e50d0633d866c867b19ec33543338cfa1962198c28d064a08ca197c3690a3a143c398432b8e4e0da2194c3690e661cc2193c28d046a0c966f187168643152c209803f07610c761e6844707ce366a18cc52b083633b45ee824900c10bde0ad8c6e85db0184679853f18a90bae2ea8c72816b00d405a42e1822e111216ec2a5180e0a3216cc04b0d0219fc6378ca319b6332c01a811709860b6423984490eb21e7c39b8d4085b3045c02586810cfe19ec30686110b8a0a942b28ce9042607ec37a86ef0ed21e7c3af8713088e178c14442d1885614743b887870f0a0ac2160c3f107c1053e669847d198d0186030867f0cf6053a157c02f1a9909fe5f28485177509f6124840117ad066e4f18ae3018a20e2082c68b001502be05780450cfa19ec082415b99460ad467640dd808a0372092c04b1b3d03263b486b8809715142a3804a80b3324c67682550191012e02c804a81ab2764062882e80c319fc33d80611aaa0352030c5f70bfa2b1a02cc15b0a6614c40cd404b80c21504056852b0182106c1c1837304be056c02c85310cfa19ec1bf8379060e012c1578249151e2a3453b862d0a8609fc67c404b86f20dcc18380610a8202b429580c108360e0c12f86810cfe19ec0928a7714f629f4540804b0b2a17e416040c999a633e412d8c9280970184056827d005a07f4377879f0dfa012c661840719dd012e168837906e60c2c1c280c1009603241008301080e309a168cc81080e322a064c0ad07060dcc060825f0d0219ec53d8a8113861654064823519150b2e343800a858315046ac427f858a09fa157c4cf07c90a9e623853f197909fe537867f0cf62a3c2fc8a8a82b715142a3815a829f053c58b425384a633b20c3c0c70196202a0adc54300c2030433f867b0ce214ac293838306fe0dcc24482c50a82106c13380ad02b6330463b8cab19c633b42038a8714de2a3c545847508f20a9c15781870c4218a43ca86630f2e1ed213ecc65080e31ba124c26d049232e20c3c67d00c2324c1278a8d0cfe2a2c33d8a8f0ce20de41b98cf90c5a18ac53b8da915120c2c0c386fd12be1e7c3778d790baa0b4414d40ad815a093c12b8c8a815b02b462e42719a8a1bf2136c405080e32ca129ccb908fa336a124c403199508f608e84d4835b175465e41999ac20f3a0c6c1fd0313002c34786f482fb00d40be418199da121460541798d0219ec0cc8a8680c3150c2a38060829f2b0c2fc8b14816f11fc01982d480c301842a285310cf614cc33e86430c8212dc2a0814f07060dcc13086810a560dfc1bc82c5060a134c20a80b701aa2b141368a6f1aee334a0a7c2f118de33b411e8cdb19460ad46c88202816f09fc5f98327056e3182030c54100c2150c2a38c8b192e324c32e827c80c3053c2a0818100b214d4298838306fe0dcc03085530a9e098416280b703120dcc1bf82c517ba2f1c5f28bcf0cba0b7205bc54f0aa60164298852717d2094c67c840f02b60f94267848c80c3151c2a181810a82053c1bc8373060e0e0c1308179035a0dfc162818d00c232ac17e82cb05810186293865d02b6018405b418d86e60dfc1628541031a094416c417984a6150c293837f06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5f6022852e82f701141c34179805e0e620adc4b707fe0f92058c0b11419054e0b38978829f29fc540862b14f104fe49c814510d50496497814710c103e64bf89ff02ca2b72072c11d09a2065206ec92b137e05a44db40d3818a030c07540d1806a054a064c485057a02d2058caf302ca265202ecd85088d016e03e80ce80af0324068404b93c627540a48878808b0114123804b0d0219fc33e838306f20dcc02e8563078a069402b858b0b1208dc1fe824505d2098412f80f901ca0ffc07080190216016c0588c8116d22e7c632808509ea006c0138da681630e0c1bf837906e604946f48b9316be021427a801b0052369a02dc045070601741b983790d0219f402b858b0b120ff412282e904c203e41ff80d3048e31a40928cb280af02c4069804507060dcc2b5826105d2016c022838300ba0dcc2b5826105d202c406e82a70802015c62740dd8cfe012c33d85370d021594022838300ba0dcc2b5826103fe183c17480d30a56105405882ed0cfe012c33d860f0a4e123a058c681009619fc2b18565016203740f58df507fa0c3c1c74127810a36aa083c3ff02f9040e08b8d8881d7021407540f980961a0433d834c81e7084c25540f18ad614f2075c4630795037633f867d05ce0e242f940b18d0219f42c8838902fd02be1488358815b0a8c14a8aa2812702141e5404580ba0112032c07307e50186039836680b735a4625405980ee0cc2022c05b00961a0433f80d30ac615941d98213008a32e402c8c6f00c20194142853d01260bdc0c080b48127172c2e682d919dd019602c83830cfe1a04025856506fe158c0698061078a08a4022805b17562dd400d8c6f1996322c0428213076619ec29b856d00ca07cc0bd8093054a183c0ad4093997200d405a81fb08e61bd4155869108ae094a032ccef197231bc6458213046e00d465182fd04661bf46a28d39073607ec23982ab02b50186022805b01a632e402c8c6f00ca2f7433f868100961594295841502060182032c2490159016602d80d3008a332c645867f0d02012c2b285630a56105433e852107060de41b982e9189e01641248bdd007a024c5d58065048a08e4075858b011a15b4104820109b60c2c52d4093808a016c069805904922f7417483030a5610541fe80b1071d016602d804505d2313c18180d3199619fc340804b0aca158c29584150cfa0e0c1bc8059048a0ff42c4838f0a6e02c408380930ada03c40574093809619fc33d8527040a183c247831880b31a0433e8591071205fc02bc53f19d10116340804b0cfe158c1d980d30a56016c20a867d07060de40798059078a011417482450b22024c1f3838902fe0374200805681bb32046238239173d015e02b808507961d1c6a2839900522d4411c8b5c80af310429f8c8e808b1a04025867f0ac6034c02c83c501e6159410983b30a56016c20a804501f2049c06e803504a20e645b18b970e6a1cfc00d8079036a3694005805703f604fc5fb40dd8d0219f41c1837f06f20dcc6f48b9316be0214014801b07321cd439c81b51a861d2402a83cb079e0f9c05084b70b1208cc2b680dd18f1049e07c805b0d02012c33f85630766159410980f300b2034c1e28045050a14ac20a867d07060dfc1bc8373151a2a2c0928de904b631e42b6829d05d503e602d8681009619fc2b183b30aca084c079805901a60f1402282850a56105433e80f9024e2a34545856d053a06b2022c6810cfa085c2008c8118ca2da45cf8085004e006c0fc86f50de20e146a78d4300aa13d411a82370142162c1e6856d008a086a056c0ad0249049e64080f904b6330a02cc67f0d02012c2b2856300b20f14030c6810cfa0e0c1bf822907fa090c2c8405981e619fc340804b0aca14ac02d80d3082a19f41c1830305d20ff42c4838f0a6e15b4058810700b232045e98cc304da095412d40598a561054025867f0cf6149c20080af01e20814307848f02f2018402c827e81e3079c078835c815f0de41b984eb061602bc64b81af17d103c60098127017502c6340867d07fa1644293837f06e600f40438d5d01e202c41878dd90eee0732079c67f0d02012c2b282130ac60ecc295805b01a610541c18379196632140a78c4b09ee09140c1821704aa09445eb8c69020600f46ae8b6d01e600a400e805507320e8439f418386f2034c0a7838309ee091411b8c4b190a32cc33f8681009615941098563076614ac02d84150cfa13e4634830316da0ff4014801d0b1215b466b818317ae09f403e839904e208c20c1c1e700960dcc01e80871aba084407880f300aa32740e686a905fa060c6b182dc89f319fc340804b0aca0e0c1bf81f5024a08a4081827c89ef034c0a78c4b190a1a04295805b082a19f42c8809304720ff45d140938d0219ec049414f990a32cc33f8681009615941098563076619f4174822718d22db4128803503f21bd4378873d1a860e6c23984f70b22162c1fe83890a6e2e8c15580770036053c34884578216115a27bc237048613d45d141a58d0219f429c81a5050b1a0433e838306f2079429c8284812713dc0498a5489ef085c340867b14be165c53044f580ee08c2278c07705fa0cc202dc04b0d0219ec02d44ed8ade0f82275c4f509b51386020821088b3044c22c44df88020f2a22cc2fb08b112b608b84ac89bb11a41c744cb83ca14f2263c2b7021e) (q (ReplayFast.packedGroup 6 0x30c42cb8595024d03460ee81df032e034461042b994f629f4250828584ee10ac1b141a78ad63652068c1dd03be065c61e8067034e0df41bb838106e20a1415c850105fa15bc1ca81e50996365413a85470a8a30c461c8c1b184a09440684395812a077c1bb8381048a254404f83f114b10ae60ee81df032e2e1415c856f06f7022c1fa83e285730df41bb838106e21402142c1dd03be065c61e82fd00ce0df41bb838106e20bb4142850317090a160ee81df032e0bb411c8077013a305c3e2897b0c5625e42bd8285057230a2176c23703c6077c05f8b85014202744b741a783ba077c0cb837d03c60ddc1c083710a6e14ec2e285c9184212cc2618c29034e08dc15c80bf0b1e2e1411c8c170bca07ca15cc23707ea2e1411c82b9182d069e1b8837703ba077c0cb837d070212cc08b82fd1872069c1f183f5170a047c27841a780e20cc408fc2b717d5019e1bb852303ba077c0cb8c3d03c6141c27f83330746047c61081e309fe07740ef819706fa0ddc1c0837103c20bf440288150fe21fec42088270a16161c2c184e7068e0c6c1ca883d05da06a42118067027a051437084b300b20dec26183ec823f0ddc29181dd03be065c61e81e30a0e13fc19983a3168a074c1c081e1023e308417e8805102a1fc43fd88370a16161c2c184e709360e5441e842305420d641228dc5012a069a283c1dd03be065c61e81e31076141617e8c20874708dc0ee81df032e30f41be81e306ee148c1c0837109fe0ccc1d18c1704722e1405f850387ea140661484c300ce12ca1d1c3770a4607740ef8197187a078c27f8333046e12c21cac8330c622122142c1dd03be065c294837d06ee0e041b884c30966119c14285c908a60e341d18473184a123c1ca8549186113fe27f862f0c56210227fc83f0c62215a27ec10f0d210d5e04781e303ba091c07680e7082200f4618825118350cfe26184b2865f091c07342e5880a095407541b185b612840d84159848e078c0ee83ff02b10b8e0768bbc82b303b40ac41bf9b8a06a20dec03f01cd05660638bbc826f0b942b240fd837a10ac13b832f06ae068416f813701fa06ec0ac41bd84ee06fc0de8357026e05620d6c7d903ba27940ef8347067e04840d68ab482bb0b5c0ae41ad8a520dc430281ad05c513ee2e981d685d717ac2f4813a82bb013c13982eb02b913e60ee81df02de05a4317894089ef07740ef89e902ce25da0a9c1dd03be054a276c1dd03be0784431816710f113ae4c98165141513a60b284f3141913860ee81df03c222140b2886c897f07740ef86310c5a02c2255c1dd03be18ac0a9c15313d5088e0ee81df044603e21d7c04107760eba22cc25108b112961eb80350e7e0e621cac401071a0e3c1d983e71ba60e5220fc07d083d06b619e81ad069d128e03d81130015070e08b81ec825f070c09784be87b3020400543d7806a002a1d8c02907390d7604183d68607172c2b6864880af015c11a42c18ada171c32b8646850b172426541b782d20a2a0ccc023080a0662092c74f079d025e2b983e4800f001c17b807100bb077c0f18dce8013004413080e6800f025c18184b705820ffc092845d07a20024003838b07660e6402e873a824b0b041e8838e813308841074097812e0264092807109460ec402081e7036d0496038837f0921026616083d10131025e04b82c107a20f6414283f30133078c0ef80710175025e16083d100e20d7463182c107a20c0c1be81e303ba077c1b881e100e212dc5ce8075184a326404c819305e20b0c04b8bfc81332e7403a81191849025e1598203024a026404b882c8947128c039807b1709128e5bf80751779124663f807717390b062b782c088c7078c0ee838106e203b4074803d04c10fce1f98b9500fa2dfa22dcb8300ee2fd222bc4810405112e0ee81e110fe0524500440f88fa11fc60843f380ee01cc5e443b1973a01cc5e843a185e20e1e08c8192870b11fc1598202858301c4160438383c60774382437f83c607741bcc03f081e03a2181c30300e20de4040807706fe0df41bb838106e212d42678b8486ff078c0ef83f501750de61818c87099e307403a8b9506e7078c0ef80bc86cf0d9c042807f17910d9e641807d17a90d760f181df01750c0e0ee81df06ee0dc40388319060602140e68c86860707740ef837706e233140e6c11d01ca073217bc30305ed0d561598bea869b2d5c10a8bee86330c64641808118510c66041808518390c3e1bb8371060d0c2e1598c628607021403b8ba085ef2e5403c8c8285db06a40e280db0db50bae1ad835485d3124414642e783c60784109804f00de2d3a16ec3ff01d1057e0738b7e81df090c0f940ed81da0034077406d80d201b421c815e85b3202c0a287f48557319c15e8c00854f00bc20182d4854b1094274835e850b023c20783e084ff15442f3427d88fe1112136c45d0269096e11081ee84a701041d842498aa6138210fc47d07ad086e266845a825f129409742178442151c2b3420997de2d5c102c1e303c200e410f806884031d8422241cd860e064a0dac1e31096077440581b5028a03541be8371058d06d60f181dd03c2243c3fa80c5110506ce6588cd118ce032460041af8946112c24641ad8ae2150414e401983ca00620d2c3f109d9060e2e58dd483030ff41c5417f8a8217042d94045808a06ca097c045025d) (ReplayFast.packedGroup 6 0xb8a0d4c1e303ba107c1188bbd048e03b205ac1dd03be065c02582c10ada14a41be837707020dc40d485870b0a191c29985cf0b9630842598c3906920ad42b2856304260ecc1dd8c2508fa02d20d4c1e507fe15b40df414f83ba077c0cb8c29183a01e404a804b0ada0ddc1c083e7036206a41ff83c9029e09140f281bf87160eec6128401186217042a08d950b1218d42d741b1846e08e42c68c17035707bc2af838a83530f9c1868b59183a306c04a837d03c6077c1bb8381030a305c1228229042a251404f880e830b0c345ac80270ada07941c583b3077630941cc87391a8608c41238251186205662e08d9500ce18d42c4414f83c6077c40d809f12ad037e2e58262809707740ef819700963072056c53f1869012e05680df06e2012c068c33d00cf15ac2e0834a8097037c2a481dd03be065c0258c3d015a15ac033814f03ba077c0cb81e30cb6308417e89e50c6620ec06187a102b22ef46a78ae5082230a418c83ce80cf07740ef81970a0a29e2025c3770a46019c199804a80cf07740ef8197187a02b403380df0ad60dc4068833d01df15240ce4067826206aa025c1dd03be065c61e80df0ad6078c1b8804b00ce0cf42a48c2105fa201407784cb0c0e182441c882b029a2faa077cc21186a0df40f18377182e0a8c14a88268097037c05681dd03be065c61e837d03c60ddc1c0837101de0cf402581ab030a2ef4076841101e230a42e6833e830b2d140d4860118420bf40c241ab8a0a1f4a0d4cc350a9215ac265819b8a7e305a0c2c59303ba074c0ef81e1138622ec4ad850b018a139c53b85a10571012e0ee81df032e04c402580f18a9203c2025c37d03ba0ddc1c0837103c2173430386090966308426182fd17d630a4025835701862ef2098c1e303ba00540f380111836039c1278bbc81df164c07781dd03be065c61a856b168a14a41be818502620d242a4814f8b8216c2098c26b03ba074c0f0814f05f20bcc3178927142a2cfc28580c30262071a0a7c26b03ba074c0f089ed11ea2bfc57e850b01860d0c0e3864b02630b6c22a40ef83ba14a41be865b0c621424315814f13d60d1406181c7074e1ee46e585f5069203ba06fc0ad03ba077c0cb8c3d06ee148c1b8834100ce06ac199813101be066c0a786310309066e618837d03c607741bb852d07020dc412a8251177a306c0768357007a30a420a80e70986004c25985cd1ba1037e0ee81df032e30c461c865d01be06160a7862f1539037e0ee81df032e30c41be81e306e209541288bbd183603b401e80df058e0842098c1dd03be065c61a8c310a520df40988c390692197459b85d5167104c60ee81df032e30d46188b4503a607842fa8c2105fa053c4788af315ea0d1413581590b2e0954128864b15ca2bbc5de8c1b01be00f410681b10aba2bc2077c1dd03be065c6188b4503a60784579897911e62bec27384a1050a170457b40ad86ee148c0c281ab0666019c0ee81df032e30f461082fd01de02b43ee87d90c561f6a077c1dd03be065c61082fd186a14a41be834901de2bfc2ea8afc81df07740ef81971872308417e8b4506fa0dc432e8c3101de2ef412e8c1b058a0ad409840ef8cbe19740ee81d303be07840e4862b12f223cc4f58afb09ce03142508ae7050a168c57b40ad83ba077c0cb8c3d18420bf40c281ab186a0ddc291833300ce091c1c0837103c217d40778c3104ca098406081f5033602b4284862b0cc225e447989eb038e139c0df86e70dd21c046e2836d1ac60afc143829303510afe0a282cf057d02b60f088f5015a08145ac804f044228d2056cc21186a0df41bb80ad182d06fe117823505da027418c83f51709066e0c281bf15e903be2b581dd03be065c610824707020dc40778c1b04be36540cd87151a8608d4038831908220f920cdc37106ee0df41c085cd0966045c1aa828c81df15242b58c21186a091c12e8bbd00fa08d43808d630a7a0df41bb838106e2173425981170516359c1478c1701de08145c280f516b106160ee81df032e30f41be81e306ee0e041b88341067a16a42d285ad030a2ef412f81e718420bf429e85cd0c0e12cc129819b184a11fc5f5418586e20d042d681850643078c0ee8015002203a20c2c1dd03be065c1238371067a0d0412e8c1b184230f417e81850b4a36520c2c37d06ee0e041b885cd0c0e12cc1908117184a2fac01a8184837f07740ef8197187a0ddc291865b03560ccc28281dd03be065c61a89e512e62bcc1a3851509e6192c0e381bf0dcd072657985d515e106ae03381dd03be065c61e837d06ee0e041b881e10ba603440e485330a6e17142e48c21187212cc17e811713ca23c457a81ab068e145432e8aef186210ac1ca85b10efe091c06d81c7038a01f40a2832681bf30c4296825106ae037c60d41c983ba077c0cb8c3d00ce174c06883630a0a07221d1c38106e2097c2a68264872b09dc09541c983ba279457a8515068e06ac5778277085607240e386eb057607620e4c1dd13ca0e041b880c1018a030c5728a790b5609920d5c1df12e6072452d85830b0a2bcc56e84f30646027c0d541c983be25cc0ee819705da0c7c04e858115e613cc0d5c3b9039206aa1b1c0d100ce07740ef8197072a1f641b1853d0aee15e41768a5a872b07740ef81970a0a30f21b1c1dd03be065c3ec8af515de14f42b7856b1852))) (q (ReplayFast.packedGroup 6 0x13840f181dd03a60c5c059816509d2042440687a30f5627cc15d83d30562145c504815d0aba26c2059c04b03c607740ef8801127614541e987b30f6e0a4415d83b5056213bc4c880f90aba16140f740a980f214fc1bb8523004e0ccc025852906fa07740ef838106e202a427c816902de315c4a0831709ca17541da893f0f460d244f985f5016a0d04090850906760f4a054c0790a7e0ddc29180270666012c294837d07020dc40a985d509ee0d240548c57016615742ad81ef0b0a0e2a059c3770a460ccc1be85290692150c059856f19aa131467284dd0afe07bc2b08469071902d62a1856b0b8202ce26585890b9a0fc46568ce5192a0c7466a40a98a86012c0ee81df06e213242558121068218042b585c10b12132c1f88c4880f3009c67a83770a460ccc02581e303ba077c1b880790ade15ac6668c8d06821324180812112e620ec579832309e60ee43d582bb05622bbc2bc857703a202fc04e8bac80f3009c67a83770a460ccc0258ca505fe01e42c985c10b1202a426483f1199902a60f181df12e620ec5798aef064613cc1dc8277085610c4095407999ea012c65282ff06ee148c19981e303ba077c1b88341024212ac4b9883b15e60c8c27983b90f561eb415d81c105622bbc05480d914b616141114027804e038c1b8856d0b9e19241a7837d0a520d241c085410b8236542b28563078a1c8a013c027194a038c2b6804b06ee0e0466e80b518a201e405980c9098a33341bd824481670eec05940c999ba33c4025852903ba077c65d848908fa26345768165140d01e60138cdd01c633c41be8529069215b402580790a8217042b1858d078a0eec1f88b771976333400e802908fa020c26281c280f3009c66e80e319e215b40258371069e339c324853300f2333404180c9075e32ec200821e8193339c6388459191901e61f8847700f102d60258027194a038c678837d0a520d241b8814f0a6603242e08565044202d2064c37d0a520d240a7853306e20d3c06b80c9044215942c181ee81933294678804b06fa0dc405ac2c518e20ad408f82fb1919009e1be852901c60d241b881310316053c2998027016a17041a780d7026e16040d540b5995215942b1821304420ecc1dd8c5f193203245fc402781c60df429483490262062c0a785cf0a66009c67080b50b8215942b1821304420ecc1dd8c6b196a032460240b5804e038c1be8529069204c40c5814f0b9e3384299804b03ba077c0cb8371069e336406b813703de088463580b506321164643414f8ada0dc40d4402781c60df429483490262062c2b6804b004e066c2a085c10aca158c10981eb04420ecc1dd858b0b1a18d41f8814f07fe06cc1ae831d081e31fa013c0e306fa14a41a48131051e062c2b6804b06e20d3c32480d70a6604dc0f78221058a02d401382fb063a047c66882b518cd009e0138c90826f160c09b402783de084c113822116c2316c01382b5095a35bc0fd41b187be04d20d4c649069e066e0f28d9483170df41bb82a28263012c0ee81df0262062c0b4816f125a176c49f418b83ba077c0ac85db13a205944b3415983ba077c2754131809604c457885db154104c60ee81df09ee176c4e6816712c9047e02581dd03be2ad44ea816712d1038e2b6811f0262056429f80e318910566098856d199a038e0718015031504c608f85cb0ada0df40ef837703c204c42a7853d002e0a8c0994131878e047c18186690096077c296841502b214fc62681311889056629683c7060619a420a804b03be339c65d81318802038c3f087d702d21f1a03cc52d00f1047e0f280e280f3062c1f8808f08360f72025c04b058207740ef819700f22e1461a81e30262047c05f413183ba077c0cb807907fa2e1208fc243033502ce1be852905820d241b885450ac617042c1834f01ad01e6025852900f205642e785cb091a07740ef819717d607740ef819700960b0461a807902620564610837106ee0df41c085cf0966172c61c8529069206fc08f81e303c20adc1638acf156625ac41788e1159a2af416d8619062a139c059411f871206a408b81df03c21c4c09d828f023e0a220d4c3b31a8a0eec1e281a8826307740ef819700960df41bb838106e204c42e785cb184212cc61c838b1b3606c40dfc48117d506c61d982e10eb235141dd830d035330942358b588263012c2b6864900f2079c1b881a9009615b403c81e7026106a66ef834e830b0e7c1c541598ada191c32481e706e205642a8854d069d05662b683fa829f15b406b85810b5d04c62a8853c816b15b4296838106e2062c1f88015011e0f741c5825f0776056420d407980f207740ef81971836012c1608c350ada14fc60b818b07e201c41ee8c1d07fe06c40c2407983ba077c0cb8c1b00960b042b6852906fa30a403c8c1d029e02d41e587470e9e351469c8695037e03ac0d4841f048e09440988bbd1862104c2e08541030630941a480351a7d06fe2b682370472305c0f281ef0426089c5ac802703f2091c1288c310b82365403386350b1502d60ee81df032e30a460e8c1b009602d411b8239182e0ffc2b6838106e206fc13085c10a8216bc2c58635099506fe1ff81e303ba03b40bf8bbd080a30c205ac1dd03be065c1ff81bf00f2012c1608c3503521bf469c853f182e02d40f78213044e07e40138b58837f078c0ee8247049e) (q (ReplayFast.packedGroup 6 0x1fc153405780fa015a022c089008903ee03f840a815f150405740a9885a02a207cc0850499019600d806481c715c40c140dd811e0de206cc56b02fd035e2e58dcc816b00d40fc40b3811e0dfa058c55304a502be2e08564815310bc1c5407988ce0e32029c27904bd012e13d835103fe097a013c04b03c607740e981df03c2009c2e982c100a601e405a867701ae02cc3ec89e511e220ec05484a102421454057831f0636068c1918a5b15422bcc2f6858715d62b740b182a4815f01e40ee80b313ca077c025802705821f640548121068e014c05a81e111e20b6c25081e3107619dc2e981d3015e296c13782ee815f01e405981d3009607744f281e31076035c0f088f100a602d433b82db03be009c16087d9015204841a384a101fa2bbc28a85d30b0616140588add09e60ee421280ae8167035c0298079016a009c2e9804b09c2128416d80b3053602c2059c04b00f2074c02980b501ae0c5427082db03c607740b2880d03be009c16087d10152048419d80d9016619dc2c0858313fe037405f809f04de2ed41a9830106ea08fa06cc67704ee10ac09140d780a601e405a8677004e0b042e9804b03c607740e981df03c21f244b9880110da24ec25082db0152048428a80d706260c5c1888957132a259c2c385ed12fe262412c82a481af03640ee81df00f224ec025802705821f2405481210a2a25cc19c8053016a078443682db0942078c40086770ba6074c071826f04ee035c4ab80b3016216140ed897f05221094277835881c719dc0e982ee81b307740ef804b004e0b0403c87c9015204844b9893b0672014c05a81e110da0b6c25086770ba6074c17a84bf05de035e0ef81e3100225cc025826f04ee255c2c180b281530dc406b4079804e0b0402581dd03be0dc403c816902de1f0c05486310242035e1a0833d0193171407840a9809601e40b481dd03c2077c0b7885900a624fc16d84a10cee078c3fb80270582174c0e98371015224d421284e303ae1e643cd82bb0ee60ac4284893d024217041a040a983ba07840ef8859127e0b6c25085d303ae077c0f181dd0fee1e4c3cc82910576035c4a08581056224f203cc053004e174c02581e303be13b427b84a105b601e43fd80a9019225bc0eb87930f320a4415d82b112ea16040a980d789ca0eda064c1dd03be24c428581e30ff613b416d84a10cee074c21284e3065902a60ee81df00f224c428581e30ff6012c276805309ee0b6c2508677004e174c0e984bb015225bc212832c8153012c25d81dd03be01e4498850b03c61fec276805309ee128433b80270ba6074c05487930f360a443b9842b12ea16042c2815301f60ee2054c04b09da014c27b82db094213ec0134079809613b402984f705b6128433b81e303ba074c0b384e7100a01e40a980a90992130406489df0b020b444f340c9884a027c1ac836b07d902a60ee81e3100a009c16085d30096077c0eb879905760ac44f385810b0602fc4ef80dd01422ed203cc04b09da014c27b82db0942009c2e9829a80a7009c16085d3009607740ef805301ae13b4064816709ce1f34054812100f2054c25583b70f520dbc23889e109361192064c04b01ae0b042e981dd03be07843e280a902420bac0ee81df12620d1c28581e30ff613b40f08153095613941db87a30f5627cc15d83d3077e17d42c982b112ea15742ad80c91291035e16085d30096078c0ee81df03c205a40b787f70f86216405481210c62142419d807912820c5c0ed87a30f5627cc15d83d3077e17d42c982b1127a15742ad80c9125101e60f081df05d5014e01382c10096078c0ee81df06e2035c2708053016619e403c833d02420cec080880104ee0ac406c878b0f020a4407c83170622038c4ca41018cf2012c27085d303c607740e98165062a203413b82b10f161e04194829105a627442f580b109d20ee207cc5d303a6077c0ed8329132a0b4c071c5eb12cd03660ee81df00960b043e480a9024224ec19c84e10ba6074c17a84bf05fe17ac4b382d30456217c14c405381ae009c160862500a502ce0ee81df13220594504405383ba077c0258371067a048427081e303c217042ae855b00de0364059804f00a6210a06cc1dd03be253c0b289b081af009c160804b03ba077c3ec80a902420364577862501ad03660ee89e503be012c01382c10fb202a409085150ce606b40f1883b03c223c44b981d304ee10ac15887890f160b7c06c8a330ac22b6c028849f020206843b940d9809e0b5c080819f0651035e0f1883b03c223c42e0855d0ab628cc064c06f009e02ce5be8b7b0cba2dca054c37106820cf4301856b033901e6312802786fa0ddc291838106e2009c19980790a7e02a405885d50bbe02d40598c5701920a8c55040c980960bfc62140b58096056457840b380f20ddc2918027066602a405885df0cea14fc02581e303ba074c0ef81e1016a0484059897311e220ec0d68aa10646035c5198561044e032456d805116f9035e139804f05ae0d4c1b082188193078c41d81df12e602c42b0855d03d62b6c57781d10852027412040b383ba077c025802706ee148c19980b5024212fc05940b586fa14a41a4854306e20d04300856b099502ce1be8529069217d41bb8523004e0ccc05480b10cea012c0ee81df06e202d41a080b3024102c602581dd03be02c2059c33b0096) (ReplayFast.packedGroup 6 0x8c44af88c110421bf404f8d451a722e445ce80b505ce0ecc0bc40018a5a10540ee81e11962319c6648bd5080e095c46089c7000204f460040ab81d62f441728cb680fb0e041b882610a5a105407d8c82800307740f08cb118ce2f54203825700fa23044e38001028a3002033c06704d602ac02782370486053c2e7819f0a9e152c6448c6d19422ea46758c3102260ad402cc2fb00b1019e055837d03c60774296837100ce030402980d1191231b46508419049e0b0c60482b3037b29bc40e80c5138103461b880670182014c027854b037a15ac26585cd0b9e03420dec04f03ca09f40718529037a00342468460837b152c027852904fe003c2468d8e80cf02ac02781bd00ce152c0f28237039a02340448bc9178a2f345dc8b7f021e0acc2b584f10a7a173c5f34067815606f42a5804f03ca08dc1b881d704de02345bf805317922f145e68bd9177215ac08b82b30a7a016427882f117ce009c31d806683af02ac0de854b050906f60f181dd07020dc41308bdb011a06f20a7c3770a460dc40eb40ab8a8a02ac11b827b029e0bdc14481cd011a2f245e28bcd1772094408782868513053c17b827b015608dc142808d17922f145e68bb917b2094408b8287856600040c64285809e046413fc1dd03be148c0ca84d50422067a0a7c27b0112073413e8119029e094a13ec52309aa08aa0e6c1dd03be0ddc1b881cc84f70dc402783770a460c1401384db09ae09662e7819e83032f245e28bcd177a06b45dc40ab8a5a164c06084190156153c1be83770a460dc4161825906820c1c0c08615004e121c26a426f8026148c044826e84b3096405542738996013a12cc5cb0a9e094e0cf804e815714b42c980c10832013c29480ab0a8a15e426581810b9e12346dc418183ba077c1bb852306e20c1c01384d509b6080c2278db7032502ae1b88593069e02b429680c108320e04130837d03ba078416480ab1182271c5378145017730445f882b517f102b61be837707020dc4143404f83c6077c1bb8381048a096413d818101760054044808704d609cc13f83bb009d02ae1be83710592078c0ee8405015633441558a74809f0e041be856d0a7a151c11483a30a5a105c06f8555034e0a5c32b8253015a33246448b73196e31b4201824f009d02b6129852d082e09f4056425384a62f02056c28501590a1e12a82571bd1013e0f181e1118220840278a20850b14a41be8371091e0b241418bef0a7e3032141c1bb050502b60568c168507077422589d684ff0f140c0427d880e09e4658427b83c6077c00980ba84f310042028bd084e709ac29185cf04df135c022426b8a46136c115425987020ddc1fe824483af0c140eb402d805a00ac5f842538a7e2f7a126c11317f104965ca8b9917062e1417d812484830a84099423f83d604ca113c22700dd08ae18780268447043c0ce421f83c60774296803d01ce03a412e8414843312dc1788026842b30245fa82e51771053e0ee81df06ee148c1b880450422173c183814e842307740ef852309ae135431f8192808b14a40ee83770a5a0dc401380450609080e1bb8371040503ee07d8cb717a20b9463f40fb86fa07741bb838106e207840758c891bd22f245fa840504ae03ec4608147138d03ae1088bdb178a094420080ea8423100c17280eb049e31b2101c11d08a2000e18280268003000c000843e840311b4237817c83ff022404584da83f7108409b41c78686071a0dbc2fb064a05fa0d1c1150d2106860f981ef051e084c0d0419b836e111a0c1c3ff034901fe03f81a282e302440c1416f812205ba0b6c1e704fd04be2a78575081a19a409785b906e20e0412f416b85660fa20aac03308fe045c159815502d605c40b6819a82ab0acc019847f022e04140e1815503910676018819c833f07946ff412d844e04b2095c3d10b1901ee23e802f00f604aa0c1c575030505be2ba819e82ab36bc0b781548257042c009800b05aa1d84095416b806611fc0b58d3282a711f40a984450eb21d8469c83a5095a0a3c141812d042636020a9c47d02a6364a0fcc2b708ad07d624082b7020a070c6d78d6302aa05bc26341f18ada0a72079c48105c20acc07941db8c6e163a0ebc4d7004d074608c8c2c839300c415982e8823f0dc429183770612047a0ccc07f033105de03d802b03760724082407d80fa05da092c07b005606ec092810481e71d643b08d39074a12a407984ac839336bc0aa41c18aea179a0dfc1bb0e9506ce01184a2825f15cc09741ad80620bec1598d34831b00c4159818c82ef00b40bb41ab85e20a320d4c1650515067615984088307134c1f141778d220672092c36902ed020e0418403030604920d1c403055d066e0cd828c82ff02040bf416382c635cc09b41a183e207ea0cfc4d307c90676381841e8337117c3894183805e060a0c5c4b70205060e03d800a82ff0bec119417b88fa0e6a0b5c759040627740b5815482cf00cc0b34101898a020c080416980620944257416788fe365c09b4131898a04c43b0844282c711fc1f7415d82f614a424540b983be078c05c415b88fe00cc6cc4159806613f20a9cd7b088904ce0f081df0265053e0c984da826f044413e412f881a0f9409783e08263020c241412b82b61122091c47301ad048612385b8823f13640134109822200cc23f83d9040104060e5844681fb)))) (q (q (ReplayFast.packedGroup 6 0x2f4463181e303ba14b41c08371196e099c20d8257037902b61bb837101220c1204cc1df03c211a409a408983be0784147826d0205020e08f81c1029d01f608b81c30d2212dc38c81ab004d019e178818a80b3047c0ee81df06ee0dc413e83070122064a029c1e303c20f14035404783c60774023804f00a6029440180cb1025014e0f181dd03be1fe406587f6809f07740ef80a1018a027c49540478086027c055404383c6077c40b80a50ff9000603e800100861544027800d008e019a027c38106e214b40298415009e099402c404f8002010c2a8804f03c6077401e80e9011a09ac03fc5cb033d014e029807d81e2010a029c0010086014c24380b1008e01042a8804f0a5a106424e80e100cf094c09340538002010c2a8804f00a6011e2e685cb04f9010e0278001008600f402384a704d5011e03385cf0002011c02740678002010c01e804f06fa0dc40a7808d043e154c03f404d811a0652025c47f090a3382024c2151801011e2a3819e8087013c000837d06e20b1c02180410099010e1b8837d058e012c09383670002013c0f482370a5214b41c08417091e019c1238265074615c41018049008608245dc8c0117ea30142018231081e09c41d8404386ce013c00082050066011c64d8b65179a32a464f8403090a04440da804305a9011e1b3804f0002081411b804716f632445f18ce1046211fc0da870300860562023c10f006608140f181dd03c20adc24281b900fa238441780d503aa011c5a940498a52123c1b8837d058e0d9c0f181dd19322f4465f8c7f19622ff465a810f056e120406a804880cf0dc41be82c7009e0004110854704150166027849d0001012e0278001001a12741d1838106e20994009800d009e000402c804b0026013c120837d0a52019a03fc2c7013101f61028d45066a17fc30b807f16a600a403e407f805e01f61cd83b3042d019e1a480ae80b308fc107404d8aa60262024c33104620bc438180271a9e1102022c36503a9000611b8067000201c40248c6718b6318c62f8bf1021e011463a82b7090a0cc417882fb004e306c25b808d00fe2f12022c04917e2317c0878c6718b6019c6318001002601345e2840300b202240228c1b096e020c17d81be80b30134024800100e2019c11b80f100f9014e0cf827c8093000403382370a5a0dc40248c0117ea2ff45fc803500b230440268053082e2ee4127840301f5013603381e303ba14b41c08371009a152420a826101d9016615a80ad177202340438beb1706044c02c40f1809e03660f280e304fa173407840498002004c0248132809b0004027808d04d609640a74049809e0df41b882c3020e00c4000806703ca08dc296838103d6013402482bd1952056c071826b011a0cdc20b80d882b7326463d81e303ba14b41c08371082a098465080ed04a209e407d8bcc8093013463d800103c200340f1804f03d601a45b2807103ca08dc02480ad179a0234135814f1842173c08681a702d23282026c001009e07ac14782370566043c0f0800d03c601a4038822300922d840db80ad16b202345a9404983c607840248811008e2252024c1e303c2013402487ee820f00040388013001a013c0f281e303c2326c0878133051e07ac0348b6b033a006c5d0824b09ba09ba07dc071001a078c0ee81e10462230441089c70dfa35140bc839d076601440a3806b16ad03ae0a382d4815b107c69d81fc80fb14b420a8c6718b602b4636400180ce01f407580fb000208dc0838c5b17e2317c093857102b6306c0a782fb02fe173c38082731ac615242638c7482b72fc462f810f06fa0dc41618c6318b6078c0ee81df06ee0e040e6815d18d6035c63a82b706620bc40138193096e003c16e815a824f09ac0e6827c820f019c03e80eb01f6041c5fe8127184a043463f823702d63262093c067020e2ff40758c7f00fa03ec11b81dd03be326408782b307420cc2083c06700fa03ac07d800103ba077c083800f045e049c0c981d703ba077c0c982f1096e013c11b81e301f208cc1f387031a9e0f3c2b583ff01da090c2c4859f039a09fa121c37706e218e41834127820e08bc000852304d6135c2b885cf024d08be00781dd03be0ddc1b8822e824f1504139410780fa03ac00081e303ba077c1bb837101ce03a412385ab07fe169c0838127045f009c0ca8304824f148c093826b09ae080e2e78272824f12dc0ee81df03260bc409381d797ea073417884b7190e0e1463d410780fa078c0ee80e7000203a42d385ab04e6080c08c814e81f70df40f181dd03be0ddc1c08371000e0c64042822b032a37a463f80e5001e31ec64380e701d22fd4159847f048e041a075c07d00ce078c0ee8cb101d6091c07680e707fe003c60081df03c204d422e816708d23312075c0671962319c6008c8301d61bf469c8d310566326a075c237046208dc003802705e208ba068c119032902ae0ee81df12be030c49b407d80ce14b420b837100a60364000c067009e08dc1be81e303be0ddc296838106e210541308463048600046418c891bd22f245ca827904ae257c410809f00f9000602782430a5a019c20a846306ce0e041b88261046e078c0ef8001015602b465b8c6d17b62ea4201824f01a102b6055838106e209840f181df04f202b45e28b7f04a203464af809f104102b61c0837104c2078c0ef81e1015a) (q (ReplayFast.packedGroup 6 0xbec34a8beb04620234197405f83c607741bb837105e20c1402f808d05b901765c1806517ea0f1c0008005181a08e45f781e50ada195c02e858a80cb0ddc1b88065060e009a032c3c704d62fd4042800103c607740ef852303c212dc26a83cd023a1d143a786af0d2a0c3c0c9819f03fe2ee45c1806d003e08e41188065014e2d5c06980f080db0014606824117dd019e201840517fa152c604405d853a155c033400583c6077c0028b83009b017404580011b79005e08c819e800b005c002802d8032053a002c12d000a2ee45fc8119009a067c05884b705e202246024017831601b45f58075000a2ee4059808f002e04b414781e303ba0e041b881e900d22fe4016828b0e321a4400d8b57041200dc1c180e708220982036c005177204b408c804d033e06ac25b82f103723012034cbfd006200a40d94067800207ba022c41508c5001600280178216077c0f08bf9026a045c0d14005800a0114039812d051e008c00c8c0500161a443b08719088e12dc01382f105162fe2002c045002e0ffc096828f03c607740ef81e1000a006c00f8b5704122fbc01d8bf117fa2fe420184071802302400c8c0500d20464048809700ce064a034cbf917fa0794602811f02a6038c608404580e604b414781df03c21174011813517f2042c08c8045003604ca022cbeb0d221c64145802d85f62fd200cc11b0131005e0c581e903ca00b422e8017025a078c0f0812917f20064002801b16ae0824234803b17e230145fe8153182201140718058808b2fc406081e30a5a0e041b88c0904ce106c12b88208033062c5fc802d025a04a400b8073051e078c1bb8371008a2fac089806918022fd418282fb004e20d414583db0e320064010869080d32fe40228beb022600b422e802308d204046024045805a04b4094818b002e01cc0608bf5009e000402287470d6a008c12d80cf049e2fc2027c1dd03be024406a8194808b300400081e506ee14b41b881b5079e0f9c02184b7082e1064013856b0a960c1c0ed853c805b062c0608095025a077c0f0802d046e07ac09a810b001e01b45ab849900c100b600b802d00e6078c0ef81e1026a042c011803b071a2d5c1d981ef0036084c022402d802e03042968bfd005a106c0278bfd03ca0df40f181df06ee0e041b881e1026a046408d8c05023e0574071840f0ffd013e060852d08362ff40f2801706fa078c0ef837707020dc40f0804f026a046408d8c05023e0574071840f1031013e29680c10836105c5fe80a30ae607940ef81e1026a046408d8beb180a047c071807b182100b6017801700e604b414781e303ba077c0f088170ffa20240518bf9026a042c08c869117d61c640d44017818204b42e9837d03c6077c1bb852d07020dc40f080f516ae013c09a810b002e003c08c811b17f20a8c034811f040a07ac0168bf1007606845fe80bb01c6302420d8267080e095c528809d12bd013e04a83770702045405580c703d203dc122804e81ef045405580c501ee07740ef812307e224d2091c1bd17d6031c00f811500e6066a063c11517fa02ac2038c09018e03141ff80f7025a0a3c091815717d5048e1be80f504120dc45f782c303ca01cc0ee81df02c2048c04d892f08d202ec071811e82472fe4089837d04120dc41618bf1005e2d5c0f181e1036e102434881690e7e02ec38c8213051601bc17f83b3182a048c21b411581ea2d5c0f181e1007502ae23481c1037a2fac5fe845d01ea0304296838106e2301408a853f17de08240f28bf117f2047c0a98c1101c6106c13380aa837b03dc096812903ba077c0de41c181ee04b4094807303ba077c04d819b17d606f60ce8091180a064c0ca82f1096e06e60448bf883372ff4017845d0336068e2348c04833704b414781150346002c38c876103362fe20abc091034903de22e80f516ae03dc03980c106fa078c1bb852d07020dc40f08c01004600ec2348bfd082e30140ae8403037205840de8157013e06d43a7800b037f045c5fc4157980a30045a181dd03a6077c29181e1126e21a44c18479092e055c365835b01b60d7c0e284b9068e0ce44c2898712e218f426a41bd81ea03041c083710136007c055820904bd06e66028c0103be148c5f584d7022a1314080809b130906de104802d09462fe20dac09317e906760ee81df0339067e0ee81df033d06ce1048bf083570474267804c8047078c0f08023005e2d5c01d8bfc833f02340c9419d899e02440ca4133853e2d5a096c1df06ee0dc40f0813b02661ddc22e84690026042c0078beb180a2fe40c581e903e608dc0ce8b83025a01d40cf8447096e000a0cfc1e303ba1d6c3b08d430016067c5dc80e717ea091c17d822c833f06cc104802c825b07840ef8777027611a40c5819d1706006c0968b56833b078c0ef80bd029d062e29f8bee831309345f54035822204346164031806a00c45fe417f881e012c6024045808a01520b5cb9d003e31120b4c035031202d2090c6690a920482026c1dd03be01320adc1e318f6310c5b28c5f049e03d411c881282b312dc0f6413983c607740de41078ffe20640528846808f078c0ee81df008e073c0838a4f013a2572083c0c3018e27ea081c495073503ee151813281e3031c4dd803b027226f2070c3e70839035626784d300b102b61bb8371099a009c18280ad039902c604681cc815f) (ReplayFast.packedGroup 6 0x77416a83ff077a2f640768493190d01662228cc4806f00242948003091e00dc02c800503c6077c03f8cbf196a309463f8cb1173a120426283eb10a2027c4c6407f8632001401a8009003600cc02581d51a8a001403bc033020501be00d80050066012c15640598b9e114a001c37706e2000c004852300b201dc26d84d70b9e018c0a881af00dd01de2a280730a520024266848d00eb0eec1c583d10751016602c857500e7006408f40598a4615b426d402f807e1062016cb8500ee307200ac08100ea2e52004c019005a0df41b880590586006c00285290a5a0e0408f85cb0aea005413080090722122c0178073083601fc141840719b231b40aa8ca0805f078c0ee808f01ce0044131401586fa0ddc1c0837101c6035c00a801102ba02cc0974009805a016400280090166326463f8cb718c606b46124009870201641b8826106ee0c140138007000a00d40ef81e3005a02f400d81e1001201cc044808b0076153c04181e5048a016c0ad81bb183600bc0c6408b86fa0dc4161800519320c2c057408987e200b203fc38106e209841be82c3000a2ef460d8c21005e0acc09c400986ee0dc41828027096e001401a801b001101ce0c08bda80df0044230405983ce154400c808280730014019802516cd00de291801909ad007e1d683ab0a9e123200dc01b03be078c026401d87fa01ca00dc37d06ee016400e801f00362d6c029829f001e11c407d401d80b20014294837d03c607741bb838106e207845c5801d169e006401d8053053e00e41e284b502d6122c01b845d172201bc23f8b7f0426059c09b81870eb234e405a405986fa0ddc1c0837103ca006403f8b99096a02242198059071a1174002852906fa2ec41a480f3042e2e42044c37106fa00641bb838100fe12d45cc81e5000a02245c2811f060a053c5ca80270aea0bec25b80df03f22ec2044c37106fa00641bb838100fe12d400283bb173a0ecc0ef81e10232022409a407f812a006403f801b16de2d94002852906fa0dc4163848d16f6120415b808a80ff00640f280598a86020c03f811900b102560f181e1078a089a045c1e303be25ac04d882e811311740b1406d80da0012042c0a50fd901ee0f181df03c201e442e80a10fd100f6002802b020a0da401e407383c6077c00080be80b701cc02d407983be078443381e303c222c404e87f2807b06ec0b98219007901ce0f181dd03be01cc49a809d100d01ce0f181dd03be029405087f680db00940158b5280d321f43f5809f10b1017e0f181dd001601743a78247079e0ffc076405b83c607740ef89bb1256027c4014045800a00ac03b81e303be078406580c500ba011409e805f0fd9015e0f181df108a297404e897c80930014015807703be078411a805d00ae1bf409e86b500b6019c050804880cf077c0f0885d013e22c2032ccb500523092030c005005601dc0f181df03c21a9c1b2847b1a8607540668233008a04f402fc0a50fd101763488d46809302744334045800a078c0ee81e1100e04f43f9403d805606ec0ba403187fe0b52017cc1d04a230c2011c1dd03be148c013823d032500260928b7e800b001460684710932012422d804518020024085805c80130114600856f00922e0c011800904722fd2004c009177201245c18005181a01841548b56805304740ce402380122ee40118005181a00a46048bef03ca03bc017823704b62fe45f880bb034100be0028c0d005230245f781e501de30440048bb9004601245c1806503c607840178bf100622d5c01d8bfd07ae1cfc3b08019180a05fc213817a806301240308b82805f01240178b82805300245dc802904aa2fd2017c061041100a60048bb90046164c0048bb900922e0c0228c0103c60e041b881e100522ff41f8803b16ae03d4132881e805301940f181e1080e00a400582cb0dea1cfc23d8179019e0ecc07a8b5700de084c05a822517e100a60178690801301245c18065008a30040f181dd0182023c0598bfd001200f45fa80e701d2091c12e83ff181200c40348029047213d437e870303220e4c2ce80a7085609dc07f82df0f120762018c1e303ba00245fa80451802023c01e80e704ba302407483ff048e01245c1806500161a443be87030b3a08d411885bb05e208dc09580268013011460080b317fa01245c18065000a30340f181dd17e200c434886f50012302420880ed0642091c69880c9017500260228c0101662fc40188bfd011e01245c1806503c607741c083710b26002402f4065800a30340ef81e1003e2fbc15084710275017e34886f517e2001460681e303ba017c1ff80ed048e34c413a80ba80bf001460684a505aa0ecc13a807902fd01760c4819d037e3012024c04506e63002022c005181a0f1c0008065008a01740f8804517ea02141e3800103c6077c02480b90daa021c5f58bb900ce024c3a786950a822ee40ee81df0a5a302420c8255138e257c0b2823480bb005405c404980020e8c04380b8808b011402e8065078e001460680490ae2017c0f3854d0539017e5dc83c700022fd40f181dd07020dc45f8825f049e204c06989b4808b01b40f4805d078e00040028c0d06fa14b41c0837100be0034008803d007e00dc5f882c304520d3450b80bb01920112036c3c70002001460684b117dd017e5fc8bf5010a078c0ee805f004e12dc1e680f90e9e))) (q (q (ReplayFast.packedGroup 6 0x5e0108194802b12dc0684001802e00e40148b7f00322f4400e8007003600142948bd90916044423f800b0e9e000401a84b7002900065e481df00022f54015803d079a028404f8954805300e400d800500522e7400c8ba5022211fc01680fd174100b601c8b9d000a11fc0888017003a001c00d8159006900a601c8017003a000c29481e303ba077c0168091005205c401a848b096e00240178237034a0ffc01f8043008a27f449c809f10150116002847f02820524022404383c607740ef81e100d100fe1c583b303c6078401f804700861fd2023c00508fe052c0a68045990e33942788c9e8087077c0f0886b013e242201fc0070036001409e814700161cfc1cb402f8012001c00d800500b600f4062802f027a03aa016c5290a5a000420b805b005a031401e8019091500f6002805b007e051c0f181df020d00e600b801d000e000c00d800503c607740ef81e1072200ec00484b7032e0bc401a8039007a0444020804300ba12dc01a800100b6001c00d800516c203d401f8147028a01f463d40438722002425b80350002016c00d801d000e0014088800b0e9e1a4438182470186032c023803f028e051403e8c7b03ba077c0018391001212dc0cb82f1000e08cc64d800703c6077c1e580a5030a1ffa020c0070036001408886910e0607740ef80030722002425b819705e20df41b88ba1172a130c5da805d1b52091c12a8b911752079c12480e3058d00f601e8019174900f601c8017003200f201fc1e303c201e4042807a807b0e4400484b7006a000402d81dd03be000c0cb82f103c2078c01d801d003614b46438b6f01ea0114030802d00921064123824f0a9631ac020820d042611d402a40398722002425b8035002e2dfc015801917b100d60018171045500ae00e80070036001408886910e321c0c5a08bc903ba077c00184b7032e0bc40b081d317aa000425e805b00ba08cc1348343038e08ec5e680db06560a2c166828c803b00140f181e1006600aa00bc003011a07740ef8017003a0652010c003011a078c0ee800f01d20ffc0858007003602dc00240178042001c00d8005096e0024019801705e200d401b800b0ec21d3c01c847f006300c40e18c7a807300140048033000e006c662805f190d00de0028111021e327a01ac003002e063c04c402f80f20284033402d83be015c02180a1013e254a00bc01700050086001808d03ba077c1c3800302e20c3a00ec119000500260048007800e000c0ee81df00e20342008c1e303be02f40598b7e801300240028011003a0444016401d803a006c0058020805b006465a4021801200443b0800303be078400c8119036232d2008c01108e60034230401188e614b4010801108c200bc016402188e60082008c00303ba077c2308011001e018c0ca81a7089a0842016c5451b710086230800303be11cc0ee800f032a151403a401d801211cc0108461007100260048039000a000c0b0801d0012019408881df03c602f4248801b03d9002600e802d03be078c05e80b307e6078401d806d000600a4004402d83be078c05e80b307e6078401d806d000600a40b0801b038607440274009803600140048c9e805700ac036803b17a10076016800303ba077c01a8037011a0bdc0728003011a0df40ef837703c21ddc08c813508ba11c415181f7004200fc00e8cb4806b000c00281df03c20d9c00c803517a232d40158119026a117400e403583c6078401d806d06ce000c0ef81e1023204d422e801d17b22dbc6628003023207840ef813508e21ddc147801b000a0df41bb82a3193e043c0cc840919b20adc06c8ce08063006c0e18c9b01c20f32016c01904f9007600d80050222072c2214015803600145ec8009822207b2001c073005a00240018c25000a00cc0ef81e3003a02f400a801b015a00d4616806f020a0ecc6c281fa805b077c0f1801d017a0054004800300360014086802d015a00f46708cbf08fe00cc018808f034900f6004801d005a02b40478005021a077c0f180bd002a006c01e804b006601da01ec003003a00b4056808f03be078c05e8015000a32d4240803d007300840298038807b32d4002810d003607b425b8280805b000c00e81df03c602f400a802d00a200f403f80050056043400d801900d501fe002802b021a006c242807783060b5201ec005005a06ec08681df03c6007405e8015001214a4001848f0036077465f8bb1007a0064025880b013e0fc44fe4051800a077c00e80090a52000c247801b03c2004c10d8051197e3244670813508ba0422028c0090a52000c247801d0026086c002802d005604340ef81e3017a005400d805100d732d40fa8c9880a300242948003091e0074009821b001a001401681bb021a077c0f180bd002a006c0ee81e1090a01bc0bb888310160ecc15b805100d62d92016c005021a077c0f1801d017a005400485290006123c00d8bd117c600cc24281d5020a0b546a28d8507fe00b45ec844508ba00142428076805b15d410d84cd00260f9200ec01d00590166201821c806f021c00080b8805b006400a803708ba000c0048529091e006c00281dd0a46078401a84d700b232fc65a8c251962120409884c5123a050c5034015802a00b202cc009000a012c019852309ae009c178803500361a440ea81050e0635146c28059088a0014019801b03c6) (ReplayFast.packedGroup 4 0x8c23f8001002a006c019800700161d3c3488719001e0f9c00181dd03be009417880210ada009c0148c9b079a03f425b8017179900a61c88529087a122c002847f0066001c00d86910e06078c0ee81df03c201f409f82d9013a08ca013c0070036001463d84c7039232440b68c5a804b00540088005004611fc00d8033000e002c3a78761004e12dc01840238002005400d8005002200cc003800b0e9e0f9c001802505e2009c01184b709a233141e68c86804b00041f38011002a006c0028033000e002c3a786910e32000c0ee81df004203942b68cc5193e321c26f84c70126017466c8ce107fe0482010c127002b0fc400040118012000c0ee81df0029003e0038003003600140f181dd03be2e5400c8ba50222003c5d0802100122e7425b80dd0022065c115801d05e205bc02e840d04aa2ea2010c003001e2e8404881dd03be008426980d0804300645d2800508fe00cc088800700360564115400f800a00645d2811100020f9c003800300360f1c007808d003a2dfc00580410e9e01645ce400f972a0f1c0028019174a044400380030036078c0ee81df03c200840048b9d096e00ec0cb8195169e0bc4007802500ba0104123815e8043001400c8ba502222e5400083e7000e000c00d81dd03be00cc23f800b01fa1d3c5bf83cd096e)) (q (ReplayFast.packedGroup 3 0x802001c17d0003077c0f1804d000e000c00d800503be07840078013011a0074008813508ba002c3b08009026e002400a801b0006003c046801d0022001c00c800b0e9e00041f38bd9190e100c0494009802e00340088003001e023400e800700361a4438c81e103be1ddc14781dd001212dc0cb82f10516326200bc0150036000c007808d003a0044003800b0e9e00041f383d4801b0004007801303c2077c09a838900320034294801e802b006c001800f011a00740088007012200640058761002607840ef813500020e2422e800d000a14b46628137088a32c423982070755003e0078011803200da007c011000a) (ReplayFast.packedGroup 1 0x180070001000e1fc846f071d000600080050005001e00385c301520f041fb843a800f10e421a838a800b0f0c1c640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26151 : (runProg 6 (evenMask 217) (s26151,get4 s26151 0) p26151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  intro h50 h74 h75 h85 h89 h98 h111 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z968,Z5286,Z968,Z968⟩,⟨Z1989,(R Z6262 u75 75),Z1989,Z1989⟩,Z3026⟩,⟨⟨(R u1 Z211 1),Z4930,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1245 96),Z5541,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R Z6460 u85 85),Z2205,Z2205⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z379,Z5018,Z379,Z379⟩,⟨Z1486,Z5785,Z1486,Z1486⟩,⟨(R u112 Z2389 112),(R Z6935 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3522⟩,⟨⟨Z650,Z5164,Z650,Z650⟩,⟨(R u96 Z1655 96),Z6032,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 Z2774 118),Z3827⟩⟩,⟨⟨⟨Z88,Z4818,Z88,Z88⟩,⟨(R u116 Z1019 116),Z5332,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2039 48),(R Z6306 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3077 u52 52)⟩,⟨⟨Z263,Z4946,Z263,Z263⟩,⟨(R u74 Z1353 74),Z5603,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2261 48),(R Z6518 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3341⟩,⟨⟨(R u74 Z488 74),Z5046,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1534 32),Z5836,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),(R Z6980 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3575⟩,⟨⟨Z680,Z5194,Z680,Z680⟩,⟨Z1798,Z6070,Z1798,Z1798⟩,Z2821,Z3871⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u54 54),Z5379,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6356 u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3152⟩,⟨⟨Z300,Z4971,Z300,Z300⟩,⟨Z1404,Z5679,Z1404,Z1404⟩,⟨Z2311,Z6596,Z2311,Z2311⟩,Z3395⟩,⟨⟨Z516,Z5071,Z516,Z516⟩,⟨(R u32 Z1579 32),Z5883,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u116 (R u113 Z2602 113) 116),Z3653⟩,⟨⟨Z741,Z5223,Z741,Z741⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6114,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u118 (R u116 Z2867 116) 118),Z4082⟩⟩,⟨⟨⟨Z184,Z4909,Z184,Z184⟩,⟨(R Z1196 u85 85),Z5487,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2159 u10 10),(R Z6408 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3226⟩,⟨⟨Z342,Z4996,Z342,Z342⟩,⟨(R u96 Z1445 96),Z5724,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2349 48),Z6646,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3455⟩,⟨⟨Z618,Z5111,Z618,Z618⟩,⟨(R u32 Z1632 32),(R Z5982 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u116 Z2674 116),Z3706⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5261,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1920 u97 97),Z6160,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2965,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,Z5303,Z979,Z979⟩,⟨Z1999,(R Z6278 u75 75),Z1999,Z1999⟩,Z3038⟩,⟨⟨(R u65 Z225 65),Z4934,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5561,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2236 u111 111),(R Z6478 u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3322⟩,⟨⟨Z405,Z5023,Z405,Z405⟩,⟨(R Z1515 u89 89),Z5801,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2404 48),Z6944,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3528⟩,⟨⟨Z657,Z5173,Z657,Z657⟩,⟨(R u98 Z1749 98),Z6044,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u118 (R Z2781 u114 114) 118),Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4837,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z5353,Z1036,Z1036⟩,⟨(R u48 Z2048 48),Z6318,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3105⟩,⟨⟨Z276,Z4950,Z276,Z276⟩,⟨Z1363,Z5637,Z1363,Z1363⟩,⟨(R u112 Z2275 112),(R Z6526 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3355⟩,⟨⟨(R u74 Z495 74),Z5057,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1548 96),Z5849,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2483 112),(R (R Z7501 u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩,⟨⟨(R Z694 u10 10),Z5198,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1812 u97 97),Z6086,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2831,Z3876⟩⟩,⟨⟨⟨Z153,Z4875,Z153,Z153⟩,⟨Z1149,Z5394,Z1149,Z1149⟩,⟨(R (R Z2109 u33 33) u57 57),Z6370,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3157⟩,⟨⟨Z315,Z4976,Z315,Z315⟩,⟨(R Z1411 u75 75),Z5686,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2315,Z6614,Z2315,Z2315⟩,Z3427⟩,⟨⟨Z522,Z5077,Z522,Z522⟩,⟨(R u96 Z1599 96),Z5922,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2612 113),Z3665⟩,⟨⟨(R Z771 u75 75),Z5231,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1873,(R Z6122 u85 85),Z1873,Z1873⟩,(R u113 Z2927 113),Z4170⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4913,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1203 32),Z5508,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6420,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3248⟩,⟨⟨Z348,Z5001,Z348,Z348⟩,⟨(R u96 Z1452 96),Z5731,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2359 48),Z6692,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3463⟩,⟨⟨Z628,Z5127,Z628,Z628⟩,⟨(R u32 Z1642 32),Z5996,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 (R Z2680 u114 114) 116),Z3756⟩,⟨⟨Z883,Z5265,Z883,Z883⟩,⟨(R (R Z1945 u34 34) u54 54),Z6168,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z2984,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z5309,Z988,Z988⟩,⟨Z2019,(R Z6286 u75 75),Z2019,Z2019⟩,Z3048⟩,⟨⟨(R u65 Z238 65),Z4938,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1311,Z5574,Z1311,Z1311⟩,⟨Z2242,(R Z6486 u85 85),Z2242,Z2242⟩,Z3326⟩,⟨⟨(R u1 Z421 1),Z5031,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1520 32),Z5816,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2409 48),Z6952,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3536⟩,⟨⟨Z664,Z5183,Z664,Z664⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,(R u118 (R Z2786 u114 114) 118),Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4848,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5365,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2064 112),Z6334,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3121⟩,⟨⟨Z287,Z4957,Z287,Z287⟩,⟨Z1372,Z5655,Z1372,Z1372⟩,⟨(R u112 Z2285 112),Z6570,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨(R u74 Z504 74),Z5062,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),Z5861,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2511 113),Z3619⟩,⟨⟨(R u74 Z704 74),Z5203,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1817 u97 97),Z6094,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2835,Z3881⟩⟩,⟨⟨⟨Z159,Z4889,Z159,Z159⟩,⟨Z1161,Z5423,Z1161,Z1161⟩,⟨Z2128,Z6390,Z2128,Z2128⟩,Z3181⟩,⟨⟨Z326,Z4981,Z326,Z326⟩,⟨(R u32 Z1420 32),Z5697,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2340,Z6622,Z2340,Z2340⟩,Z3436⟩,⟨⟨Z534,Z5091,Z534,Z534⟩,⟨(R u96 Z1603 96),Z5956,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2616 113),Z3672⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5242,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,(R Z2942 u89 89),Z4234⟩⟩,⟨⟨⟨Z194,Z4922,Z194,Z194⟩,⟨(R u32 Z1216 32),Z5526,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6438,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3264⟩,⟨⟨Z352,Z5007,Z352,Z352⟩,⟨Z1466,Z5744,Z1466,Z1466⟩,⟨(R u48 Z2363 48),Z6702,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3501⟩,⟨⟨Z638,Z5140,Z638,Z638⟩,⟨(R u96 Z1646 96),Z6004,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2718 113),Z3761⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5270,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z6242 u75 75),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R Z2994 u114 114),Z4740⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4807,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z1015 u52 52),Z5317,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z2027 u111 111),Z6296,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3055⟩,⟨⟨Z256,Z4942,Z256,Z256⟩,⟨(R Z1330 u10 10),Z5583,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2254 48),(R Z6498 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5036,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1530 32),Z5830,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2462 48),(R Z6959 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3560⟩,⟨⟨Z668,Z5189,Z668,Z668⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6058 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2797,Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4853,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,Z5374,Z1101,Z1101⟩,⟨(R u112 Z2074 112),Z6342,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3141⟩,⟨⟨(R Z294 u66 66),Z4967,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1377,Z5661,Z1377,Z1377⟩,⟨Z2300,Z6588,Z2300,Z2300⟩,Z3388⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5067,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1575 32),Z5868,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2517 113),Z3645⟩,⟨⟨Z721,Z5212,Z721,Z721⟩,⟨(R u98 Z1846 98),(R Z6106 u75 75),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2839,Z3885⟩⟩,⟨⟨⟨Z173,Z4904,Z173,Z173⟩,⟨Z1170,Z5455,Z1170,Z1170⟩,⟨(R Z2134 u97 97),Z6400,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3207⟩,⟨⟨Z335,Z4992,Z335,Z335⟩,⟨(R u32 Z1431 32),Z5707,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2344 u111 111),Z6638,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3446⟩,⟨⟨(R Z588 u10 10),Z5100,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1607 96),Z5970,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 Z2664 116),Z3699⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5252,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1911,Z6142,Z1911,Z1911⟩,Z2959,Z4534⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4926,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1229 96),Z5537,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2200,Z6448,Z2200,Z2200⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z359,Z5014,Z359,Z359⟩,⟨Z1481,Z5749,Z1481,Z1481⟩,⟨(R u112 Z2377 112),Z6712,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3510⟩,⟨⟨Z645,Z5146,Z645,Z645⟩,⟨(R u96 Z1651 96),Z6020,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 Z2764 118),Z3820⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5275,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z6250 u75 75) u89 89),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z3006,Z4754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5288,Z969,Z969⟩,⟨Z1990,(R Z6264 u75 75),Z1990,Z1990⟩,Z3030⟩,⟨⟨(R u1 Z212 1),Z4931,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1255,Z5550,Z1255,Z1255⟩,⟨Z2208,(R Z6462 u85 85),Z2208,Z2208⟩,Z3319⟩,⟨⟨Z380,Z5019,Z380,Z380⟩,⟨Z1489,Z5787,Z1489,Z1489⟩,⟨(R u112 Z2390 112),Z6937,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3524⟩,⟨⟨Z652,Z5166,Z652,Z652⟩,⟨(R u96 Z1656 96),(R Z6038 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 Z2775 118),Z3828⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4822,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1022 116),Z5337,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2044 48),(R Z6308 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3078 u52 52)⟩,⟨⟨Z264,Z4947,Z264,Z264⟩,⟨(R Z1355 u89 89),Z5607,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2269 112),(R Z6520 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3351⟩,⟨⟨(R u74 Z489 74),Z5053,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1535 32),Z5837,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),Z7007,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3589⟩,⟨⟨Z681,Z5195,Z681,Z681⟩,⟨Z1799,Z6072,Z1799,Z1799⟩,Z2823,Z3873⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4863,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u118 Z1140 118),Z5380,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2105 u33 33),(R Z6358 u89 89),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3153⟩,⟨⟨Z308,Z4972,Z308,Z308⟩,⟨(R (R Z1407 u75 75) u89 89),Z5681,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2312,Z6600,Z2312,Z2312⟩,Z3397⟩,⟨⟨Z517,Z5072,Z517,Z517⟩,⟨(R u32 Z1580 32),(R Z5891 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u116 (R u113 Z2603 113) 116),Z3658⟩,⟨⟨Z742,Z5224,Z742,Z742⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6116,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u118 (R u116 Z2878 116) 118),Z4122⟩⟩,⟨⟨⟨Z185,Z4910,Z185,Z185⟩,⟨(R Z1197 u85 85),Z5501,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2161 u10 10) u34 34),Z6414,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,Z3234⟩,⟨⟨Z344,Z4997,Z344,Z344⟩,⟨(R u96 Z1446 96),Z5726,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2350 48),Z6648,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3456⟩,⟨⟨Z620,Z5114,Z620,Z620⟩,⟨(R u32 Z1635 32),(R Z5984 u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u116 (R Z2675 u114 114) 116),Z3708⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5262,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1922 u97 97),Z6162,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u50 Z2966 50),Z4718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4778,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z984,Z5304,Z984,Z984⟩,⟨Z2001,(R Z6280 u75 75),Z2001,Z2001⟩,Z3041⟩,⟨⟨(R u65 Z227 65),Z4935,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5563,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z6480 u85 85),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,Z3323⟩,⟨⟨Z406,Z5028,Z406,Z406⟩,⟨(R Z1516 u85 85),Z5810,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2405 48),Z6946,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3530⟩,⟨⟨Z658,Z5177,Z658,Z658⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6046,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u118 (R Z2782 u114 114) 118),Z3832⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4838,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1044,Z5355,Z1044,Z1044⟩,⟨(R u48 Z2050 48),Z6320,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3108⟩,⟨⟨Z281,Z4951,Z281,Z281⟩,⟨Z1368,Z5642,Z1368,Z1368⟩,⟨(R u112 Z2279 112),(R Z6528 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3357⟩,⟨⟨(R u74 Z497 74),Z5058,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1556 96),Z5851,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2484 112),Z7537,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩,⟨⟨Z695,Z5199,Z695,Z695⟩,⟨(R Z1813 u97 97),Z6088,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2832,Z3877⟩⟩,⟨⟨⟨Z154,Z4877,Z154,Z154⟩,⟨Z1155,Z5414,Z1155,Z1155⟩,⟨Z2110,Z6372,Z2110,Z2110⟩,Z3165⟩,⟨⟨Z320,Z4977,Z320,Z320⟩,⟨Z1413,Z5692,Z1413,Z1413⟩,⟨Z2319,Z6616,Z2319,Z2319⟩,Z3432⟩,⟨⟨Z525,Z5078,Z525,Z525⟩,⟨(R u96 Z1600 96),Z5938,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2613 113),Z3666⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5234,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6124 u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u113 Z2930 113),Z4190⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4915,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1209 32),Z5520,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2172 74),Z6422,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3260 u111 111)⟩,⟨⟨Z349,Z5002,Z349,Z349⟩,⟨(R u96 Z1456 96),Z5733,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2360 48),Z6694,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3464⟩,⟨⟨Z632,Z5132,Z632,Z632⟩,⟨(R u96 Z1643 96),Z5998,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R u113 Z2708 113) 118),Z3758⟩,⟨⟨Z920,Z5266,Z920,Z920⟩,⟨(R Z1946 u34 34),(R Z6234 u75 75),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2985,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5311,Z989,Z989⟩,⟨Z2022,(R Z6288 u75 75),Z2022,Z2022⟩,Z3050⟩,⟨⟨(R Z244 u85 85),Z4939,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1314,Z5576,Z1314,Z1314⟩,⟨(R u48 Z2243 48),(R Z6488 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3327⟩,⟨⟨(R u1 Z423 1),Z5033,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1521 32),Z5824,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2410 48),Z6956,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3555⟩,⟨⟨Z665,Z5184,Z665,Z665⟩,⟨Z1770,Z6052,Z1770,Z1770⟩,Z2787,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4850,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5368,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2067 112),Z6336,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z288,Z4958,Z288,Z288⟩,⟨Z1374,Z5657,Z1374,Z1374⟩,⟨(R u112 Z2286 112),Z6572,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3378⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5063,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1561 96),Z5862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2512 113),Z3620⟩,⟨⟨Z706,Z5205,Z706,Z706⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,Z2836,Z3882⟩⟩,⟨⟨⟨Z161,Z4900,Z161,Z161⟩,⟨Z1162,Z5427,Z1162,Z1162⟩,⟨(R Z2130 u97 97),Z6392,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R Z3182 u54 54)⟩,⟨⟨Z330,Z4983,Z330,Z330⟩,⟨(R u32 Z1425 32),Z5701,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2341,Z6624,Z2341,Z2341⟩,Z3437⟩,⟨⟨Z536,Z5094,Z536,Z536⟩,⟨(R u96 Z1604 96),Z5958,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2617 113),Z3675⟩,⟨⟨Z777,Z5246,Z777,Z777⟩,⟨Z1900,Z6136,Z1900,Z1900⟩,Z2946,Z4378⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4923,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1218 32),Z5529,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z353,Z5010,Z353,Z353⟩,⟨Z1475,Z5745,Z1475,Z1475⟩,⟨(R u48 Z2364 48),Z6704,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3503⟩,⟨⟨Z639,Z5143,Z639,Z639⟩,⟨(R u96 Z1647 96),Z6014,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2719 113),Z3762⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5271,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1957 98),(R Z6244 u75 75),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z2998 u114 114),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4808,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,Z5319,Z1016,Z1016⟩,⟨(R Z2028 u111 111),Z6298,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3068⟩,⟨⟨Z258,Z4943,Z258,Z258⟩,⟨(R Z1333 u10 10),Z5585,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2255 48),(R Z6502 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5041,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1531 32),Z5831,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2463 48),(R Z6960 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3561⟩,⟨⟨Z669,Z5191,Z669,Z669⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6060 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2807,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,Z5375,Z1103,Z1103⟩,⟨Z2079,Z6344,Z2079,Z2079⟩,Z3143⟩,⟨⟨(R Z295 u66 66),Z4968,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1379,Z5662,Z1379,Z1379⟩,⟨Z2305,Z6590,Z2305,Z2305⟩,Z3392⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5068,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1576 32),Z5870,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2519 113),Z3647⟩,⟨⟨Z735,Z5213,Z735,Z735⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6108 u75 75),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2840,Z4054⟩⟩,⟨⟨⟨Z174,Z4905,Z174,Z174⟩,⟨Z1181,Z5459,Z1181,Z1181⟩,⟨(R Z2135 u97 97),(R Z6402 u85 85),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3211⟩,⟨⟨Z336,Z4993,Z336,Z336⟩,⟨(R u32 Z1432 32),Z5712,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2345 u111 111),Z6640,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3451⟩,⟨⟨Z590,Z5104,Z590,Z590⟩,⟨(R u96 Z1608 96),Z5974,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u116 Z2671 116),Z3701⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5257,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1912,Z6154,Z1912,Z1912⟩,(R u50 Z2961 50),Z4546⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4927,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1232 96),Z5538,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2202,(R (R Z6450 u85 85) u89 89),Z2202,Z2202⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z360,Z5015,Z360,Z360⟩,⟨Z1483,Z5750,Z1483,Z1483⟩,⟨(R u112 Z2378 112),Z6932,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3512⟩,⟨⟨Z646,Z5147,Z646,Z646⟩,⟨(R u96 Z1652 96),Z6022,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 Z2768 118),Z3823⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5277,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z1968 98),(R (R Z6252 u75 75) u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3009,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,Z5291,Z970,Z970⟩,⟨Z1993,(R Z6266 u75 75),Z1993,Z1993⟩,Z3032⟩,⟨⟨(R u1 Z213 1),Z4932,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1275 u17 17),Z5558,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2209,(R Z6464 u85 85),Z2209,Z2209⟩,Z3320⟩,⟨⟨Z403,Z5020,Z403,Z403⟩,⟨(R (R Z1513 u85 85) u89 89),Z5788,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),Z6939,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3525⟩,⟨⟨Z653,Z5167,Z653,Z653⟩,⟨(R u96 Z1657 96),Z6042,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u118 Z2776 118),Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4825,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1025 116),Z5342,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2045 48),Z6314,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u116 Z3080 116)⟩,⟨⟨Z267,Z4948,Z267,Z267⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨(R u112 Z2273 112),(R Z6522 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3352⟩,⟨⟨(R u74 Z491 74),Z5055,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1546 96),Z5842,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z7020,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩,⟨⟨(R Z692 u10 10),Z5196,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1800,Z6074,Z1800,Z1800⟩,Z2828,Z3874⟩⟩,⟨⟨⟨Z141,Z4868,Z141,Z141⟩,⟨(R Z1142 u85 85),Z5389,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6366,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3155⟩,⟨⟨Z309,Z4973,Z309,Z309⟩,⟨(R Z1408 u89 89),Z5683,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2313,Z6602,Z2313,Z2313⟩,Z3424⟩,⟨⟨Z518,Z5073,Z518,Z518⟩,⟨(R u32 Z1581 32),Z5895,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u116 (R u113 Z2604 113) 116),Z3661⟩,⟨⟨Z747,Z5225,Z747,Z747⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6118,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u113 Z2921 113),Z4146⟩⟩,⟨⟨⟨Z186,Z4911,Z186,Z186⟩,⟨(R Z1198 u85 85),Z5505,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6416,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3235⟩,⟨⟨Z345,Z4999,Z345,Z345⟩,⟨(R u96 Z1450 96),Z5727,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),Z6650,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R u32 Z1636 32),(R Z5986 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u116 (R Z2676 u114 114) 116),Z3710⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1923 u97 97),Z6164,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2979,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4779,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5305,Z985,Z985⟩,⟨Z2015,(R Z6282 u75 75),Z2015,Z2015⟩,Z3046⟩,⟨⟨(R u65 Z231 65),Z4936,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5564,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6482 u85 85),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,Z3324⟩,⟨⟨(R u1 Z417 1),Z5029,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5813,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),(R Z6947 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3531⟩,⟨⟨Z659,Z5178,Z659,Z659⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6047,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u118 (R Z2783 u114 114) 118),Z3852⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4840,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1063 u17 17),Z5362,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u112 Z2058 112),Z6322,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3109⟩,⟨⟨Z282,Z4952,Z282,Z282⟩,⟨Z1370,Z5646,Z1370,Z1370⟩,⟨(R u112 Z2280 112),(R Z6530 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3359⟩,⟨⟨(R u74 Z498 74),Z5060,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1557 96),Z5852,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2485 112),Z7550,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩,⟨⟨(R Z697 u10 10),Z5200,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1814 u97 97),Z6090,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2833,Z3878⟩⟩,⟨⟨⟨Z155,Z4882,Z155,Z155⟩,⟨Z1159,Z5417,Z1159,Z1159⟩,⟨Z2115,Z6386,Z2115,Z2115⟩,(R Z3179 u54 54)⟩,⟨⟨Z322,Z4978,Z322,Z322⟩,⟨(R u32 Z1414 32),Z5693,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2338,Z6618,Z2338,Z2338⟩,Z3433⟩,⟨⟨Z531,Z5080,Z531,Z531⟩,⟨(R u96 Z1601 96),Z5942,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2614 113),Z3668⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5236,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6126 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u113 Z2933 113),Z4210⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4916,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1212 32),Z5521,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6434,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,(R Z3261 u111 111)⟩,⟨⟨Z350,Z5004,Z350,Z350⟩,⟨(R u96 Z1457 96),Z5738,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),Z6696,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3465⟩,⟨⟨Z633,Z5137,Z633,Z633⟩,⟨(R u96 Z1644 96),Z6000,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R u113 Z2712 113) 118),Z3759⟩,⟨⟨(R Z930 u66 66),Z5267,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1948 u54 54),(R Z6236 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2991,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4802,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z5312,Z992,Z992⟩,⟨(R Z2024 u111 111),(R Z6290 u75 75),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3051⟩,⟨⟨Z247,Z4940,Z247,Z247⟩,⟨Z1316,Z5577,Z1316,Z1316⟩,⟨(R u48 Z2248 48),(R Z6490 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨(R u1 Z424 1),Z5034,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1522 32),Z5825,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),Z6957,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3557⟩,⟨⟨Z666,Z5185,Z666,Z666⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6054 u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2795,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4851,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5372,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2071 112),Z6338,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3132⟩,⟨⟨Z289,Z4960,Z289,Z289⟩,⟨Z1375,Z5658,Z1375,Z1375⟩,⟨(R u112 Z2287 112),Z6574,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3384⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5064,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1572,Z5865,Z1572,Z1572⟩,(R u113 Z2514 113),Z3642⟩,⟨⟨(R u74 Z714 74),Z5208,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6098,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,Z2837,Z3883⟩⟩,⟨⟨⟨Z164,Z4902,Z164,Z164⟩,⟨Z1164,Z5430,Z1164,Z1164⟩,⟨(R Z2131 u97 97),Z6396,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3184 u54 54)⟩,⟨⟨Z331,Z4985,Z331,Z331⟩,⟨(R u32 Z1426 32),Z5704,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u111 111),Z6626,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3443⟩,⟨⟨Z538,Z5096,Z538,Z538⟩,⟨(R u96 Z1605 96),Z5960,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 Z2660 116),Z3677⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5247,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1901,Z6138,Z1901,Z1901⟩,(R u50 Z2957 50),Z4510⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4924,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1219 32),Z5531,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2191,Z6442,Z2191,Z2191⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z354,Z5011,Z354,Z354⟩,⟨Z1476,Z5746,Z1476,Z1476⟩,⟨(R u112 Z2375 112),Z6706,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩,⟨⟨Z640,Z5144,Z640,Z640⟩,⟨(R u96 Z1648 96),Z6016,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2724 113),Z3763⟩,⟨⟨Z936,Z5272,Z936,Z936⟩,⟨(R u118 Z1960 118),(R (R Z6246 u75 75) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2999,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1017,Z5327,Z1017,Z1017⟩,⟨(R u48 Z2032 48),(R Z6302 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3074 u52 52)⟩,⟨⟨Z261,Z4944,Z261,Z261⟩,⟨(R u74 Z1347 74),Z5586,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2259 48),(R Z6504 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3337⟩,⟨⟨(R u65 Z450 65),Z5042,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1532 32),Z5833,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2471 48),Z6970,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨(R (R Z1791 u33 33) u51 51),Z6066,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R (R Z2810 u51 51) u53 53),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4855,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1116,Z5376,Z1116,Z1116⟩,⟨Z2083,Z6346,Z2083,Z2083⟩,Z3147⟩,⟨⟨(R Z296 u66 66),Z4969,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨Z2306,Z6592,Z2306,Z2306⟩,Z3393⟩,⟨⟨Z513,Z5069,Z513,Z513⟩,⟨(R u32 Z1577 32),Z5871,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R u113 (R Z2521 u97 97) 113) u114 114),Z3649⟩,⟨⟨Z737,Z5214,Z737,Z737⟩,⟨(R u98 Z1848 98),Z6110,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2865 u52 52),Z4058⟩⟩,⟨⟨⟨Z175,Z4906,Z175,Z175⟩,⟨Z1193,Z5473,Z1193,Z1193⟩,⟨Z2136,(R Z6404 u85 85),Z2136,Z2136⟩,Z3222⟩,⟨⟨Z340,Z4994,Z340,Z340⟩,⟨(R u96 Z1440 96),Z5720,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2346,Z6642,Z2346,Z2346⟩,Z3452⟩,⟨⟨(R Z591 u10 10),Z5106,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1624,Z5976,Z1624,Z1624⟩,(R u116 Z2672 116),Z3703⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5258,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1918 u97 97),Z6156,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2962,Z4550⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4928,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1238 96),Z5539,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,(R (R Z6452 u85 85) u89 89),Z2203,Z2203⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z377,Z5016,Z377,Z377⟩,⟨Z1484,Z5751,Z1484,Z1484⟩,⟨(R u112 Z2386 112),Z6933,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3519⟩,⟨⟨Z647,Z5157,Z647,Z647⟩,⟨(R u96 Z1653 96),Z6026,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 Z2769 118),Z3825⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5279,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6258 u75 75),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,Z3018,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4775,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,Z5298,Z972,Z972⟩,⟨Z1996,(R Z6268 u75 75),Z1996,Z1996⟩,Z3037⟩,⟨⟨(R u65 Z221 65),Z4933,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5560,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2229,(R Z6466 u85 85),Z2229,Z2229⟩,Z3321⟩,⟨⟨Z404,Z5021,Z404,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z5795,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2403 48),Z6943,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3527⟩,⟨⟨Z654,Z5171,Z654,Z654⟩,⟨(R u96 Z1658 96),Z6043,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u118 Z2780 118),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1031 116),Z5344,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2047 48),Z6316,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3101⟩,⟨⟨Z270,Z4949,Z270,Z270⟩,⟨Z1362,Z5631,Z1362,Z1362⟩,⟨(R u112 Z2274 112),(R Z6524 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3353⟩,⟨⟨(R u74 Z492 74),Z5056,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1547 96),Z5846,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),Z7409,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩,⟨⟨(R Z693 u10 10),Z5197,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1809,Z6076,Z1809,Z1809⟩,Z2829,Z3875⟩⟩,⟨⟨⟨Z152,Z4870,Z152,Z152⟩,⟨Z1148,Z5390,Z1148,Z1148⟩,⟨(R (R Z2108 u33 33) u57 57),Z6368,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3156⟩,⟨⟨Z310,Z4974,Z310,Z310⟩,⟨(R (R Z1409 u75 75) u89 89),Z5684,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2314,Z6604,Z2314,Z2314⟩,Z3425⟩,⟨⟨Z519,Z5074,Z519,Z519⟩,⟨(R u32 Z1582 32),Z5918,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u116 (R u113 Z2605 113) 116),Z3663⟩,⟨⟨Z748,Z5227,Z748,Z748⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,(R u113 Z2924 113),Z4158⟩⟩,⟨⟨⟨Z187,Z4912,Z187,Z187⟩,⟨Z1199,Z5507,Z1199,Z1199⟩,⟨(R u98 Z2170 98),Z6418,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3236⟩,⟨⟨Z347,Z5000,Z347,Z347⟩,⟨(R u96 Z1451 96),Z5730,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),Z6690,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3462⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u32 Z1639 32),Z5994,(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u116 (R Z2678 u114 114) 116),Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5264,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,Z6166,Z1924,Z1924⟩,Z2982,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5306,Z986,Z986⟩,⟨Z2016,(R Z6284 u75 75),Z2016,Z2016⟩,Z3047⟩,⟨⟨(R u65 Z233 65),Z4937,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5565,Z1307,Z1307⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z6484 u85 85),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,Z3325⟩,⟨⟨(R u1 Z420 1),Z5030,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1519,Z5815,Z1519,Z1519⟩,⟨(R u48 Z2407 48),(R Z6948 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨Z663,Z5182,Z663,Z663⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6048,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u118 (R Z2785 u114 114) 118),Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4843,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5363,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2061 112),Z6324,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3115⟩,⟨⟨Z283,Z4956,Z283,Z283⟩,⟨Z1371,Z5649,Z1371,Z1371⟩,⟨(R u112 Z2281 112),(R Z6532 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3372⟩,⟨⟨(R u74 Z501 74),Z5061,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),Z5859,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 (R Z2487 u111 111) 112),Z3618⟩,⟨⟨(R u74 Z702 74),Z5201,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1815 u97 97),Z6092,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2834,Z3880⟩⟩,⟨⟨⟨Z158,Z4888,Z158,Z158⟩,⟨Z1160,Z5422,Z1160,Z1160⟩,⟨Z2121,Z6388,Z2121,Z2121⟩,(R Z3180 u54 54)⟩,⟨⟨Z323,Z4979,Z323,Z323⟩,⟨(R u32 Z1419 32),Z5695,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2339,Z6620,Z2339,Z2339⟩,Z3434⟩,⟨⟨Z533,Z5083,Z533,Z533⟩,⟨(R u96 Z1602 96),Z5954,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2615 113),Z3670⟩,⟨⟨(R Z774 u111 111),Z5237,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6128 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u113 Z2936 113),Z4214⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4921,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1215 32),Z5524,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z6436,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,(R Z3262 u111 111)⟩,⟨⟨Z351,Z5006,Z351,Z351⟩,⟨(R u96 Z1458 96),Z5743,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2362 48),Z6700,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R u96 Z1645 96),Z6002,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R u113 Z2713 113) 118),Z3760⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5268,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6238 u75 75),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R Z2993 u114 114),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1014 u52 52),Z5315,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2025 u111 111),Z6294,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3052⟩,⟨⟨Z249,Z4941,Z249,Z249⟩,⟨(R Z1328 u10 10),Z5580,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2249 48),(R Z6492 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3331⟩,⟨⟨(R u1 Z426 1),Z5035,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1523 32),Z5827,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2457 48),Z6958,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3559⟩,⟨⟨Z667,Z5186,Z667,Z667⟩,⟨(R Z1787 u33 33),(R Z6056 u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2796,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4852,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5373,Z1095,Z1095⟩,⟨(R u112 Z2073 112),Z6340,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3138⟩,⟨⟨Z293,Z4966,Z293,Z293⟩,⟨Z1376,Z5659,Z1376,Z1376⟩,⟨Z2295,Z6586,Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5065,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1573 32),Z5867,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2515 113),Z3644⟩,⟨⟨(R u74 Z715 74),Z5211,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1843 u52 52),Z6100,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2838,Z3884⟩⟩,⟨⟨⟨Z165,Z4903,Z165,Z165⟩,⟨Z1167,Z5453,Z1167,Z1167⟩,⟨(R Z2133 u97 97),Z6398,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u118 Z3189 118)⟩,⟨⟨Z333,Z4991,Z333,Z333⟩,⟨(R u32 Z1430 32),Z5706,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2343 u111 111),Z6628,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3445⟩,⟨⟨(R Z587 u10 10),Z5097,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1606 96),(R Z5966 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 Z2661 116),Z3680⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5250,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1906,Z6140,Z1906,Z1906⟩,Z2958,Z4522⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4925,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1221 32),Z5534,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,Z6444,Z2193,Z2193⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z357,Z5013,Z357,Z357⟩,⟨Z1477,Z5748,Z1477,Z1477⟩,⟨(R u112 Z2376 112),Z6708,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506⟩,⟨⟨Z644,Z5145,Z644,Z644⟩,⟨(R u96 Z1650 96),Z6018,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2763 118),Z3764⟩,⟨⟨(R Z957 u17 17),Z5274,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R Z6248 u75 75) u85 85),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z3005,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5330,Z1018,Z1018⟩,⟨(R u48 Z2038 48),(R Z6304 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3075⟩,⟨⟨Z262,Z4945,Z262,Z262⟩,⟨(R u74 Z1350 74),Z5597,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2260 48),(R Z6506 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3339⟩,⟨⟨(R u74 Z486 74),Z5044,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1533 32),Z5834,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2477 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3566⟩,⟨⟨Z679,Z5193,Z679,Z679⟩,⟨Z1796,Z6068,Z1796,Z1796⟩,Z2820,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4857,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1119 u54 54),Z5377,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2084,Z6348,Z2084,Z2084⟩,Z3150⟩,⟨⟨(R Z299 u66 66),Z4970,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1385,Z5671,Z1385,Z1385⟩,⟨Z2307,Z6594,Z2307,Z2307⟩,Z3394⟩,⟨⟨Z515,Z5070,Z515,Z515⟩,⟨(R u32 Z1578 32),Z5872,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3651⟩,⟨⟨Z740,Z5217,Z740,Z740⟩,⟨(R u116 Z1854 116),Z6112,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2866 u52 52) u54 54),Z4066⟩⟩,⟨⟨⟨Z176,Z4907,Z176,Z176⟩,⟨(R Z1195 u85 85),Z5484,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6406 u89 89),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3223⟩,⟨⟨Z341,Z4995,Z341,Z341⟩,⟨(R u96 Z1444 96),Z5723,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2348,Z6644,Z2348,Z2348⟩,Z3454⟩,⟨⟨(R Z616 u75 75),Z5107,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1627 32),Z5980,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u116 Z2673 116),Z3704⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5259,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1919 u97 97),Z6158,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u50 Z2964 50),Z4618⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4929,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1241 96),Z5540,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2204,(R Z6458 u85 85),Z2204,Z2204⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z378,Z5017,Z378,Z378⟩,⟨Z1485,Z5752,Z1485,Z1485⟩,⟨(R u112 Z2387 112),(R Z6934 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3521⟩,⟨⟨Z648,Z5160,Z648,Z648⟩,⟨(R u96 Z1654 96),Z6030,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 Z2770 118),Z3826⟩,⟨⟨Z967,Z5280,Z967,Z967⟩,⟨Z1977,(R Z6260 u75 75),Z1977,Z1977⟩,(R (R Z3023 u51 51) u57 57),Z4762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26151 ok26151)
