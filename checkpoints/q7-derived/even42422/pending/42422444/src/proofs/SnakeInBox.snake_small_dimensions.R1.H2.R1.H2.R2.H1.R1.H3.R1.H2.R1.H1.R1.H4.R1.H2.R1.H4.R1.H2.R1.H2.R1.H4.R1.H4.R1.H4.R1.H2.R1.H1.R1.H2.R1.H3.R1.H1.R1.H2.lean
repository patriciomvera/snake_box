import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22751 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 747674510937079820) (lf 2113540) (lf 2113540)) (node (lf 135801968418983) (lf 801730898323456036) (lf 135801968418983) (lf 135801968418983)) (lf 121510733373595) (lf 3195211)) (node (node (lf 1252030385236410391) (lf 747675608167006222) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341815) (lf 1107978974741250090) (lf 4228341815) (lf 4228341815)) (lf 909383) (lf 7896134291938117009438)) (node (node (lf 11745435815) (lf 7231889370199221420052) (lf 11745435815) (lf 11745435815)) (node (lf 59928551710789) (lf 115456103563334) (lf 59928551710789) (lf 59928551710789)) (lf 1144050661371822262) (lf 9002650693891923230728)) (node (node (lf 105015105904807) (lf 945838390623387670) (lf 105015105904807) (lf 105015105904807)) (lf 102762974726248130400518164) (lf 3326211) (lf 1098953083654291464))) (node (node (node (lf 22541666230281) (lf 909804095509413900) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639129) (lf 765703200816054310) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 3408225)) (node (node (lf 1269787) (lf 9002893891570336563214) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 945853785665323058) (lf 1564861) (lf 1564861)) (lf 68726792233005) (lf 9298239987019668127816)) (node (node (lf 828759099802157192) (lf 8707745989688981749780) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8707800064226900869260) (lf 1108019656671526982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1702429936633724986) (lf 6051207670890045292552)) (node (node (lf 11879653521) (lf 1125982378402889750) (lf 11879653521) (lf 11879653521)) (lf 9003002018649834406084) (lf 3326229) (lf 74774173515784))) (node (node (node (lf 1171471) (lf 1062926485121990668) (lf 1171471) (lf 1171471)) (node (lf 67623924949019) (lf 882798992432857130) (lf 67623924949019) (lf 67623924949019)) (lf 17114587355) (lf 3252619)) (node (node (lf 103364428988556) (lf 8707809036785230168078) (lf 103364428988556) (lf 103364428988556)) (node (lf 125358017413317) (lf 107759522070596) (lf 125358017413317) (lf 125358017413317)) (lf 140753663295664) (lf 17247830086)) (node (node (lf 33538124898341) (lf 945837292990906388) (lf 33538124898341) (lf 33538124898341)) (node (lf 122059751022734) (lf 9224471026222716846154) (lf 122059751022734) (lf 122059751022734)) (lf 139105067245805) (lf 7453223270889304653832)) (node (node (lf 29140480991253) (lf 882790196742488090) (lf 29140480991253) (lf 29140480991253)) (lf 135804116164759) (lf 3326245) (lf 7231763265011608305676))) (node (node (node (lf 792713258540826760) (lf 7453151216593801478158) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9224227824150620029082) (lf 909820590599782442) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925349) (lf 7600743184681767469072)) (node (node (lf 29140078370853) (lf 8707538824106122330132) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 9076861041537218084932) (lf 1663051) (lf 1663051)) (lf 1675405039931916340) (lf 630578721601978376)) (node (node (lf 130303739125901) (lf 7231862349700968775702) (lf 130303739125901) (lf 130303739125901)) (node (lf 185823505580115) (lf 1126029657402867816) (lf 185823505580115) (lf 185823505580115)) (lf 1056895) (lf 801715507442368520)) (node (node (lf 9002857885867424759972) (lf 84669778165786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564368537) (lf 3309875) (lf 675616914617319436)))) (node (node (node (node (lf 4630585349) (lf 7748398199865981878284) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 945846087204782116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122610245001371) (lf 3342667)) (node (node (lf 14429659287) (lf 765690008958222350) (lf 14429659287) (lf 14429659287)) (node (lf 12819325103) (lf 882803390882021426) (lf 12819325103) (lf 12819325103)) (lf 13208400242012188098598) (lf 9298059825442386935848)) (node (node (lf 1384489) (lf 8707628896098669903892) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 129749620686918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2039929) (lf 6272559592575707807752)) (node (node (lf 855780697969082510) (lf 1098960780235685910) (lf 855780697969082510) (lf 855780697969082510)) (lf 121510330785989) (lf 3178761) (lf 909801898499457032))) (node (node (node (lf 9740205152083657170948) (lf 76973196492812) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16711622837) (lf 91266847653926) (lf 16711622837) (lf 16711622837)) (lf 16980353243) (lf 3359079)) (node (node (lf 155037179789339) (lf 945833992576876558) (lf 155037179789339) (lf 155037179789339)) (node (lf 1548465) (lf 97863917699122) (lf 1548465) (lf 1548465)) (lf 139104127393965) (lf 76972793536524)) (node (node (lf 163831125213227) (lf 909808493555925012) (lf 163831125213227) (lf 163831125213227)) (node (lf 1695823) (lf 8707809069770579001418) (lf 1695823) (lf 1695823)) (lf 140204578660539) (lf 675614717875765256)) (node (node (lf 168228903354419) (lf 7748398207562563272730) (lf 168228903354419) (lf 168228903354419)) (lf 9003002018649834291348) (lf 3375385) (lf 1062924286232985608))) (node (node (node (lf 43433863667727) (lf 1062926485256241164) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916399583387) (lf 9076680883258471776298) (lf 103916399583387) (lf 103916399583387)) (lf 14967038111) (lf 3539321)) (node (node (lf 120958896734348) (lf 78072708399118) (lf 120958896734348) (lf 120958896734348)) (node (lf 5839069255) (lf 7748542345840383574084) (lf 5839069255) (lf 5839069255)) (lf 16443662515) (lf 17247879238)) (node (node (lf 26941055082509) (lf 1098959680724336660) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 1098993765584797778) (lf 14027448525) (lf 14027448525)) (lf 9445872513900345131196) (lf 765686708141637640)) (node (node (lf 101716973740197) (lf 945840589646643226) (lf 101716973740197) (lf 101716973740197)) (lf 1108007568553951382) (lf 3162411) (lf 8707502790911056789516))) (node (node (node (lf 46732801155093) (lf 675618014128947214) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 9002956957358282653738) (lf 4094124077) (lf 4094124077)) (lf 16443613413) (lf 6420178589958019465240)) (node (node (lf 1315079681447600132) (lf 9224047658170929299476) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 181425459019851) (lf 9076897070334237114436) (lf 181425459019851) (lf 181425459019851)) (lf 136905641074869) (lf 9076428662987640897544)) (node (node (lf 130304812884133) (lf 765694404723032086) (lf 130304812884133) (lf 130304812884133)) (node (lf 133055269994707) (lf 1108019656671527016) (lf 133055269994707) (lf 133055269994707)) (lf 2105599) (lf 7748515291257270468616)) (node (node (lf 9002857885867424645268) (lf 1062934181837635610) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9150562459341049888920) (lf 3375425) (lf 693631313126834188)))) (node (node (node (node (lf 2483200005) (lf 9076563773175485513740) (lf 2483200005) (lf 2483200005)) (node (lf 3825655849) (lf 1098968476817080356) (lf 3825655849) (lf 3825655849)) (lf 138003407790235) (lf 3195219)) (node (node (lf 1253401) (lf 9076563774274997141518) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 1062947375842639922) (lf 12819292319) (lf 12819292319)) (lf 16846266603) (lf 9298113875234985246772)) (node (node (lf 31338833158153) (lf 801722102230433812) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 137447141605446) (lf 130305886871749) (lf 130305886871749)) (lf 1153058410315284664) (lf 7453151213295266594824)) (node (node (lf 3288703017) (lf 945838392502534166) (lf 3288703017) (lf 3288703017)) (lf 117112149942421) (lf 3244301) (lf 9076707886164538376200))) (node (node (node (lf 110512261243017) (lf 7748542315054057996300) (lf 110512261243017) (lf 110512261243017)) (node (lf 1531963) (lf 909818391173873702) (lf 1531963) (lf 1531963)) (lf 1810645) (lf 3342701)) (node (node (lf 119859250970779) (lf 1098956382189174798) (lf 119859250970779) (lf 119859250970779)) (node (lf 46734412161093) (lf 9224434984231558283314) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007368015970476) (lf 93467145977898)) (node (node (lf 129205167038635) (lf 81371243003924) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 111058057232458) (lf 43435743043599) (lf 43435743043599)) (lf 9372081034554964132026) (lf 7231817306008113594376)) (node (node (lf 133602945179827) (lf 9076563780872066908186) (lf 133602945179827) (lf 133602945179827)) (lf 52232641470487) (lf 3244315) (lf 1098953083654619144))) (node (node (node (lf 1216014783430770703) (lf 1107962482066833420) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015911211163) (lf 93465468256298) (lf 105015911211163) (lf 105015911211163)) (lf 106390194915959185433296928) (lf 3277179)) (node (node (lf 855771350710796430) (lf 1062927584767868942) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166964805) (lf 945863681269973060) (lf 48933166964805) (lf 48933166964805)) (lf 16846315731) (lf 5460866824533992112136)) (node (node (lf 97318390292645) (lf 1098959680724385812) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432137) (lf 1098993765584846930) (lf 14027432137) (lf 14027432137)) (lf 69827243729007) (lf 8707628889501600137224)) (node (node (lf 134702322573477) (lf 1098962979258941466) (lf 134702322573477) (lf 134702322573477)) (lf 5973385241) (lf 3326251) (lf 6272559594774731063308))) (node (node (node (lf 1243039680132456452) (lf 693632412638461966) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1548475) (lf 1098971775352242218) (lf 1548475) (lf 1548475)) (lf 16443547813) (lf 6862972508620426952734)) (node (node (lf 1026919682631073957) (lf 8707556838504631844884) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1053962173398221003) (lf 111057654333510) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9298276040563618382004) (lf 6272532570977943535624)) (node (node (lf 1433647) (lf 9076563778673043652630) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1126029657402884204) (lf 48933972369477) (lf 48933972369477)) (lf 3162371) (lf 9002893888271801679880)) (node (node (lf 30239992635415) (lf 1098962979259269146) (lf 30239992635415) (lf 30239992635415)) (lf 67626072694859) (lf 3522881) (lf 738667309400621068)))) (node (node (node (node (lf 1237129) (lf 882782499758440460) (lf 1237129) (lf 1237129)) (node (lf 3825541145) (lf 945846089083928612) (lf 3825541145) (lf 3825541145)) (lf 9224371956933029609626) (lf 3342675)) (node (node (lf 828746454143238280) (lf 9002812826777043746830) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325151) (lf 7748542335944778924082) (lf 17114325151) (lf 17114325151)) (lf 16846250155) (lf 9150512904345811009594)) (node (node (lf 101716168335525) (lf 9076599806370551054356) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323589) (lf 1126029657402867782) (lf 130306155323589) (lf 130306155323589)) (lf 69827377979451) (lf 666607519023661064)) (node (node (lf 11879702673) (lf 1062931982814380054) (lf 11879702673) (lf 11879702673)) (lf 134704738771093) (lf 3293455) (lf 9002956938666584981512))) (node (node (node (lf 9887797121270329483268) (lf 8707809035685718540300) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638576115739) (lf 801734196858339370) (lf 34638576115739) (lf 34638576115739)) (lf 6376087631) (lf 3178869)) (node (node (lf 14832328845) (lf 909805197436993550) (lf 14832328845) (lf 14832328845)) (node (lf 1459212463857246212) (lf 909834881834991684) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 62129856700463) (lf 1126007667640188996)) (node (node (lf 128655344107691) (lf 7748542319452104507412) (lf 128655344107691) (lf 128655344107691)) (node (lf 100949364644900102929432590) (lf 1062960570116702282) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727732084845) (lf 693629116385280008)) (node (node (lf 133053390684339) (lf 9002812833374113513498) (lf 133053390684339) (lf 133053390684339)) (lf 65426780905495) (lf 3359007) (lf 9224470989938833129480))) (node (node (node (lf 11745353871) (lf 9224479999337111142412) (lf 11745353871) (lf 11745353871)) (node (lf 138001260109995) (lf 1107978974740922410) (lf 138001260109995) (lf 138001260109995)) (lf 1810649) (lf 3416479)) (node (node (lf 270367) (lf 1125977980356378638) (lf 270367) (lf 270367)) (node (lf 57729259970569) (lf 1107993268392362052) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 7231754255613330292744)) (node (node (lf 95119232770189) (lf 693636810684973078) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855378520966094717072) (lf 9224480037820018114642) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153061709118619870) (lf 9224137723566407106568)) (node (node (lf 134702591025301) (lf 945840591123136538) (lf 134702591025301) (lf 134702591025301)) (lf 16711885015) (lf 3162419) (lf 666609717644263436))) (node (node (node (lf 1237015) (lf 7231862345302922264590) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 9003074050948594499626) (lf 16980091061) (lf 16980091061)) (lf 974953) (lf 7600896314765679738910)) (node (node (lf 1368103) (lf 9224065672569438814228) (lf 1368103) (lf 1368103)) (node (lf 128657491869899) (lf 1107996566926999622) (lf 128657491869899) (lf 128657491869899)) (lf 2023543) (lf 7748272096877392019464)) (node (node (lf 91277957943850287122169894) (lf 882787997719232534) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 1126035154961088622) (lf 46734814781461) (lf 46734814781461)) (lf 3260675) (lf 945830694041993224)) (node (node (lf 135802102669491) (lf 747687702794911780) (lf 135802102669491) (lf 135802102669491)) (lf 104576584825608357357961242) (lf 3293509) (lf 9002749775282748817420))))) (node (node (node (node (node (lf 872488965) (lf 8707610877302113878028) (lf 872488965) (lf 872488965)) (node (lf 135801968418967) (lf 882795691616272420) (lf 135801968418967) (lf 135801968418967)) (lf 122610245066955) (lf 3244363)) (node (node (lf 1252047977422454807) (lf 7231889366900686536718) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309039) (lf 1125993373519167530) (lf 4228309039) (lf 4228309039)) (lf 909351) (lf 8043708244528061857822)) (node (node (lf 12282306727) (lf 765693305211404308) (lf 12282306727) (lf 12282306727)) (node (lf 42336231399437) (lf 1098993765584617542) (lf 42336231399437) (lf 42336231399437)) (lf 1117028513516011702) (lf 9076437670186895654920)) (node (node (lf 96218744414351) (lf 82470351978518) (lf 96218744414351) (lf 96218744414351)) (lf 119311307530437) (lf 3350935) (lf 1107960283043250184))) (node (node (node (lf 40134926082057) (lf 945832893065248780) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622839) (lf 765703203097755686) (lf 16711622839) (lf 16711622839)) (lf 8389369941) (lf 3440993)) (node (node (lf 50031738740763) (lf 9076680867865308987406) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 9076743938051301589042) (lf 1564857) (lf 1564857)) (lf 1639378441600868396) (lf 765686712101060616)) (node (node (lf 1400875) (lf 882786898207604756) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1126034055449444422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204713140411) (lf 6272568599774962565128)) (node (node (lf 16174686377) (lf 9224470997635414523926) (lf 16174686377) (lf 16174686377)) (lf 9003002018649834406036) (lf 3162391) (lf 1098953083654569992))) (node (node (node (lf 25840603766799) (lf 76973196771340) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924883483) (lf 8707746001783609655338) (lf 67623924883483) (lf 67623924883483)) (lf 14967070879) (lf 3424633)) (node (node (lf 120956615032972) (lf 945833994456023054) (lf 120956615032972) (lf 120956615032972)) (node (lf 125358554284229) (lf 1098986069003124804) (lf 125358554284229) (lf 125358554284229)) (lf 16577896691) (lf 129749620408353)) (node (node (lf 24741897609229) (lf 9002956945263654748180) (lf 24741897609229) (lf 24741897609229)) (node (lf 122059683872910) (lf 9224480033421971603530) (lf 122059683872910) (lf 122059683872910)) (lf 139105067180221) (lf 738665112659066888)) (node (node (lf 64324987412517) (lf 9076680874462378754074) (lf 64324987412517) (lf 64324987412517)) (lf 999917878962176150) (lf 3211559) (lf 639588117598289932))) (node (node (node (lf 936828446616682632) (lf 7748299121773691174926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227824150619963546) (lf 945849387216158762) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990885) (lf 6862900443329807499280)) (node (node (lf 29140078338053) (lf 675621315348185108) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 1098986069003452484) (lf 50033081294923) (lf 50033081294923)) (lf 1675407238955171892) (lf 8707493781512778776584)) (node (node (lf 97318390243469) (lf 738672806958759958) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823505596499) (lf 134148204118120) (lf 185823505596499) (lf 185823505596499)) (lf 1056893) (lf 9002812823478508863496)) (node (node (lf 9002857885867424759956) (lf 1098962979259219994) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16711885001) (lf 3326259) (lf 675616916899020812)))) (node (node (node (node (lf 1409392645) (lf 765688909446594572) (lf 1409392645) (lf 1409392645)) (node (lf 9076626847213796245654) (lf 90166933372964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 138003407855819) (lf 3457357)) (node (node (lf 14429708439) (lf 8707628892800135020558) (lf 14429708439) (lf 14429708439)) (node (lf 12819325087) (lf 909824986230341682) (lf 12819325087) (lf 12819325087)) (lf 8121098345) (lf 9298059832039456702516)) (node (node (lf 22542605918217) (lf 765693307895758868) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 7382827078) (lf 114912724082885) (lf 114912724082885)) (lf 113643749955258445145505848) (lf 6567707497755597504520)) (node (node (lf 3288719405) (lf 1107967979624644630) (lf 3288719405) (lf 3288719405)) (lf 134705007206611) (lf 3211529) (lf 8707773004689676255240))) (node (node (node (lf 11342651529) (lf 1098955282677547020) (lf 11342651529) (lf 11342651529)) (node (lf 12416524441) (lf 1098969576328708134) (lf 12416524441) (lf 12416524441)) (lf 1810651) (lf 3457383)) (node (node (lf 1270064576834289691) (lf 78072305467406) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515697) (lf 1098976173398753330) (lf 1515697) (lf 1515697)) (lf 9298240007368016167116) (lf 76974471839756)) (node (node (lf 163831125229611) (lf 945837291111759892) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535523139599) (lf 945866979804856394) (lf 44535523139599) (lf 44535523139599)) (lf 9372081034555501134042) (lf 8707538817509052563464)) (node (node (lf 168229171789875) (lf 8707628899397204787226) (lf 168229171789875) (lf 168229171789875)) (lf 1761367) (lf 3408153) (lf 9003074032256896827400))) (node (node (node (lf 1215997190170869775) (lf 9003074034455920082956) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 138001394393259) (lf 9224254835848416624682) (lf 138001394393259) (lf 138001394393259)) (lf 17114587343) (lf 3187075)) (node (node (lf 1302559) (lf 1098956382189453326) (lf 1302559) (lf 1302559)) (node (lf 5839118407) (lf 909834883848290372) (lf 5839118407) (lf 5839118407)) (lf 16846348531) (lf 135247849635873)) (node (node (lf 33538124849165) (lf 1062930883302752276) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448521) (lf 1126015363751673938) (lf 14027448521) (lf 14027448521)) (lf 9445872513900345000124) (lf 7453250292487068925960)) (node (node (lf 101716973740181) (lf 84669375234074) (lf 101716973740181) (lf 101716973740181)) (lf 5973401685) (lf 3244331) (lf 9002650696090946486284))) (node (node (node (lf 1243022086067363844) (lf 7453160223793056235534) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8389107765) (lf 9076743933653255077930) (lf 8389107765) (lf 8389107765)) (lf 15906676933) (lf 7600770210677578252312)) (node (node (lf 99517413531813) (lf 6567734525950431543316) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 9224471022924181962820) (lf 120410416455883) (lf 120410416455883)) (lf 139104664330421) (lf 9224002615577585745928)) (node (node (lf 130303739076749) (lf 765694407004733462) (lf 130303739076749) (lf 130303739076749)) (node (lf 133055538430163) (lf 1126035154961088616) (lf 133055538430163) (lf 133055538430163)) (lf 2105597) (lf 882780300735184904)) (node (node (lf 1499191) (lf 9003074042152501477402) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3408193) (lf 693631315408535564)))) (node (node (node (node (lf 4630683653) (lf 801717704183922700) (lf 4630683653) (lf 4630683653)) (node (lf 3825655833) (lf 1125990074983956516) (lf 3825655833) (lf 3825655833)) (lf 9224371956933029675210) (lf 3227987)) (node (node (lf 13745439023113) (lf 801718803695550478) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 97863917420594) (lf 17114325175) (lf 17114325175)) (lf 15906726091) (lf 7896044233139708969014)) (node (node (lf 57727112224777) (lf 7453286327881157722132) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 129749754937414) (lf 112713566560397) (lf 112713566560397)) (lf 1153058410315055288) (lf 7748299118475156291592)) (node (node (lf 3288670225) (lf 1062931982680129558) (lf 3288670225) (lf 3288670225)) (lf 134704470319253) (lf 3293453) (lf 9224281838754483224584))) (node (node (node (lf 1155085) (lf 909804097522712588) (lf 1155085) (lf 1155085)) (node (lf 33539064487963) (lf 1062940778773151782) (lf 33539064487963) (lf 33539064487963)) (lf 16980353229) (lf 3285391)) (node (node (lf 10403094669) (lf 1107963581578133518) (lf 10403094669) (lf 10403094669)) (node (lf 46734412128261) (lf 1098976173398802482) (lf 46734412128261) (lf 46734412128261)) (lf 9298226494919463764140) (lf 93465870680097)) (node (node (lf 102266259734699) (lf 1098959680724058132) (lf 102266259734699) (lf 102266259734699)) (node (lf 52232104534031) (lf 1098989367538286666) (lf 52232104534031) (lf 52232104534031)) (lf 9298289549712696230074) (lf 693629114103578632)) (node (node (lf 102266796671155) (lf 801725400765317146) (lf 102266796671155) (lf 102266796671155)) (lf 65426781003847) (lf 3277083) (lf 1107960283043577864))) (node (node (node (lf 11745239183) (lf 1125976880844750860) (lf 11745239183) (lf 11745239183)) (node (lf 138001528610987) (lf 1062942977796128810) (lf 138001528610987) (lf 138001528610987)) (lf 1827037) (lf 3309947)) (node (node (lf 999886538786652302) (lf 9003074035555431710734) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259987013) (lf 1062957271447568452) (lf 57729259987013) (lf 57729259987013)) (lf 16846315699) (lf 5534653800828964536328)) (node (node (lf 97318390292621) (lf 1107966880113344532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948557) (lf 1108000964973805650) (lf 16174948557) (lf 16174948557)) (lf 140204578889951) (lf 765686710825992200)) (node (node (lf 134702322573461) (lf 1107970178647900186) (lf 134702322573461) (lf 134702322573461)) (lf 8120901657) (lf 3391789) (lf 7231790286609372577804))) (node (node (node (lf 117110136316053) (lf 693632414920163342) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 1107978974741200938) (lf 16980091067) (lf 16980091067)) (lf 15369543845) (lf 9371729702649489375262)) (node (node (lf 125355869667493) (lf 693635713857699860) (lf 125355869667493) (lf 125355869667493)) (node (lf 119860593524939) (lf 1062960569982206022) (lf 119860593524939) (lf 119860593524939)) (lf 9150688575524852891828) (lf 7231763262812585050120)) (node (node (lf 25841409253391) (lf 801723201742061590) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 9224471044914414518380) (lf 48933972369429) (lf 48933972369429)) (lf 3187075) (lf 9076680864566774104072)) (node (node (lf 65424633258007) (lf 1107970178648227866) (lf 65424633258007) (lf 65424633258007)) (lf 50033349713947) (lf 3178821) (lf 7748371178268217606156)))) (node (node (node (node (lf 1368201) (lf 8707745985290935238668) (lf 1368201) (lf 1368201)) (node (lf 8120639513) (lf 1062939679261524004) (lf 8120639513) (lf 8120639513)) (lf 9224362949183415074970) (lf 3391829)) (node (node (lf 972861642219094152) (lf 882783596988366862) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9371806279240076607646) (lf 909824988646293554) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15772246187) (lf 8855419042361449857082)) (node (node (lf 92919941079177) (lf 9224173758960495902740) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 134148204118086) (lf 130306960629957) (lf 130306960629957)) (lf 68727731871803) (lf 9002677715489687502856)) (node (node (lf 16174686383) (lf 9003074039953478221846) (lf 16174686383) (lf 16174686383)) (lf 134705007206597) (lf 3178773) (lf 9076743914961557405704))) (node (node (node (lf 1207006484530044932) (lf 945832894944395276) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 67624193450035) (lf 8707664936990316838954) (lf 67624193450035) (lf 67624193450035)) (lf 6376054815) (lf 3277173)) (node (node (lf 12684796045) (lf 9002920913168100835342) (lf 12684796045) (lf 12684796045)) (node (lf 117111747322053) (lf 945863679390826564) (lf 117111747322053) (lf 117111747322053)) (lf 62129856946281) (lf 111055641034785)) (node (node (lf 128655344124075) (lf 909808495569223700) (lf 128655344124075) (lf 128655344124075)) (node (lf 122059751022794) (lf 1098989367538335818) (lf 122059751022794) (lf 122059751022794)) (lf 68727732084829) (lf 8707556831907562078216)) (node (node (lf 133053390700723) (lf 9224173762259030786074) (lf 133053390700723) (lf 133053390700723)) (lf 135804250415315) (lf 3178789) (lf 9224479997138087886856))) (node (node (node (lf 113811198828687) (lf 6051198666989325418510) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001260109979) (lf 1125993373518839850) (lf 138001260109979) (lf 138001260109979)) (lf 1810641) (lf 3383707)) (node (node (lf 270361) (lf 9076897040647423164430) (lf 270361) (lf 270361)) (node (lf 114362699776136) (lf 1126007667170279492) (lf 114362699776136) (lf 114362699776136)) (lf 68727329169461) (lf 630578719320277000)) (node (node (lf 130303739125925) (lf 693636812966674454) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 129749754937448) (lf 1728595) (lf 1728595)) (lf 1153061709118619838) (lf 7231925392399170682888)) (node (node (lf 103915996881045) (lf 8707809043382299934746) (lf 103915996881045) (lf 103915996881045)) (lf 14564384921) (lf 3195187) (lf 8707529812508821061644))) (node (node (node (lf 47830836387863) (lf 738668408912248846) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548461) (lf 9076861027243566923818) (lf 1548461) (lf 1548461)) (lf 860231) (lf 7896044219945569435678)) (node (node (lf 3691323431) (lf 7231862348601457147924) (lf 3691323431) (lf 3691323431)) (node (lf 1679437) (lf 1126010965704917062) (lf 1679437) (lf 1679437)) (lf 136905775308983) (lf 639585920856735752)) (node (node (lf 91277957943850287122137102) (lf 9002893895968383074326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 64327135158293) (lf 3285391) (lf 74773770584072)) (node (node (lf 135802102669479) (lf 747687705076613156) (lf 135802102669479) (lf 135802102669479)) (lf 121510733439179) (lf 3342661) (lf 6567788564747913576460))))) (node (node (node (node (node (lf 1409359877) (lf 7231889365801174908940) (lf 1409359877) (lf 1409359877)) (node (lf 135802505322663) (lf 882795693897973796) (lf 135802505322663) (lf 135802505322663)) (lf 138003676356819) (lf 3260747)) (node (node (lf 1252047979033067543) (lf 765690006676520974) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228243487) (lf 882803388197666866) (lf 4228243487) (lf 4228243487)) (lf 974919) (lf 9298086841542593069086)) (node (node (lf 12282355879) (lf 7748398204264028389396) (lf 12282355879) (lf 12282355879)) (node (lf 59928551710733) (lf 1108000964973576262) (lf 59928551710733) (lf 59928551710733)) (lf 1144050661371592886) (lf 9224011622776840503304)) (node (node (lf 105015105904783) (lf 1062931982679851030) (lf 105015105904783) (lf 105015105904783)) (lf 134704738771155) (lf 3449251) (lf 1125974681821167624))) (node (node (node (lf 9740205143287027277828) (lf 76972793839628) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416622761) (lf 765703203500408870) (lf 12416622761) (lf 12416622761)) (lf 14832853205) (lf 3514795)) (node (node (lf 155035032076315) (lf 9224254820455253835790) (lf 155035032076315) (lf 155035032076315)) (node (lf 1564849) (lf 9224317890641246437426) (lf 1564849) (lf 1564849)) (lf 1639371844329504812) (lf 74771488579592)) (node (node (lf 32438747504683) (lf 9002893894868871446548) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854107422429315212) (lf 1126035154961088582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139105067032763) (lf 7231799291609604079624)) (node (node (lf 1466419) (lf 738675005982015514) (lf 1466419) (lf 1466419)) (lf 9002984002601856041108) (lf 3211543) (lf 1107960283043528712))) (node (node (node (lf 43432789811215) (lf 1107962482066784268) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916399648939) (lf 882798992835510314) (lf 103916399648939) (lf 103916399648939)) (lf 14967038159) (lf 3449251)) (node (node (lf 120958896783508) (lf 9002956941965119864846) (lf 120958896783508) (lf 120958896783508)) (node (lf 125358554316997) (lf 1107993268392083524) (lf 125358554316997) (lf 125358554316997)) (lf 16846332147) (lf 7382548513)) (node (node (lf 59926403964965) (lf 9076743921558627172372) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 1062964968028962898) (lf 7583965263) (lf 7583965263)) (lf 139104664527069) (lf 747672309632122888)) (node (node (lf 64324987412501) (lf 9224254827052323602458) (lf 64324987412501) (lf 64324987412501)) (lf 1108004270019068054) (lf 3424553) (lf 7748272099076415275020))) (node (node (node (lf 936845489248256136) (lf 666610817558544398) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9224218816401005428890) (lf 8707809052178392956970) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1990891) (lf 7896044212248988041232)) (node (node (lf 1315075283132653572) (lf 9002686729286012026900) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 181424653697099) (lf 1107993268392411204) (lf 181424653697099) (lf 181424653697099)) (lf 139104933028053) (lf 630578722004631560)) (node (node (lf 130304007577765) (lf 738672809240461334) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410953392339) (lf 135247849963624) (lf 120410953392339) (lf 120410953392339)) (lf 1056889) (lf 882780298453483528)) (node (node (lf 9002839869819446395028) (lf 1107970178648178714) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14564270233) (lf 3522871) (lf 9002686724887965515788)))) (node (node (node (node (lf 2483134469) (lf 765688909849247756) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 1062939679261245476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 120410684874907) (lf 3359055)) (node (node (lf 118209782210711) (lf 765690009360875534) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 945853783786176562) (lf 17114325179) (lf 17114325179)) (lf 8121032745) (lf 7822338320538517733428)) (node (node (lf 57727112241189) (lf 9002776801278559600660) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 134148204068934) (lf 114912724082829) (lf 114912724082829)) (lf 136905775554777) (lf 7231790284410349322248)) (node (node (lf 3288719377) (lf 1125982378402562070) (lf 3288719377) (lf 3288719377)) (lf 121510330785941) (lf 3326217) (lf 909801898902110216))) (node (node (node (lf 13490135177) (lf 1107962482066505740) (lf 13490135177) (lf 13490135177)) (node (lf 16711622825) (lf 1107976775717666854) (lf 16711622825) (lf 16711622825)) (lf 14832804045) (lf 3178861)) (node (node (lf 14698373275) (lf 1062927584633339918) (lf 14698373275) (lf 14698373275)) (node (lf 1153025970829459632) (lf 1107983372787712050) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 9298240007368016167084) (lf 882798994110578730)) (node (node (lf 102816082665643) (lf 81370840350740) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232104534087) (lf 9076743951245441122378) (lf 52232104534087) (lf 52232104534087)) (lf 9372081034555501134010) (lf 675614718278418440)) (node (node (lf 168229171806259) (lf 765696606430642202) (lf 168229171806259) (lf 168229171806259)) (lf 48934106587207) (lf 3424537) (lf 9076861008551869251592))) (node (node (node (lf 1216014782356914191) (lf 9224434963340837355532) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 105015911276715) (lf 909820588183830570) (lf 105015911276715) (lf 105015911276715)) (lf 14966972575) (lf 3219847)) (node (node (lf 17044242358287) (lf 1107963581578412046) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 909834884250943556) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16577880275) (lf 17247879272)) (node (node (lf 59926403915789) (lf 9003074038853966594068) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 1062964968163213394) (lf 16174948559) (lf 16174948559)) (lf 9445872513899808129212) (lf 7748398197666958622728)) (node (node (lf 103915996995749) (lf 1062934181703106586) (lf 103915996995749) (lf 103915996995749)) (lf 5973401625) (lf 3260715) (lf 9076437672385918910476))) (node (node (node (lf 1243039678253408260) (lf 675618016410648590) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12685107381) (lf 1062942977796407338) (lf 12685107381) (lf 12685107381)) (lf 15906676901) (lf 8043492068447412797464)) (node (node (lf 125906229502117) (lf 7231817312605183361044) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 9224480030123436720196) (lf 129206509478091) (lf 129206509478091)) (lf 9298276040563618513108) (lf 5460875831733246869512)) (node (node (lf 8707709976289488486540) (lf 8707628897198181531670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 133055538446547) (lf 1099008059236008044) (lf 133055538446547) (lf 133055538446547)) (lf 2105593) (lf 8707745983091911983112)) (node (node (lf 31339772796951) (lf 9076861018447473901594) (lf 31339772796951) (lf 31339772796951)) (lf 51133398278171) (lf 3440961) (lf 8707556834106585333772)))) (node (node (node (node (lf 4630814725) (lf 801717706465624076) (lf 4630814725) (lf 4630814725)) (node (lf 8120639543) (lf 909817291662245924) (lf 8120639543) (lf 8120639543)) (lf 8191345281055680184474) (lf 3277139)) (node (node (lf 84628054252200188107210772) (lf 7453286324582622838798) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226783) (lf 1098976173398474802) (lf 12819226783) (lf 12819226783)) (lf 15906726059) (lf 7896134307331279798330)) (node (node (lf 89464347826477860678582280) (lf 8707664924895688933396) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121509793849485) (lf 1099008059235991622) (lf 121509793849485) (lf 121509793849485)) (lf 1153058410180837560) (lf 666607518621007880)) (node (node (lf 11879702701) (lf 82470754910230) (lf 11879702701) (lf 11879702701)) (lf 134704738771141) (lf 3211535) (lf 945830695518486536))) (node (node (node (lf 1206988890464952324) (lf 909804097925365772) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 67624059232307) (lf 91266847932454) (lf 67624059232307) (lf 67624059232307)) (lf 1810637) (lf 3375473)) (node (node (lf 14832328853) (lf 1125977980356050958) (lf 14832328853) (lf 14832328853)) (node (lf 1459208065542299652) (lf 1107983372787761202) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 9298240007367613317292) (lf 93467146305578)) (node (node (lf 1053944579064430763) (lf 1107966880113016852) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 61028197556239) (lf 1107996566927245386) (lf 61028197556239) (lf 61028197556239)) (lf 9372076526007534436538) (lf 7453178234893030866952)) (node (node (lf 1089973376620331187) (lf 7748434236359582302234) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 47834326425623) (lf 3293467) (lf 1125974681821495304))) (node (node (node (lf 13892722831) (lf 9076897039547911536652) (lf 13892722831) (lf 13892722831)) (node (lf 138001528610971) (lf 93465870909482) (lf 138001528610971) (lf 138001528610971)) (lf 1827033) (lf 3342715)) (node (node (lf 999903581552459918) (lf 1098956382189502478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 40136939708425) (lf 107759522349124) (lf 40136939708425) (lf 40136939708425)) (lf 16309182643) (lf 6051162634893771505672)) (node (node (lf 130304007577771) (lf 1125981278891261972) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948553) (lf 1126015363751723090) (lf 16174948553) (lf 16174948553)) (lf 140204578889919) (lf 9002776794681489833992)) (node (node (lf 101716973625493) (lf 1125984577425817626) (lf 101716973625493) (lf 101716973625493)) (lf 14564384981) (lf 3359023) (lf 666609715362562060))) (node (node (node (lf 14295670933) (lf 693632415322816526) (lf 14295670933) (lf 14295670933)) (node (lf 12685058221) (lf 1125993373519118378) (lf 12685058221) (lf 12685058221)) (lf 1099008066820014244) (lf 7896026205547059920926)) (node (node (lf 125356406538405) (lf 9002704743684521541652) (lf 125356406538405) (lf 125356406538405)) (node (lf 128656686547147) (lf 111058056986694) (lf 128656686547147) (lf 128656686547147)) (lf 9298262528114529304756) (lf 639585918575034376)) (node (node (lf 34637770743823) (lf 801723204426416150) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132995624981) (lf 1108019656671527022) (lf 51132995624981) (lf 51132995624981)) (lf 3195139) (lf 9224254817156718952456)) (node (node (lf 93696104730989123407757334) (lf 1125984577426145306) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 67626072694811) (lf 3227973) (lf 738667311682322444)))) (node (node (node (node (lf 1368207) (lf 9002893890470824935436) (lf 1368207) (lf 1368207)) (node (lf 12416639157) (lf 90167336304676) (lf 12416639157) (lf 12416639157)) (lf 9224371956382669815962) (lf 3391835)) (node (node (lf 972878684850667656) (lf 882783599270068238) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499769) (lf 9076707909254282559538) (lf 499769) (lf 499769)) (lf 1126029664986939562) (lf 9150566947541339553850)) (node (node (lf 97318121808009) (lf 882786895523250196) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793800333) (lf 135247849963590) (lf 121509793800333) (lf 121509793800333)) (lf 1702429936701104186) (lf 9076464691784659927048)) (node (node (lf 11879686313) (lf 1098960780236013590) (lf 11879686313) (lf 11879686313)) (lf 121510330671253) (lf 3277077) (lf 9224317867551502254088))) (node (node (node (lf 13758734477) (lf 9002956940865608237068) (lf 13758734477) (lf 13758734477)) (node (lf 32439015923739) (lf 882798990151155754) (lf 32439015923739) (lf 32439015923739)) (lf 14967070935) (lf 3309941)) (node (node (lf 14832279693) (lf 9076707889463073259534) (lf 14832279693) (lf 14832279693)) (node (lf 1026937276964864197) (lf 107759119417412) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 111225898279995991730552880) (lf 111059332055110)) (node (node (lf 1417261) (lf 909808495971876884) (lf 1417261) (lf 1417261)) (node (lf 999913480378728590) (lf 1107996566927294538) (lf 999913480378728590) (lf 999913480378728590)) (lf 114852675792889672121417788) (lf 7231862342004387381256)) (node (node (lf 1482805) (lf 882790194058133530) (lf 1482805) (lf 1482805)) (lf 135804653068499) (lf 3260709) (lf 6051171644292049518604))) (node (node (node (lf 1187857) (lf 6567707501054132387854) (lf 1187857) (lf 1187857)) (node (lf 138001260044443) (lf 7748542331546732412970) (lf 138001260044443) (lf 138001260044443)) (lf 1777873) (lf 5829855753602429288464)) (node (node (lf 270353) (lf 9224470993237368012814) (lf 270353) (lf 270353)) (node (lf 118760746287240) (lf 1062957271581818948) (lf 118760746287240) (lf 118760746287240)) (lf 1675407239156768852) (lf 7453115184498247565320)) (node (node (lf 103915460059277) (lf 8707556839604143472662) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033618231379) (lf 1099008059235991656) (lf 50033618231379) (lf 50033618231379)) (lf 1153061709118423230) (lf 801715505160667144)) (node (node (lf 134702859460773) (lf 945840591525789722) (lf 134702859460773) (lf 134702859460773)) (lf 14564368585) (lf 3227955) (lf 666609718046916620))) (node (node (node (lf 47832447000599) (lf 738668411193950222) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 9224434979833511772202) (lf 16980091053) (lf 16980091053)) (lf 860199) (lf 9297996769550045495326)) (node (node (lf 1324087980348211239) (lf 738671707447132180) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535388921925) (lf 115455700910150) (lf 44535388921925) (lf 44535388921925)) (lf 140204310192311) (lf 8707502788712033533960)) (node (node (lf 97318524510375) (lf 9224254824853300346902) (lf 97318524510375) (lf 97318524510375)) (lf 64327403610181) (lf 3293443) (lf 1062924286098456584)) (node (node (lf 105015642841255) (lf 765702101304426532) (lf 105015642841255) (lf 105015642841255)) (lf 138003542139091) (lf 3342663) (lf 7231871351402665394188))))) (node (node (node (node (node (lf 2483101701) (lf 765688907164893196) (lf 2483101701) (lf 2483101701)) (node (lf 135801968320663) (lf 9224254832549881741348) (lf 135801968320663) (lf 135801968320663)) (lf 138003676356811) (lf 3293515)) (node (node (lf 1252047979033116695) (lf 7748398200965493506062) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 882803390479368242) (lf 12819325111) (lf 12819325111)) (lf 581671) (lf 9371873817837565493278)) (node (node (lf 100067236446375) (lf 765693307493105684) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551661581) (lf 1126015363751493702) (lf 59928551661581) (lf 59928551661581)) (lf 1144050111280234678) (lf 6051198663690790535176)) (node (node (lf 855780697969082534) (lf 82470754631702) (lf 855780697969082534) (lf 855780697969082534)) (lf 119311307530389) (lf 3547567) (lf 7748542312855034740744))) (node (node (node (lf 9740205152083120300036) (lf 1062926485121712140) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12416622745) (lf 91266445000742) (lf 12416622745) (lf 12416622745)) (lf 14832853197) (lf 3539297)) (node (node (lf 155037179559963) (lf 909805195021041678) (lf 155037179559963) (lf 155037179559963)) (node (lf 1548473) (lf 1062947375842918450) (lf 1548473) (lf 1548473)) (lf 1639378441399271468) (lf 74775448305672)) (node (node (lf 163830319906859) (lf 9076680871163843870740) (lf 163830319906859) (lf 163830319906859)) (node (lf 8707854109071898083468) (lf 945866979402203210) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204578791611) (lf 675614715594063880)) (node (node (lf 32439284441139) (lf 765696603746287642) (lf 32439284441139) (lf 32439284441139)) (lf 9003002017000365523092) (lf 3277079) (lf 1125974681821446152))) (node (node (node (lf 43433863553039) (lf 1125976880844701708) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393267) (lf 9002893906963499352106) (lf 138001394393267) (lf 138001394393267)) (lf 17114587351) (lf 3506553)) (node (node (lf 120958896783500) (lf 1062927584633618446) (lf 120958896783500) (lf 120958896783500)) (node (lf 5302198343) (lf 1126007667170000964) (lf 5302198343) (lf 5302198343)) (lf 16443662547) (lf 8657944646)) (node (node (lf 59926403964941) (lf 81371243282452) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448841) (lf 115456103743570) (lf 5436448841) (lf 5436448841)) (lf 9445872513900345131228) (lf 7231889363602151653384)) (node (node (lf 64324987297813) (lf 909811792090808346) (lf 64324987297813) (lf 64324987297813)) (lf 1108007568621101206) (lf 3457321) (lf 639588119879991308))) (node (node (node (lf 1220629) (lf 9002677718788222386190) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 945849387618811946) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16242262244) (lf 7600977371862391160848)) (node (node (lf 1315079681179164676) (lf 9076473705580984451092) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 181425459003467) (lf 1126007667170328644) (lf 181425459003467) (lf 181425459003467)) (lf 136905641205941) (lf 9002641686692668473352)) (node (node (lf 103915460010125) (lf 7231889371298733047830) (lf 103915460010125) (lf 103915460010125)) (node (lf 119861130461395) (lf 137447141654632) (lf 119861130461395) (lf 119861130461395)) (lf 1056881) (lf 7453367386077380771848)) (node (node (lf 9002857884217955877012) (lf 1125984577426096154) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16711884953) (lf 3350935) (lf 6272586616372495335436)))) (node (node (node (node (lf 4630618117) (lf 9002776796880513089548) (lf 4630618117) (lf 4630618117)) (node (lf 3825655861) (lf 90167336026148) (lf 3825655861) (lf 3825655861)) (lf 138003407855771) (lf 3162451)) (node (node (lf 963870386419859607) (lf 9002776797980024717326) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292335) (lf 97863514767410) (lf 12819292335) (lf 12819292335)) (lf 66527500509225) (lf 9298086853637220974644)) (node (node (lf 26940786647049) (lf 9076563777573532024852) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 135247849914438) (lf 121509793849541) (lf 121509793849541)) (lf 136905775554745) (lf 666607516339306504)) (node (node (lf 7583703087) (lf 909809595483504662) (lf 7583703087) (lf 7583703087)) (lf 134704470319301) (lf 3178765) (lf 9002920909869565952008))) (node (node (node (lf 110512261177481) (lf 1125976880844423180) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622809) (lf 1125991174495584294) (lf 16711622809) (lf 16711622809)) (lf 16980353237) (lf 3309933)) (node (node (lf 120409073901723) (lf 78072708120590) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 9003074055346641010738) (lf 1613893) (lf 1613893)) (lf 8855504637150434525356) (lf 93463186325537)) (node (node (lf 129204361732267) (lf 1062930883168223252) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556295) (lf 1062960569982451786) (lf 61028197556295) (lf 61028197556295)) (lf 9372081034555501002938) (lf 6272586614173472079880)) (node (node (lf 102816619602099) (lf 9002776804577094483994) (lf 102816619602099) (lf 102816619602099)) (lf 48934106587159) (lf 3490073) (lf 9224434961141814099976))) (node (node (node (lf 1216014783430656015) (lf 1098955282677874700) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 138001528610995) (lf 945849385739665450) (lf 138001528610995) (lf 138001528610995)) (lf 17114587295) (lf 3244411)) (node (node (lf 86441664369572614550798358) (lf 1125977980356329486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 8707809066472044118084) (lf 1646665) (lf 1646665)) (lf 16577880243) (lf 5239505895649074839560)) (node (node (lf 90673421238059478307651596) (lf 9224434967738883866644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448465) (lf 9003074072938827055186) (lf 14027448465) (lf 14027448465)) (lf 9445872510601273245884) (lf 765686710423339016)) (node (node (lf 99517816152213) (lf 84669777887258) (lf 99517816152213) (lf 99517816152213)) (lf 5973385289) (lf 3309867) (lf 6051198665889813790732))) (node (node (node (lf 10182981059645284720644) (lf 675618016813301774) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107373) (lf 93465871188010) (lf 12685107373) (lf 12685107373)) (lf 16443547845) (lf 7600842268271616311320)) (node (node (lf 98967590600869) (lf 693635711173345300) (lf 98967590600869) (lf 98967590600869)) (node (lf 129207314800843) (lf 945866977925742662) (lf 129207314800843) (lf 129207314800843)) (lf 9298276040563618513076) (lf 6051171642093026263048)) (node (node (lf 8707709976289488437388) (lf 765694407407386646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 1108015258624966764) (lf 1744981) (lf 1744981)) (lf 2105585) (lf 882780301137838088)) (node (node (lf 34638307680279) (lf 9224434971037418749978) (lf 34638307680279) (lf 34638307680279)) (lf 52232909905995) (lf 3473729) (lf 7231862344203410636812)))) (node (node (node (node (lf 1171593) (lf 882782497476739084) (lf 1171593) (lf 1171593)) (node (lf 8120639541) (lf 8707809048879858073636) (lf 8120639541) (lf 8120639541)) (lf 9224371956933029675162) (lf 3293523)) (node (node (lf 84628054252200188107194376) (lf 801718806379905038) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 1125997771565350962) (lf 17114325167) (lf 17114325167)) (lf 16846250187) (lf 8043708259921224646714)) (node (node (lf 97318121824421) (lf 801722104914788372) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 1108015258624950342) (lf 130305886871693) (lf 130305886871693)) (lf 2056315) (lf 8707529810309797806088)) (node (node (lf 11879702697) (lf 1098960780235964438) (lf 11879702697) (lf 11879702697)) (lf 119311307415701) (lf 3244303) (lf 8707809033486695284744))) (node (node (node (lf 1207006482650996740) (lf 945832894541742092) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 34638576115755) (lf 1098969576328986662) (lf 34638576115755) (lf 34638576115755)) (lf 2072797) (lf 3482023)) (node (node (lf 12684845197) (lf 909805197034340366) (lf 12684845197) (lf 12684845197)) (node (lf 1459212463588810756) (lf 9224480020227832070194) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 7584210991) (lf 1062957272856887364)) (node (node (lf 128654538801323) (lf 1125981278890934292) (lf 128654538801323) (lf 128654538801323)) (node (lf 61028197523471) (lf 1126010965705162826) (lf 61028197523471) (lf 61028197523471)) (lf 2072701) (lf 7748326140072920563720)) (node (node (lf 133053122248883) (lf 8707664928194223816730) (lf 133053122248883) (lf 133053122248883)) (lf 65426781003799) (lf 3326235) (lf 9076897037348888281096))) (node (node (node (lf 113811198713999) (lf 9224470992137856385036) (lf 113811198713999) (lf 113811198713999)) (node (lf 102816351084699) (lf 1098971775351963690) (lf 102816351084699) (lf 102816351084699)) (lf 1827025) (lf 3391869)) (node (node (lf 999903581552427150) (lf 1107963581578461198) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729259986953) (lf 1098986069003403332) (lf 57729259986953) (lf 57729259986953)) (lf 9224480056519836713138) (lf 6272523563778688778248)) (node (node (lf 103915460059301) (lf 9224470996535902896148) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 9224471030620763357266) (lf 14027399313) (lf 14027399313)) (lf 140204310257855) (lf 9076563770976462258184)) (node (node (lf 134702591025317) (lf 909811794506760218) (lf 134702591025317) (lf 134702591025317)) (lf 14564384969) (lf 3408175) (lf 7748299120674179547148))) (node (node (node (lf 116560313385109) (lf 6272631653468280750094) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548469) (lf 1062942977930657834) (lf 1548469) (lf 1548469)) (lf 909417) (lf 7379535385880762466334)) (node (node (lf 125356406571173) (lf 9076491719979493965844) (lf 125356406571173) (lf 125356406571173)) (node (lf 128657491853515) (lf 1098989367538040902) (lf 128657491853515) (lf 128657491853515)) (lf 9298276040562678857908) (lf 7453124191697502322696)) (node (node (lf 61026049810447) (lf 882787995034877974) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158341) (lf 1126034055449444462) (lf 64327135158341) (lf 64327135158341)) (lf 3227907) (lf 909801896486158344)) (node (node (lf 101717107957927) (lf 9224480007033692536858) (lf 101717107957927) (lf 101717107957927)) (lf 67626072629275) (lf 3260741) (lf 8707601870102859120652)))) (node (node (node (node (lf 1368215) (lf 9076680866765797359628) (lf 1368215) (lf 1368215)) (node (lf 12416639145) (lf 1098968476817358884) (lf 12416639145) (lf 12416639145)) (lf 8389369947) (lf 3318163)) (node (node (lf 972878684850651272) (lf 8707745986390446866446) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 96718788214909369626001440) (lf 945853785262669874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1941613) (lf 7822347338732888768584)) (node (node (lf 828759099802173576) (lf 882786897804951572) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130305886822541) (lf 137447141654598) (lf 130305886822541) (lf 130305886822541)) (lf 1702428837122097210) (lf 5682272789415183171592)) (node (node (lf 16174686381) (lf 1107967979624972310) (lf 16174686381) (lf 16174686381)) (lf 134704470204565) (lf 3293461) (lf 1062924286098735112))) (node (node (node (lf 112161729937549) (lf 9076743917160580661260) (lf 112161729937549) (lf 112161729937549)) (node (lf 67623924949035) (lf 7748515309948968140842) (lf 67623924949035) (lf 67623924949035)) (lf 14967070927) (lf 3342709)) (node (node (lf 14832607381) (lf 945833994053369870) (lf 14832607381) (lf 14832607381)) (node (lf 116561924391109) (lf 1062957271447289924) (lf 116561924391109) (lf 116561924391109)) (lf 140753663525040) (lf 8657895494)) (node (node (lf 26941055131685) (lf 8707809040083765051412) (lf 26941055131685) (lf 26941055131685)) (node (lf 114363102478478) (lf 1126010965705211978) (lf 114363102478478) (lf 114363102478478)) (lf 114852675792886373586534460) (lf 738665110377365512)) (node (node (lf 31339638579237) (lf 882790196339834906) (lf 31339638579237) (lf 31339638579237)) (lf 122609976631447) (lf 3309861) (lf 6272532573176966791180))) (node (node (node (lf 9346855575561) (lf 666610814874189838) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029098) (lf 909820590197129258) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1153043565163249872) (lf 6420151563962208682000)) (node (node (lf 1351717) (lf 675621312663830548) (lf 1351717) (lf 1351717)) (node (lf 118761216090248) (lf 9003074065242245660740) (lf 118761216090248) (lf 118761216090248)) (lf 1675407239156768820) (lf 7748263089678137262088)) (node (node (lf 130304812884139) (lf 9002704744784033169430) (lf 130304812884139) (lf 130304812884139)) (node (lf 185823237144659) (lf 1108015258624950376) (lf 185823237144659) (lf 185823237144659)) (lf 1153061708849987774) (lf 7453286321284087955464)) (node (node (lf 134702322458773) (lf 1062934181703385114) (lf 134702322458773) (lf 134702322458773)) (lf 16711885013) (lf 3277107) (lf 9076464693983683182604))) (node (node (node (lf 47832447049751) (lf 8707601871202370748430) (lf 47832447049751) (lf 47832447049751)) (node (lf 2072765) (lf 1098971775352291370) (lf 2072765) (lf 2072765)) (lf 974959) (lf 9371783745845017919518)) (node (node (lf 100617059377319) (lf 8707601874500905631764) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 1062964968028782662) (lf 51132458688581) (lf 51132458688581)) (lf 1144050661371822294) (lf 639585921259388936)) (node (node (lf 97318524477583) (lf 909809593067552790) (lf 97318524477583) (lf 97318524477583)) (lf 64327135043605) (lf 3318163) (lf 74774173237256)) (node (node (lf 100617327796375) (lf 765702103586127908) (lf 100617327796375) (lf 100617327796375)) (lf 121510733439131) (lf 3162443) (lf 747674508655378444))))))
set_option maxRecDepth 524288 in
private def p22751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc62f4c6b8c2a0d7a298c01f130d14be29884650a5d31a60bb812698cf001c2be4c658b4a021a631c3eb05d1318617d836f05892e0e5c182e498bf070c0d44c5d8be6000262dc1eb037531660a280e88c4f08c43134c57973e181c1f982e706c2315617d836f0c49314e16c87328237046c0774c5181260014627c0850b4e15e2626c1f3189715f42f081a8989300142c04c4783ae04646104c4587ce01da621c1db01ed31061188128987318842ec431d863a0b1261ac29101ad30ce02f803892c3051407247218e4200244b040e58226001c0724c27890a2fee23c8b0a97ef0ba45e5861e8bcf15dc00085cb0b7604a407482310bcd2f865cf85be97bb164c2e74bd980be000c2bb859100712ee65cb80e88d9b003407246c9898a309a360c1c116f919a611e865b835604a432cc1bd027a03da326c37706bd192e0a38305094d1906269825b037118ee1af8ba1057118e62628bb88c6f0c141724633819602c2315c5e30c1118a611881ba8c3f0fcc1b145e7837a06e2021c669008500ae115802a879b036c1e6450b8aca142a04bc0db012d025606d80948a7b158c29e45818bce16022f1c5e70bc516de2f385b68b43179c2d0458d8bce16322dac61f0b69167e30f859e8b27187c2c945ef8c6e17ba305c6370c15187632c861c8913196c24446238c6618ea2d9c6330b651676319859c8b2319042c8458b8c9a162a310c64b0c71122631484888bdf18ac24444518c4611422b8c62108a10a7e2f7829e800315c400045818b0200022bac5750001033e06c80ce8ad310fc5fd42dd8ad20b722b5c56b18691a562b58c388c8b09bc619456f8ad62f722b6c22517c113062b784c0897f15bc25f454f8ad6153a28ac56d0a29157e2b4855e8a2715b428945118ada14422aec5690ab9156e2b4855a8ab315a42ac454d8ad615322a5c56b0a9515262b585488a8f15ac2a345ed84f62fda2e2c115053e17b432285c48c4f14dc29945f1853e114431385f08bd317a414f45df835a04ac1a1cbd90bbd0cfe1a18457067d175632d85d48cf719ec36484770d8119ee240847b0d99199624a81610271011633d8695008a19922bcc579000130fe02f804e987b0fac17b45998c3e166261dc40d05f1194631986508a4315442904b8d87ee0ba22cbc0cd00a200045c6859685bb11042af402b8056027216dc2db08ba0b7261cc27f0a992fee1a48bfa986f0d44213845e897b159c25e4c3589d610bc2a54c33825a30122f5c4cf06d914fe23582c08847114c22b8322841f0f5c222834b08bd062e13585630316128410785eb0845136e2548c22879b0f3403d80948847158c21184db0a7d30c60e181c71221174600085d1014930be263839306d5060e0c1813a985b103417b4c2b873e0b0a5dbc471176d30a626184668bd7195c2f54c2788de119a323c46f0c8d192612181288c8f11a4193462588e60b122f2c4730585171e31b85c68b5b19142d645878bda0a7a0fac64903ea161c2f245af8c8e18942d74c25899a0daa2dcc65b0b71308e23582c4984311c407a4c19873e308227bcc1901cd12d615a8c1901c912c625a8461096113c627b846309e1308623782c48caf196432b4c1f802a0ae460ec5fb183717040744c198b7e17e630f85f8982f131c2334c1589aa06ea609c4d304b606ea608c3630c2b000430a86330af1303e00080290ae21626325858896f7071c5bd428387e20d82107c283041e0a7a606c4cf03752fd62288bf50701302e1cf8076981311cc07a4c0789a606da334c047008a19a2602c19502d9300e1ee83a297fb0d2c21f866f17fa117c17583dd058919be21284270589010e33580430cdd30062f5829e97ff059c07b4bfd86960cf25fdc2eb0679190e11f81ac8c4f161c31345858b0a190a2e9c6590ba52fe6225834097ef10d401e80c697eb188430dc6590c352fce1fb857a8b4b19342d24bf186c22fbe05586130b6319042d84bed892212ca127c24f03fa2fae26981ba97d312442574be788e603da5f2c4cb08cd2f8e2628bc897c303ac13a81e097ab12445ea4bdf920e11ec4814bdd8866153a5edc1d5023203d25ecc6330b992f5e1728b87970e04a25eac46b08cd2f4e269846697a30f9404e4bcf8512098a300c28b01a116562ca864d0c012f361738bcb8c06184a5e4c49908cd2f1e24d8466978b19042cb4bc382e22efa5e0c49b05f12efe24c825902752ef61c8836a977713341b6457b815616cc2bd860505d1193e320864e977311c42334635899e119a30bc4cf036d183631a865b0c1915fe1b0861709c615fc31e462d8c9618b22b9c5c90ae618b42534bb783be03da2d3c6330b4d2ed65c782e88aef15dc0004bb382e604aa2e8cb8d0b61160e2c185d09763173c2bec0010afe15f25d7c2e9175b2e1c0954bab8c9a16525d4c4d108cd180e3208602974f005407445c18b0617025d2c31305892e8e2dd85c8974317cc3074b7d80022df4074459b8c96166a5cdc1ab17360d825cfc61f0c2d2e7631986149737185c30f85e09733002c0384b978bb216ee32585ba972b070c0d5458f8c96163a5c9c6330bbd2e461738b8f8002180c5c6c6410aed2e2e00a80e497132e0c15a4b878b9e181e30f8606970b0c041734b838bfe17ce32585f29703039c5bfc00116fb16ec325857096f7004407445cb8c82172a2e1c64d0b85) (q (ReplayFast.packedGroup 6 0x373e10081ba8433124c18b82f6804308640104da189321b222f5c13d0271064e24c8532804300840c98da1012d13f626781bb09fa17aa50ec47b090228726e6c19502dd372e2158d129b9309140dc44838906121c23e8b0a813f10f41e14073844e01cc1f0809e9b8f126c17a4dc5845213a428a4395872a0e6c1334dc386220bda6e0c14502512e8e5d180e88b3316640954bef9a660fd45f74dbf85ee0d2417c4dbd892213142a08532970f051c1828b8699cf11cc6734dbb8af216740384d478012351a6dcc335176936de12b8d2a9b6b30ec2068db388ca0db26d8c1b9043a06ea6d7c31305e536b60e080e91ad306ac09e82310271346e24a846d1abd0bbe24b8c7c85d70bbc1758d6898f30a1c07b826f18412ff61a484d117fa134463c8d1b06d536ae1bc83608b7b16742de4da9996e10fc17b4d7589360a841298d7d1ae91b360a686cc9b4f14e41bf81c709c536960e081aa9b4713342334c1d802a30726d0c5ad0b0d367e26481b69b3b05ac07b4d3387ea0d8a228c42b0191113e19883c99a6615da1e2c3c908aa0f121dfc2fd05fe114208fc21f032e03fc08f40d5889e035a046c4d5011a06ec300828b01aa0efc6ce408d89aa0a4404680d51b3b110c1b64d9b87ea0d820b4c42b082d05960b4816504c9059e0b1816704c936661af8ba197420ada6cbc293088e13f42af456b84f215aa6cac49717c9136e26d84f09b270ed41af4d918b4217ea6c7c34f1b1b10fc1a04d8b862e05ac01f4d8982b204e26c3c5490a9e114c214855f0a69225644a8d87066a0cdc5454d8795360cc45494d858532113c06a4d83885215326c0c119044e03ba44bc1390276055c0a8818104c9225644b8893065e22526aec1591ab935fe2388c289abb04dc09c8ca71ab935f624d8d7b852e0a3409d4d7987c60f7c2f24d7789360a3c143813a9aeb14bc29a84c50a9d3586239849b1aae03dc079813904da35826b9c273027135c624d8d6f9ad20bd26b6c43d04ce0f5c1ea85e49ad7083c22285e507aa099a6b4c4730c4a0bdc16083dd087e10946b3c34b04cd117e21e845e9acb0c0c15a44b382b611b42594d5d82b2335c6a98d5d01ed358e29c84e298e30fc46384d5f827204dc07980f71aae09b46af4d5d84da35726b0c49b1a5604dc6afc2891abb065c1324d5b886a03226acc4310191355e07b822501e5355616c82b49aa7056466b822501ed35461ea83c68b6f16dc3044d4f80be009a1aac35509812a1e54782d5150d35362168266864b03cc13a80f486430c9422d83209a9709dc07b4d498a02141c1ec85148b1b16342fd4d4785aa0ad26a2c44b0abd350e049802897970fc45e54d41887e11141b64d3f881631e269ec17d033e04da22fc3d708bd34ee19a82e897970ba45e583629a7312542334d3782be34d612581389a67180c1724d3182c200fa137c21f04dd34be09d826f026d0236148808d1a5b112406b4595866a0ba42ca80509a57126c09c426f833a09bc1324d2986fe0ada693cba106c1349626a83689a4712b425782790866152a690c34d0336130268fc4ad06a70d4c2604d1d8892034a68dc3d51a3311141334d1789a606e268ac30105c9344e13d80c49a23125c17b4d0f84461452686c3d90a25342e1e084cd06d134261168514996f0c4465b4d0784fa12a42a64d0587ce1452681c40b05ed340618f82c0994f04dc1448138986f116422983c707861334215843106d52ff6213842d06d519ee33d8ca688bf19ec61b420f8cf6083a156c67b17f9099e33d845e84cb19ec15641e784ca0a8413341e583ce0a9c0f24cff82aa04da33ac0cd03e619d267ec2fb187933ee1d582cc99f32f841b044f7802a13dc15b4cf789aa0db267ac147024d33ce63a85a7010118ee1bb863a979313445e44cf189962f22677c49904ba04e2676c4d50371193e32785cb0252128428f4ceb848604aa674c1f10351339e1c882c4997b126465e4ce5828a179a671c3f704862eba668c01119a133861f9836099bf005415a4cdd86ee0ada5c3cb8705cd336e09c82f704620fac28f45998b32014266cc31305e9335e0ac80f299ab005415c4bad975a0b92669c003176133460e380e6896b005425a4ccf98ce16fa666c4c31989332e12e866499932ec40954cc7819a014260ecc1d056933162348466998712540b08136998311b42334cbf87e20d8a65ec25d027532ee12b813a9973124c18b82f4996f124c17a40c38186031c13b807682db09ec0b64cb589a2103c1b54cb3865e0b92658c3b706bd322618082b905ce0dbc6444caf976204a2656c36f09c532ae2078c78995315e42d980a6994f09d40ca82ac994b2ec40934ca3866222fa650c2d50e71327e0e881b6993b0fac1b04c5798ae326e2e785e10cd132660048c76992f051c01c4c958572324e1b7836a992300242bb4c8f86020ae2646cb930af123ee6468009000a23ea646c73d00261c1a645c5330a5a0a4c16e4c7d8a6a14ac139854e880b13441b58369057e101463e4c8987d60daa643c1f30359083609483430355082e10682a3041532161f5836b19070dbc640cc5d05710e361c6836a98ff11bc1c782c498fb0f5c1e34c7b871e0da263cc4d106d931de62e82b498eb00142bc4c73859e0af2638c2e917960d82613c47f184d31be00a800700361d925fbc3f317ed16662cc85ce98db) (ReplayFast.packedGroup 6 0x1bc03e835e944b11dc5124cd599aa3bd667e83609de7033411e85d09de311dc57a4eef88ee11f45144eed88ee2952775c24114b53ba61188c869dcf05141094ee5860e3b8e0a68bd8970b0fcc5c24ee186f60d8276fc30100260dfc6404bcd86022f3276ec331176934f61da863a96bb0714720461f8c3e0b2c1744ad795ae11bc2358b5c8687051411e821306862e5250fc3310b2d286e2308d3d097d265e50d846d08d2287a4b2c96508e2265a76dc23f02553b6650a84711665264e4c98469132d28de06d806a946728cc2348a369437286c2388b5c96932d142348b489b232cbc2348b32979b0fcc5e68ce186ee33825cccb991b220ae240dc00f10350b1e63b8581058d206e1698c768fef1fdc236847310351fde3f7846b0fed3b5e0a381289d6f033475b448f86fe123a553caa708d22aaa76ac00d02862df260dc14d18353b4e240883a9da305345be4aaf838e2aba705c3791c153b3e1bb8d929d9b0c1c6404ecb84f604e22b7c47108da118c230841119de097417b81570add3b261838c769d7f0de475f4ec786f20ddc4a6494986f20ddc4a44ec599fa3042502ca0508da11cc5694c9d9902160417d8619193a0bda761c99308da25925cbcb9703553b061bd8d92921b070c0e0890c9d7f0ddc4864e0786f2381a026cbab00993af605585b50bc13aee11e8e409d7311ec5384c8385f6320a4e0c48113813ade1dc80869d6b024404049dd89022772759c33702ee03342cc4eb188220be2757c0110382039a756c487090228d2740c0071d0138e60e08e389be7173c0944ad795ae11a45694dad802207046f94c598022070462c4c65802236b22edcc650bb53aae1208bee842708f409440978106021c10980969d530b5416987429d4f120423d8ad4940b28142358a1a9d4b0b6408984b49d173a2c5804ea39cfe2af2750c477141d3a7e2408b5099a312044a048a3890a228a5f0cbe119a1017617d805c8b7b004404981c706f6044c03785bd19a13a7623d876a959711ec5654e9b876a380270cc2d506ee386274cc2d506f2386670c82b69d2f11ec3ca4e9586fe2d3a749c25902713a461f98c788e5311ec3944e8f88f61ce2746c3f317692fde1da8bf69d1711dc57e4e89848632ba743c4811d0b11ec5a34ad189022b42741c48116a915be2b785329d032dfc4b04e7f88ee2b0273ec477130d39ee1bc8015022639e604982d91bba16340144e7788ee2c7a73ac00700221c32739c2010a05017609e805d007d39c65868e6f88ee2c6a736c92d08ee24c2735c37706f224ca734c48108f6251a733cc5d1bb9399623d889c9b93118c6e44e6388a611641e14e61807e10d40624e5f88c6118412681bb051e04ea13ac24504ea04e272ec2290a2934c618b8d311971396e0a28b7c9cb3089c1ed809c89ef0b6408984f69caf09b460a4e5587aa0ea2723ce4701d1394e17b82f5087e105a247c015091d394610081069c9f116c1a04e4d84ea09b46954e4b820a06ea5d0cd9300120b545d04e498a72147a723c13d1a553916147867a9c870b5427b4e41991a06aa71fc23d195d38f616a8c76858f182416382e49c7722c41bb88a89c7308f46f64e35815a38d271bc2970a01344e143826499b7344c01f486399b6218a71ac271018938ce29282730a95346617c8dbf1a3138c62298455075138be22d845d075138b622180d291330a5406b48678332019242ec85d10ce070444c48c9915612044644e2b821207ac0834e27852e157270ace271c2938a623d88cc9a6310fc698834f0681389e240848511ad389609e82311a5502f605e83a090bb070c0e3885c891f16ec2f9862101ce0adc24784e09c4722a4710c481118530e661c84e29c3f385c7094e1d87e608f45cd4e1b88c6140c28083db088e0f0a70cc5f7173a364a70bc48108f6232270ac8b3115f11fc4574e139156384623b88ae9c1f22c4706c47b1195382e2c08e069c1308040db4e0780260b2630c85fb06be0b2415b4e0585f236fc5fc4de785f236fc6f3855306811096212842d05ed380e29c82410a3d38062c086190c3d37fe1f982e89bfb024403b4dfb812200a26fcc25919d92ff62058d0317fa0be26fbc5bb0bb22e526fac3f3172133a60e18ce8874f095c0dc43a5874e11641d24df3847e37b26f8c23d1bdf32345ca4ded828a2e8c6e04509875607ac28485029bd704e465382609bcf086423184611bce0bda69ac51b09c505760ae8d349bd3070c12083f51735218e431837f1189379e18a82ee99b70ddc1bc886698f70ed46354c798c2a0d8206ec49b19b5008606e8020883b11c463c43498692107225ec4c718f5063e0c784bc9b530c446d44c33800630ca61bc01f186d16ae1e985aa9b87124c6e14c2b88de30aa68dc15b1a3534de24c8d369a07125c6814de584ae02c26f1c49b05ed37562368dd48c370a3430d4dc587be37126cec46d1b39035614c80d49a130f8c6844d05845e3412680c46b1a01341e2198d069bc3126c09d4ddf88e60b0234ac4370d29327e2648c9e9bbb002416c82b69bb709f4217854c9a6b126469a441d88b611741a582c1057e11bc1d1441b883a114c20d4dd9899e080c0db4dd78852152a6eac16b01e512f625c84bc9ba722ac464832f116d186e29484410ab916ae10d850a8703025c1c0861b0b5537460078c809a8b14cc29784cb1a89))) (q (ReplayFast.packedGroup 6 0x2f3479d87a2802f00840048017144a082c1e285b70e9207c4066801d0de916de00d8a24878b006c3bb41f1847a0fcc0f8420b944a005c01080090026003c10582b30036346c3bb870f0efa3cec5e687808567006c36d420b944a008400480151e9907c62db82b317e1005e010800f002a002400b8f4d003a2e1400d86f50e921b6c066823d03e21e141058783076e07cc2ed420b892e2f9431c85df0f0107c611e80cd004200241fa8efd01560ddc2da8ea10f01005e5c280210012005400780a100f206941ad8a2f03e228843ff89f90e8a08f400b8881019a28ac1e2820b145a0edc0f986750c021a4a515c23d092e365431c8a2b0bbf0ddc5f883eb1bcd07c60108009170a11f45138a510ef607c411e85de945f2e140108009198a39bc010801508fa220451089f9145e033411e83f51dfa02ac1bb85b514563a862388c9a9cdf11f477c4cc59622289c528877b048207c42efc0170bbe05cc4554b858042003c00a80130012289424d801b0e7e1b6c3878159194e04dc0be810101de02ec0ea8264830711dc23c8a8080ff13142488cc480432e14737802100fe08c4120823d030611dc7b28b1c83072c3c5888a51076e07cc24c8f49030622aa73bcaf108f22be2737cb851cde3d9423e8a2c9cdf3d945874b859cde16047a386190c12008403f8ce1170a08f47c78e7708ee3a845898499199a2c6a750cb231eba2c6273bcb091eba2c32010c0211dfd39be5128e6f1cee01fc11e8faa9cef28940108fa69cdf28940108fa700fe08c41208e3b0932060c7094e3b9cee2c4203fc3f31c0215dc03f8578804300847b28f7d161d38462388ef313fd353e2ba85a506de03342e881bd034e3ad25c5c2d90226353a35fcef314e1020644488cb176233344634021804202047c78ef31c250dc62ce806c835b124c6668b0c810300745124021944a00840408f4709363cf41bb81ad1cde30a42388ea0835b3ca46788b108103126c00e835b10f63cf46bf8e3a8043289400e80210aee00042bc85b10b762e4c04081711c2203342cb832917820fac05340818936378409b8231027a06b47158b8a80431afc45580cd1e7a15dc00085751eda0dc45e285bb0b4a17441188239046634ac6f0813d02e22e2c5be804b034e00840404eb59d6a01da7dcc8891e8e29d27dbc3771b353be600b87448ba303342e84a2589063be2511ca2514452fde1988bf69f6b12045bc4f598afa3d62762cec518ed3ece1fa8c109f630b547924faf834e02922f5c2310bd62df27d6c1bd1bf93c966088f2518ed33561bb8cd49f5700744424fa980361e0a7d3c01d114d3e9600d86f49f470ddc79e4cd5893633527d0c01b0ef93e7e0e18e1c9e6b05c479a4f9d813a1164063450986ee070c270835f0a1206a277ac6190bf63bd27a6c01b0e7d335600a81c31e9a18642fd8cd49dfb09041fa8efc9f37006c3c24f99802a16025f6c54117d93e5e1d98d989f2b12147c9c47b1089366600a8d989e17125c7854eb1892e3ac25fdcbfb16393e462408a609f1f3cbc52a45db8bb6321a7c6c477161d3e2e23c8b209f132c8423f8b1a8cb7172c5c9865a9f0f0f542814f8581ea03dc08c81669a4f349c529849b15e5349e24a8493149915861f88d268a3b15842b1851c9a4f349c6474ab7890a2ada7c1c00f0b013e061da8c109e5f11dc52846519726194479781aa9eff11dc5474f7d88ee2c727bdc6550a3d3cbe797851e9a6334c410c4f7983e60edc7a44f77931611fc4c34f75964a3dce23f8b1e9ee3296423f8a549edf120459f4f6d80260de479e4f6b9c5222ca7b4c3f515f53cf62c08c810c320bec79e836082bf12540af824902713d9e0d08064956b111c2ac4aad956a2ab26a1c0131a853d961db81f30af230442d38b93010e028c6434ceb82ee33aa7b1c23f1ec305dc6644f4f847e3d3a7afcf4317b609927aec49519993d6e06680aa9eb32df42f08d689eaf070c7a64a7d848229f203fc5b1172601fa7aac27703c53d4e1f88db8953b348c07b4a9b953611fc54e4f51888e15727a7cc8d190d3d362e085e301d2389671281aa9e9706f45c04f49819a3d167a2857897632ec47734f4787ea0904780c0cd1e0215e27a2c5a7010d3c961f58f249e87055c6214f4188b6115c1a8841705e53cfe0048e669cf3004c73c4f3d87d6378a334c6130cd2186279dc159176d366e30a8d9a9e73003c7664f3782b203da79ac4990275376e2798ddb09dd2f4e24b8bd29ac707146b1443388660c9a799c15703ba03da798c33505c919a62e585e30cd13cbe29b8f2e9753125c5d44f2f837a13d2796c3351e2d3cae19482fb1b8d3ca6505847116193c9e0e28a109e4304f46774aad9e422ab255ac47708f22ad2624c3791bba31242fd4f2585f6378a791c00905b231da790c47f155121d60bb859890e721d44394f1f819a08f42cc4f1d802a071c1bf8b989e3705140934b9986062e6278cc37f12093c5e0bb85969a870b646a14a6d94da11a45384f15918e11a44654f1382263aba788c17702553c3e584846916193c3620882188b6f0b9c2db80aa9d7b3af40d64f0b88220bda784cb1308ee2c22783c1451e053c1623b8a929e0705dc652407f815601fc0d6487588ee21d2780c5b301553bfe7788af09dfb03345f84efb88ee1dfa77acef505713be67778a269def272c23b89ce80fb) (q (ReplayFast.packedGroup 6 0x3f76231836a9fb709cc1324fd9898e0e4c1b441a383460d521e7c3cf05622fd21f3cac7047e28f2117c22f07ce0272016c02d17a13426684864714a605344034d09941a1fc40a389fc8c8f05140a1882689eb0d4468485130986191c27a4fd7899a0ef41b64ec784da0a241324eab81ce0adc0de8eaa9d7f32dc2358dc3055a14fa652c49b1d62104412e8d4497fb30fc13282511d252abe17a82ad05ed0f961c183e507b6118c1614a87871e2ff23b0c009001e1b521b2c36509e91d6e51f875b0eba0b4c3b04a3f950e0b5c16c8a84942b25dc4c182d90e4d23be48e892b11be244400b88ee8947051425149eb8286003465248ff91fe051c3e749b9942a28fc1bd8900935f3afc52348f591ea07044dc493f92423b1c49f4915922a07045574915922a070c4a6460b8c160a7a3f6c9eb028a26ba3f3c7e7029a050c4d547e78fda05143f34ecb85520aac0f14dc9844e02623c5c391145d0f062078dc90c81080e0058ca8815f023c1e08203015e33da3b1c27104bd110e221844919ed1d7e12b81ba8e830924765415382a605f409947358e6a1e2c3a587410f1e0d0c3af470b9fae1d8c0e3870a9faf070c0e0871a9b9f13346e74e19854e08947544a2f945e0da2606c0091c31080e1018c0c9fab11bc6144fd389222f927e8c5810bfa0b327e2c5810c123f141744e91837a2f9a630cdf518c23a42255c311092612aa035c09318ea16740354fcf89aa0e4c0e984f49f9b050c5ec4f359e02165c1188f349f9705146574fc9846233225f6c46917d92e461f88b909f8f0fdc7804f8386060b9c7c186089f8b01246644fc3827a32ba654c0cd1951029e06680a68c2b18546d549f993f215da639c36f18e512de25b84a49f8311a469c4fbf801a2df27dec023056d344620583111a213eee265850299330b641838c989f73134c12c81ba9f67096460a4fb185f6377a013cf6d004d3ebe1b78d2499f70ca467d4fad802a039a29fc3110a7d390e1bb8e429f572e547d3c00719193da62658f689efb0b8c6084c638c0e318a7b6c58b0ae93da62488cc09ecb2dfc0724397872e0e7413341f583ea142a7acc28d04c510b621683a29e8304640e48f3d9e7a03d2622c3df18893cf623181b69e4b0fac6174e578402395c2ed4f19888233da77eccf71cde0f5422283c6885f15242a783fd085e39ba686c5131a1a0f7c1b44ef980360b6a1f0c55f05ba111c67b43db87b60f841b44ef3899e14047088eef87b23972704c4cf1c11152e13c854a9d8b091c68b4eb59d6a271c7b48aee9d6b3ad458383f713913ad61f983f113a9391623980f2886f10dc2a7419d82b204ca0b6c19d02d9372603a8e6e9a2709dc0644bbf87162fc22dbc21d1a2509d610e85b71c8a2efa0fcc46104ea37220e5c1f9039606da756c0911d570dbc03b4ea980ee10c406344c9899206e2750c4d518a231d40f5859d036e06f45cc4e99893609340c0813a9d27126c44b4e6f89aa0daa5c2c425170912ce24a84b29bb3126c09b44ad88da12b2685c1d108e203c2047cd0b0782080c6ec801900e6023a6d4cda90835384626782010a0d379e33784169b53105c2138dc69b33055c0e6813908c203da61fc117187d353e26a81b69a9b10dc0634cc5899e134c2ad4c3f82a230fc23080f2987f05440be8136984313240e881b7083a06e25fec4c706d211bc5174bf1898e0daa5ccc093000a01ba5c2c3d51a3128be51782c294e331142794a3186060b9a22fc45f061e083c17c4a2f858a117c1b54a2d86ee3662515c2c305820f546a64a2186260b0250ac3771e3127ee1fa8f0093f32f1461f493b8b0222061bb8ef490fb077c610474f88e229c23a2cd8309e91d0e0058b988d7f0d2c7a0469380263a6233ac49717f9184e7348e6c8c2311ec77745df88f63ab22edc4cd1c1116de24c8e92831f0d140c7420b892636a20f8c0130af906a602883eb046218ca042c3eb016102060428fad035100861f58b13043220a200bc01708f600842ed80090b6e020400d801d0f121d3c0f886fa8043176c2db820b01020024007801b0dc2346c01045db8b6e020400b8e9b0bb6007445b45db802e3a6c1058081076a03342ba8c7b0b4a0dbc1bc8377010624ec599809103be01da105c01708f6082c2ef820b0102005c1da8e9b142a007445b8f471e922cdc2e8823d034e297c24c8f588417005c2438081146227ec00a8e9a8103005c23d85b70036184c2db820b003a00240408017076a1bec3a780cd047a3aac2ed87a71d9e125c24286108c2716dc105801d0012004c0078081002e0ed424d801b0dc21bec38a8d89019a3cec11887a30bb63b3a105c6130b6e007400b8f650102037c2be8c7b06ee082c64d84710d7e232a309c49b0b6e006c00b8f6501020ed463d8f2506ee0b54308c7a31afe1e92105ca7311123ee45388e111b2902062db85df002e0ed47d984810102125c5b340818b6e082c11e8017003a31ec1bb8f6502461744466808110f9082e2db820b0bbf0054004801b0e85082e2db8017076a006c00e820b0e9e3ee416a84971d89082e00b820b06f231ea105c5b7003a006c00b83b50bbe3c9416a8ea904161c522efc017076a3ec437d45db8c22184c30c85a50b62178c0438faf035516de00b847b1d5a005a105c49b002a3cf46a78f5883e303340f840218012004c3cf87890e2a) (ReplayFast.packedGroup 6 0x157a0cac19503323982755c3031e45398e089800701cd38f62738eee94e30e645384059881e01620c3c21d030d38ce0048e3c809b000c0264d7b82ae35ea4ffc2011de5249e1bd89268e9f1d3c4ff41a388e6068a6ccc40d08bd15a626885688ec300543b0441d83be1072255c46b095535c600a82b69adb09146cc452584e614926b5c4291c6530c661f8f5e97d3140c22385008347340418f816b1baa36740d18be9186133fe0be8cfe805f0d5c0178f66986339146118ddf0ad6068c2584b91890229124ebc48113c126b624089ac889312044eb43d98a0e1404731900108920f641334a0189363362031c35700c521fe1828b908f9321fc0a181450f9123fe0a1814d111523f615480c48fb700542274661933a27c4571801716a1137e5ca81c309be176232fc5af152a30c450044ef8a8213ba10dc47b16c9025610d80948cbb23fc0a181450fb516be2d781c1038624ca2d7cf2711f916ae0e08c4a87a70a5c144852c809314cc220852c8087010c330865d0092197a04ac5ab07a616bc04a4d2d828e30ca61ccc39035533e61c884d5145d2ee60e1814d172a00345dc430b9ae20c2c1878d6d1ad62f021a2c43d078e116420c413984ae32ec1a2813896f716042fe86091e7a0b2227ec3f31b7107ee10281fb04c90a4e2078cb50c82096c60984eb0a5e0a4c27e83e085e3125c20582f090ff1ef40a3887e937311ac1888cb704160b14160834b072d249e67c8b7a823b09940b3811d01dd239e12982648367095c0d9406b800a01aa014c0090b1216ec2f9802901223aaa167c2cf1f61016612e8cbd0162016447349198b1e00ea47bc14d060a30ca473c2951a590f3e49389451232239c00b88f6868f0d1c21083ce89bf188426f49af937226bc53445258a4a360a800c45708ba0f0a7ffc20f05813ff62d0863e9ff70c2c13342bb892e33645108ba506960aea7fcc40308ae114c61d82f309260c9a7fbc38f17e13fd62818501051a3d4233ec5390cf9372e6e5803e9fe717941a8832286cb131c29283649fd3080460944f388c21194279438187a20e0276fc5db040206ec30d8ef280b7113402d88989d4313342818d251b8a06da739c4d10f150ba616a8009059a0ba41d583eb056e0dbc1b34e4b8b4e020a70dcba506261ace23082f48d5f118c1b445a58d5e120435943a18386312a02bc34f00ad036e21883a081b3036c06c83b50aea16940414d9f83a6367a702c1d31c11187e1f98607173e187a5f9c0cd17e534166828e1a9a17073c7044cc589021bfa33ec0cd0cf9327e004887300122f3623d84810f412eb621e841894d711e43c149498f4e11ec3c248d188f61e82439cefb0ef51f4e0ed82648e1b11ec3d1420d847e08322adc11903f6041a293c47b0dc1148e24284ad88f61e92143c4810ea5014e0ac849900a604da123c01300121c3c104c4810e31014e677815d1cc2014c0cc81b580ca116c062419b8336004c00780090da1066e0cd870d00061f4a0cdc00b000a1b620c3c2090542078a0bfc10101dd023e14b8cc51e82023c2ae8f510ab611541008e73193e1452047ca6b0c360a5c0c3852702fe38140da829714d6061c0cb819b0a4e148c2568199048e096c30d808f020a0a1c7228d0b10e62b045898b1b15ea3b7c49848739c8a342c08280ef050e06f4730887306de39bc23b8fe912922af2439c4770c26209455e874315e1023e5358259052e061c0cd81b50a4e148c25681971a1633140bf825b1b0a186c118817110e60f8467b836b011e176c1d5836f0036073c240847b0f422654750894690e7392c46888730902275c4f48bad135923464688481179a299c5958b4d175b0cc41808bac979b2f347f8c47b16b52f365e6847b16612f3619883f3179a2ebc53f48d191a2120445c48d1890223444618bcd11a9392e7228ea694d70a5c6628e4a864b11fc57a42dd890a29aa0dac2971e820654132827d02ca059c322867b198a06d410080ff05ba156c19284610a65061e123825904ca061c7a0c1f71e81013602f804d0ae93e1e2698ff09e7b0b341ae82e899ff125467f45b784da16da6bdc1511af60992143c1cf1e7902062d38b93010109be14380f704de03d21efc3df1f0d101e24b86c88577125c1ca82bb080e0bda694c0131a513fc612c81b1837206c40dd4fef899a0dac1b483fb0776099a22fc391177a119423182f708be0b0a5f7c0cd076a2fba7f6c40d06260c2c18783910706099c7f58db5889211346da4feb816209c46ad445f85760dac1b3846508bd219e1838d4680af015c433466f843232e421f83170a7e11ac1a48c2307ba19bc1334d77866a0c0c17241b1843a37846958d770cf506be0d781b1191532865ed8f4317f9314e62982d31941314e62989ca992b0fac64a408b811602c27f2c139026e09441248fe49fd311dc2408afc983b0c1c0a68c1c94332d440e18a189fcf28240e18b028c1b118c206860d06d93f960be82649fc70e4465a4fe1872632d2306c46308c210342dccb8506d515a6205836a867b10fc2b482bf058a0d2c231833d0b530da41fd820e897333dc5c28e6e815f02bc046808e868b06e46d8867a8673134c6098275074d033e2d485b9019d063e1a284b9031e183419c4d7385420aa40c44c05980a0654150818884c309840f38289026d15262a4827d1ae53f7e1c482c50712)))) (q (q (ReplayFast.packedGroup 6 0x90411e8a5a8d5711941b5453d8a7a20e40a18a168a7b051c29e87f28d53083c51046619d32099232bc4230c490c761c48fdd07120c72178c5c707120bc46b382c08beb09fc2a742bb88de0aea2e9c0930085171e1878ffa8b8718247ed43d981aa0f622d4c4cd0f15098605d82608b0b002c00680030e0d15c612189fa8acb06ec13681b68a7b05340a288088427051c109452588063c9a285c93f0a162b3c1bd8ade8a170de474a44e3801e3b22270c4e1001a000c39e44e18fde001c36c44dd8f921efc47f88768993070476a4487822e0464132447d822e04642388f8503ba099223ac98906ee2602216c2b9183e17d40de85cb188233b21eec1d309910cee40787f9028a212a17ec2c3085a0b02135c66115650916231846104d60cec12285a906d509ae2318d40848b10941ee8266822b05f412282648033045400c826a8503118c0dd81b70a523bbc280411588c61184660801905fa0452086c1bd03d6353a07dc377076e31aa00cc0fb08f611e4140810d0032118c4138813105a208c234846b040220ac40b81b706ee006c0de84f70db50e861bb8f9685030a041d08f93105910be1d58fae874311e407d42b388f62062140c01905020aca1bec61b1c210a0608685db1cae0a0414ec0751ab10a06086846306d60a7400c82810567205423d88128503118c76f410d81f611f423d87fe80330a042358019021a0acc1be801507410ace08682d105650e8623e87fc85670a0400c846b08f6205a086c10d05020064234847b105504361d0801906fa10bc086811305661ffa217c37d03862e021dfc47710510e8623d801886fb0a0400c846308c2330417ec47b0fe10a0614083bf0dc6001c17e428185020df41d0826a86fb09ac1df86e306fa069c79e8840877f0efc420437d86fa0bf442082811f561b8c1dfc47d0036200a1becc8d05022e5413542fd822a1fdc23e82d1100509ae135811485a3006c64f422388c60dac23481b90a4a088a14ec46909b20a0607e826b88f6209a10bc4d30376365c297414f885e09e476240fb904a0454420846b1032005407e84871002007c3f1801d00361f1c3708c0d106e09ac10b8832810f03341da80868033006408a884108d620642f080150af9006608a884108d6206400a8b7f01fa045462f81c303560a04420846b10321aac3548ba71f5a064413482111802174c0a780190f8e03ec00e880080330454420846b1032005407e81c309b215f462585bf1f5a03ec400801f104a1f8c00c829d10650b1e0e1820c80330abc06f801508ea127c00c426b8cea211c30687eb08c209ac1b78c8105f60bd417b832907d6165c78081710462090c09d880a84d7118c1b5836907d60eac7808f4904620904135429d904a03f408a80150b02186476788370c1a1fac6f888150c1a1fac23086750972211c1f582431e0109ae62d8814842f21042358819022a005407e85810bf6182430c85fd090e200400f87e3003a3b3c3e3801b106e0cc417486e0822b118c230884119821fd200cc2c705fe0bf407e846308c215f42c082150b7e17842fe86090bf620dc13586a90d56210466087f518be2e540e18b7d01ce07ac1408269042206442f8829f065a171c00c82e919d2045210ac58106ee0b2200cc5810bf618242fe82e90dc2085c07e85810bf609ac2be85e1042a2e5400c421788c60dbc158836907563f4210ac463046206ec07e8487090a085c10a81c30033006476142158afa18f462581f589c20a0410a81f484d70df416882b6842f006c3fd410b82160bf41df85710b0a195c135850b053a085c29e84e284d7138426e826b0a79042e2b1856509b903f607e8d9120223c547878331132e2b5c00a85c30b02042c5a484fb96f60ac4164410b81fa36448088f151e1e0cc44cb8ad7002a16042fd86090bfa13ec51982e90215170e07e8d9120223c544cb87db15ad05ce23081c11ad22df207ecf0f090e03f400d8a3281fb03f4536899715ae00543d184fb146605cc5a48f0f1c660bec6f183eb1f02264a0b9c0fd14da404c2fd85fd132e2b5c00a8f0f08c60b5471982b705f60dbc6e38cfb06d103f668680fd0217006c3d140fd932e2b5c00a8b7f20223c544cb8ad7002a118c2ba85770b86172c80a8a33021605cc7d680fd037a07ac5d981b7034e2a9a80ad0151e1d405e23083791de9405680985fb0bfa265c56b801508c6118416a8e33056e0bec1b782f506520b341d5836916920ed44c9c01f13251e8e3d184690f3d404e4cb8f9915ad404600e8d0d946613ee2438f0e8273118c2308e5f0271088e26a83691a9e13c411184fb1a19403e2318015201b15dc2c086031fb717ec644463b876e18ea763c2891fb512a61128ec687af09f42548dcc87870f5c1e14c1788e2305a805ca0b08da2c225d7c33502ee2eba6f0cde1178208c41f58f5a98fb118c2308c7ca0133b1460381f704c9401e182814717b1392e06680931c9631d26ddc0051b753c7e0bb8f1e886f09fc21b500588fe29ca106c1450419333e6678ef2a00711e45624fb1847a3d6a5cbc1c1172e3aba5f0cbe11dc13d9e501846d157d3d7e00387249e7b333c7314deb829a3efa03ec5810af2312c30c859d00f9372663a859d173135f66be855c80e711cc0398dc903aa2f44161416f85560a9c0b78dea9e4f0fec1334ef38386398a0ccc55d0996) (q (ReplayFast.packedGroup 6 0x374e124813298d707cc1db8579127e31aa6e6c1df02d90a4e65e8cef09320a4c3a08dcc81b7036c03b4d85828604a229ec5810afa000430485cf0b1e14f26b2c00f1ac9325e0f98dd297130c047984679860e325a331c00f0cc519c600786408cc70c0c5c48a30808f19c433c80470cc50a466c280d10522141a55ac29d02d916ae00885aa8ab32ad478c85588973103425c4e19802a001c00d87669bf707042554df9881a30ba6fbc11305b200a26fac1c104823902503c23d1ec11b5636a800500161b9247dc0050ed521e61a78dca8dab1f7400187188b0b1b542c2800700221b4242dc3351e3d1c867af87208eeb307c47d46f3940e001c3ba46ef90b61bbc00a86f290b7001c00488788ddb216c37780110dd9216e003800510b51ef63de8007001a1b3a3dec6ef00061ef26ebcdd70ee6003c3744dd78006002440f47df8fbe1ba4005871c8fbf000c00287de9ba7033412083f71d7937462398e7282db03d40b680f69ad340346e847ef89aa35a21c1c301070506be0fb81fd0fde099413c81ae98a31ecc62889529ba3190400c459582ee16526d9c0b31ca9163626a86408a7b18dc1828cf5008e325a247c4c71f810e0e5c182b4869b17842e7823f025206ac09e8e9085e3131c617839308d20d32160c38305e109ce007858c8447088c13942ad855a0b02154c1230a7909f6188827c838f071c2474195855206526aac22b1c312e2e0078b8a822b060408a4707881a1c1a3f7c24f201100c6018887c895f10342574761861e1fba270c76109c113d624d84b8895300246aa429d84ee0a7221dc19709510f362158e34819f10ec03d80cf079908b611684f49b2f0fdc5da45ab83e616aa6c8d00514dd360e1fb8db89ae304e42334d6980ea0e9a1ffc3ff086239ba244c4890bd1359e1218fc6995711e44164c858afa2fa2609ccfb1e42275a600c1c106f213da320c5810c120c0c6428a308abf070c600454399ca2c4a2a0c485167914b65de890280b30974207805919550f4e000858f060a053401d43c188a202c21b2c33505ff0fac5da410b85fe042a149c541098a124412e8cbd009214b42af8491098a15041e9408b9e3605145d140598116016210bccab081e0a4c3208c1304b60f0410b821d03d2150c0a741d3985e3f6411183dd03a60d926a7c3eb1e6935368018abc814733240518bb4885314b4214854e9a83181c6ff4d2187e63b7268cc5eb1161343e2698bd49a1b0c146fa458d971616346aa4cfb9232000225ac14d060e12d2674c07f15fd3296499807f125d3236785803d19dd3196193845306810f5e2088f0b04ba32f467783d7194a0a5c2974c5b8d9216ba620ca03002e258a3e7c47714151b562c286d5000a1f3a1aec35d015123f647e8064983f005473a44ed86f213b477a45eb8afa17840e185eb1729111e20584d11779038e07181aa85df111c1774c0b847a3692600cdf701d12fa62df85e118c92ece205849709712eb60578a58970b05147524b7f837a398a2a2c3eb04622eba139cfcf185e0f742a282731b0515167e78c2f1fb215145d645e78286179a161c01b0402133c30b81bb135608a46e2824d022a3944697846105860b141a883e305bd2d2617d8c7e95af12144f94acf890227d255bc1091ca123d60e188f495670fac5de4ab187663042553c33114fb0fc45da4a6d890a26d251dc2d516f528ce1bc8ddc82430a9414481211ca128ae00d873293af3bdc23d89d6942f08047dc49fb86de3722111c1d30726088a4dbc9b7136a274a4e3c47f139d23e662c88f8936f11fc24289ce936b12044f945658932053c6fc81af1f6513b62e085e318c90e561ca84ec839706ec2b281cb1eb2352220cc31f18450da62668391177a0da41de84188883110427f49b3973a31d24d5c4cf1fea06ea2b0c1c306ee2e6a21cc3790ac106e60dc8fb884eb0cc4174418f8872063a0dcc4d304b209d40dc4997860637424c9c1df18562f4460544db83be2edc1cf84da927f0dbc04048ff821237ea43bc23f1f5520e62818be9003e0f0e80083c3145500c60ef8c2b0062302a1d0c2d50741209e16a8d70889311244e34419885610622d1c59b0b450ff61fe8bbe88670bdc6df8432902b374c40a8b3106622c2a40ac337066a2bc2405c1c1100708fc72048018882141a3b1c76301611ffe15282a904bd1ff60a1800d195d1fee1f883f713691fe655b8a968fef13341b58b8517751fd63fa87f714fa26aa3fbc23f047a27ba3faca3b1562090c4db47f386623f423f1c201099e3fa400f87310e4a1dbc00e81bb0eca1bcc11882591d661d1a04dc3db013513fe27f8d0f0a0d09fe13f8d4c8963348425846ab8d5630b2357c4cd1fde100c1b544bd851a1572257cdb318590d361f58650857b0d3465b420f88de0e3c25e820f057912ae12081aa857f1abc1c8820f057d09f623584930956370c13e84ae8d670e243f983910fc614946e58357069e1acc16047e387060e2467b8d191b5e083c3f147f3881a183467b8fff1b5d091615f82c50696091213ec27d1bad1abe1c886af05890e8e229845507451fbe1fd8fde855b371c1568de28fc7118416041b189aa06c2292c3830a491f6e49789370a7224ca3e4c7c914723bac4d347c98f921b641218a968f9326cc11f89d48f47119417c473d86da0d9c2638e308e0f0c4c6cc8fea8db3) (ReplayFast.packedGroup 6 0x15dc2f58591160623dc67441d98d922c0a01ac059006a006c0ec8ea30562005c4eb80b3077d101623b88248563005400f8727000237dc4c14293803e1f820eccabb0ed21de4000804b9bee2bf201ac035001a28f4442801b0e9215d42c58b8b14a100d602c81d9006900de1b78077012200dc1588024806b0034149803511362ae46468577003626f45e285b10eca033402f804d00960ca40b88de0806b006c01a88a9114e005c6468870806b00342bb85750b22162c01a8c8d080a005c3998b8b139500d65778777002e017c4eb8cef027a00d2149c499001a0a4c00d876518ce17ac2df8ac3098a2af408986cd1f822afa287c00d0eee2bc425acf6d17150a4e14988a9114e3354458801b098a3f0437a88ab115a0b6408984b485270a4c5fd4405801a1de42ba8afd0b162e2a149c499001a006c05385eb003e1c9c4c48ccd1dca26120ecc059001a07642028293157631ac5624293801a00cc181850f115222cc00b863b13ae0a4c458450f801a15dc3018d770a1e275c677813d19f5143e00b8b00880b10140ecc499001a132c3208c13157615f42df860513ae0f4c65e8abf0bd633fc69b818115860994234850f03b118160068d0d157e01fc00d8604982700341818d19182533ee181800d19f5346600b88a90b0218245e4cd771601190600f84479cfa260a02cc0590c82111c6f98af715e224660e18f3d0789190602c86751572005400d8777000237dc57840a7803e25fa02cc059014e1344751800d0c8118163b28abd1de62b0a053c4d1177a2f541f5800d1e120c140a682e7123217fa02cc05913ae029c00f8bc912d2126400d86050e4e37cc00385eb13112f2626886050b522ef46f9846107d62f221dfc3bf10492f2600d8bc914ae333e5288ccf0e912f26439800719523462302c01b0c0a006c51e8749002a00046fb8a508c0b134424c8bc90c0a226c3b28ac1000e36e42f583eb185e2b0a302c015207e403c00085eb1f8203f46fb878080b302cc02c8806814f029c202c01f1eed029e774807909a23f8c1c88bbd13ae10141f582fb05ce181470a85b3014d3ba600d901109a23dc424c8bc91a9a005481f857d0bd63f0433285e11dd22c8281fc015201e00042f5877d1bee03f24cac481129f11ec4ca494b88f6211a426c579172612046d2894a8993253c264884c91c308f477388e103551c7600880070e3940f610d8bfaa077121481b5039943a283a81bcfb516492dbe2428b6e9cef3f3c73b46dd801a001c36e4769802a1da2277c00d000e1b6a0ecc1d909dd40d600680070dbd40ce00880070e252dbe2408b6e894f05142535031890212145724769800e1da2817c32f0c6d380670082cb1d1940b623d902b89022cc23b3c015000e1d9a814c4810f19409e07e8be4a04b37c45714e3992462b7471c8a44a0473eac810c47b16c5407e18f8d6aa03b11fc2428a54a037187c2f05019890a2de26c2c23f1b094056240880ca0271d242548a50a02320a423f882ca0131214524500589023d627ffc9f513423a6c59f4ffb943a1f3a7fcc48112e533ce0498cf2950312045404fef890225ba7f5c4811fbf12145404fdd890226427edc48116553f3e2428fb388f62cd27d7c481131d1f4624087d09eff12044a94f219efe2a4a4f7c48114cd26ee240847b14dd23e64f788f913752fee7908bfa95a711ec5694f979b5a2c4a7c6cb051ebf11fc58047cf8f9e283a10dc481090a086a7a2c4811e891f46242899e8cbb1974484814d0fa13d6623d8aa89ea32b9c4918a451b5a2b727a2c48516a53cd651e8ac7041a2afa4b0c70f125a240c4b0892e92572a345838a4f125636b457f4f278c2611dc5888a51161236b45474f2188fe3e32470c1c111c13c6e62982b49e3300146dc4f1582e23b0a787c1c51b91310600f8c409dd70cd46dc857507d62eac7614c4f88223c2c6e183131a11057e24d8eeb02be1cf25ccc36f17310d2650083490681104e21584128f9f28743e7442f8126313c2178dc89c2308043af44e79356139c4ff46358402176c70886351c7a26aa77bc3eb0fed3bae39e840d0431057e24a815f1ab630b276fc49b0e793ade24d8c3b881a1fda111c3910ec2117c19e84031402088a105c20f04151cf62068c3b185a36fc1a084531b6a1114383832701661cf2727cde3178232de6df8c64857b3d44280427d83e63ada105ccb7041609f415e8340882f10fc7278416872b11bc261850d07293b761978e8c991b32341eb42e98bfa18242fd82e89d9309047ad4ec58462373a6a8ce6f1aa233da319c40d06d60db41ea83c7088a3fe21dcc57d0bc2321c0f983b9046218cc7a24ec38c660142705c0131c1533362498ccc9d830bec6114ebd8b96180c0d44e9587e22eba4d9c9b31d8127e600189f89c4f08fc669ccd31dad386e1078cb7041609f415e801d068119be4dc866e9be711bc263878a9ad70e7c6114d6386f6358a2a9c57d028e37ca17cc9ff0a52154c17c8dbf06811ace28a8d4908aa389a107c3110ec2083a258c66519720c5c661821902c235ac25842239b8e030c1f285c6841f083c65b41d383a6088a122c3130d66091470d4e9189fa275a73ac95112aa01fc4a54e3588ee1b9228fc70b0355062e0d5818b0a3d36460bb89ea8307060c6c84273860609ca0d4cd3b066a05dc0d48f109c6316c4052c0cd0149))) (q (ReplayFast.packedGroup 6 0x214e24d831314020bdc21f81688f9f070c25a41ad93aa24dc6fc8b0681cb03940d64743847e1ff239fc1c1096b15f45be85e11c4906b639f801b10e606b44038a51096a28f20d6cc13077e126c2f587431d4612d40d68bfa8e873a8c25a8ee516111cfe00d873e86230c446b5473f89de2fec7c7849b0bd63f5473844b5801a12d2254c01711c9037600380010be6319c329885310863d94254813d05f6128406e46cd9c6a1b8201acf210f9e00d4709465f9dd62c02284cb1b078b05dc7e48eea855b070c72d41f18eca3eac56141a98f0207c4089865f1ccd00d601a873f0a120ab400d81a90c760f14366887300fe22c2366c63b1836275a1e2c1a9078a275c31d86cd161a2c2c3bd81771dd608c47d546cd90e2070c79e8efa83531d0c1e281a913ae0044003870f1fc61de20d4c3c513ae15f42c085770b7e173c3048bc503521dfc58d8ef316150f163668872855b14241568aef15e221ec55c83c5002a0b640898f3d1cce303c0de81c106de024403b892890f72a1c43d487183e202cc2d7450990e231ac15680350e7e3bfc4388919134a275c00d807f10e6319c2c085770b9e178431e8ea317f618643048bc50352132c2848b1a934b08f403f83f3175e2b042b08b1a923324644eb8c6f134a2afc5848fa1180202cc49749a5828a2df40e0801b024615f42df8c5a923331bc4d248b198ce160448c857690e322c42358870916300d415688b11dfd269611e83f31e022ec463048b19162258e003801b10e522c645889d7003616042be857710e6246630485cf178a06a45898e81161522c65d88f0890f7246457b48719fa62fea3a1ca871d151cfe01a80e580360392156c035055a21ec39f88b111561d0c3e186750576006c454889b0dea007c434801710e23c2c78682fb170a22b23a1c1430e7e22c4455840700fe226c45683071d4a3e9239fc4970e7e1f0c33a801b11521bd4003874311361fc67cc88808e873afc18988ad1e162ec4438473f838600340a180e90b7e164c2af823d10e23c2c17d803a855b00d43a1896314161fc433a82bb00362824501873f193e0b6463b82fb1e160ab23f8c123080e280c3f8807f188228324b1c497142219d400d8a0912c6280c64f893a92c72e2c24b831319b2007c785832912c6269478f8a0e98833424183801b17b21cfa5c5cb8b0cea28225c5ca0b14222e2c50183770fe2003c7338f4c97171fc4091801b0e7e31045c589a498831fc40018a07141d2e2e7858c4f17151d0e3a186751d15039607283be8e8700d43a1801b188131ae00a8ea298c3007c4c2402780be009a620c407188203941df863b098a125c091807f08ce21cc63385810b7e3a8c4eb901718b702cc4b04c41880e18ec60dc07f140e38fc0a28b1281cb050c4398c670b7e173c0728c691615304e00a800d102d1d0e3a1803497170bec5ec4b89803e262232fc2d9037a197c2d7493386863b9c3c0892d98ce173a3bac77d1f562c523a1c01b0e861dd2477c0fd1b291dd631d887318ce1b342c085e10c7a18642fd8ea317f6275c2658f0b0a120bec2548b0c8e87048c4398c670b7e1b344eb8f0b189e0bec18980e517b22092366c007140e37c458d465f86de37f46074035806a3c8231dc015000e1d9201ac0350f9d0ab662089a480b305c4775403580b200d448181c1003607660ec874880b3016401a849918b6006c31d801109321b24156463b8e1e3cf4496427384e60044156c2ad1e7a17ac58642ad8bd61e02139c70f125a3cf454385ae83e31e0479e8b0c80b3126401a801b00b207c448e876518ce2fa20f8c67500361dd424c81f1038213b43bc8f3d15f907c633a8c8d0559016601a801b0eea126402c8c851239016601a8059093207c45f4405980b2006c3ba892910be1f5413985770c06143c4eb8ccb125e2e24498450f81420ab600f88ee84e7126426885eb201a329202cc01b04e6070402c82ad15de1ddc1bc8dc9014d0ab618181c11e3a1d0c31d837900fe22a43bc8ee315fd016602c850f114d016626881c10e860dbc1b583eb1e3a016432f82ad00fe1df478c8b128cbf1e044588f19163509ce494885f0e1e09cc496463b8cbe24cc5618af716060de43a142ad89a2217c45381c100b201fc4564059801a306c2e1403580b20ab401a8885100e006c3a48007199e295c237839f05760b1452682fb056315dc3018f3114a9076679e8a5080b30ab401a80590036007c36681d911521f0c37a88b10166001c23782bb10e2318445341d980360764646863b05760ac400387808c77368441542b18576280418989d113120ca46a78de283b3006c24c81d9000e1b243c041d98932076431d8b8b01660ac44eb4b8b8fc220ac6358fd51059076624c81d88d9b12642f583d3800e21ca156c2ad001a00cc01a8059149e007c00d857d12d21d242df8c6b14b2132c5ea8d0901ca2942156c499001a00d402c82ad00360f4c2f586cd1b4222c2366c00d093217ac00f863b137232346d089d10f02262458a80cd1dc63cac026463b92fe2bdc6358fd515f10f4e01a8059055a006c24c800d0bd618ec458807f07a622b231dc01f093218ec4eb8cbd02e21b243c08b1b066a27e231dc49905630ac41f98ca88c0b13f44c342b18d922622156c00d1152006c3bc82b115de26e457f814d17b22df417d8fe708de0ab2158c499001a) (q (ReplayFast.packedGroup 6 0x35dc19a8f310eca18dc17d839118461df2071c141000e15f42bc85e10b66007c07189d70c26001c2be85e10b7e07047578da51896042411881eb020e05c4775806b130d050607c86a50d4e1c3c00881c1003e15f45be8b8118961c9c2f08191042207bc3bf8da508ee08d42e240e387ee37ec76488de80fb06a4037804b006a1e14003857d0b02178430485fb0282038c4178161003e2c644c6807d19122b1c059817480fb001c23284c700f905d66f98369164631b459240e3800e00042c788f701c62c620a0c0070b021824037804b006a24dc0e08b7d01c62c6419f8b1f066a3cc417d830109422b1c63f81e5086e1a3a071c007092a123c03ec5eb164501be00d806e805f00bc01f406f828201bc03e8779149e001c7b18b0080fb050401a804b00de01f409f817509de001c3a4870f047e007c393818b0b9e1784071812883170fc42da8ec90a1d05d61f8857d1ea616042e785e10ca61b1452a86190c123b6c321823f05060b9c0c58cae828300d4025806f00fa04fc5838a5b126e1e1458f800709fa36444eb80b3105d04fe07c8afb0d761af43bb8929149a001c11f88770afa00047b18caf0ffa332457b85e1027e05040a2882102ea06ac579901f037e2ae414f8df7003e17bc7a7897e80fb08bc03e82610022202c5274261838200441f8857d0b0215e46258b7d17022ed42f086190b3a08440c8832b066636941418a37047e08d411d837306ea1ac42f8422f80222bec4058a4c80df006c1e9803500de38ec0d4822f1d1600d41f8857d1ea616046088bb512621b1436386190c120cac1998161035a0d841738b1303860f2c210830117e908be74584ef07e23d4c2c088290c32182443f828314620b9c589836f1d822b020b0c49502c219940598260835b1784255850e80df006c03781c1002206a40d6857d18962e042f081eb021237ec6d2810713ae08c40b8865e835b0fc40e08011035a3d4c79e8b0a835b36e43bf41a980963bfa072c1c100220dec2de8d6280df00d47cd81c100dd012e00d80e50352012c01a822f087e0d741c7863b035a03e42cf84df185e0fac206801f0912269c6548968835b0d6c49b81ad185e1b641f5801f1e02263221fc1a9087e0d76249846906b910fe01a80e50352012c117807d087e10341c7856117e20dbc0e0887309ee2c246d68a50887f07043e481ab0bc2176463385bb0e9231643be438f88de0e3c5d2407d838201f2117c01b03e218ec21f8d31096a06f43098393003e01dc34a822f09e110fe0f8852486bb30a45fd41698efa3cf4584407d8f0a01be79e8b108097006c02581a901ca00d403e863b00de0d7428e8493197208642348c29087e168405981688b43240c49a8f4f003e237a28ec35d0c76137c2cf851d15fe1234527451d81f2007c2d08489847e3d8c2c08579000232bc6648655172605140a0813f02ea147432186c30efa26140f681f31bee12222d0c9691e8e02cc4d3459f9206123449744df8c7628f41f38fcb157d0d7631d8ac70f0a24dc0008df7162101be31d81c106ba124c10c83eb09be15840378803149d01be0e083791b563bd45cd860f0b42170411f85f300de3abc7de87488ac307041f387651f4e06aa26fcb070c2a2b1a1aec06706ba019c7938f9714a901f6337831308de0b141cf835d00fa240c49784df0e1d01f6337846f06260b141cf835d12560dbc00881c1003e01f44c28dad12d10d7658c8a5b0f0a24dc0a280070d81012e00d803501ca07c4025835d0c26143e05989d686bb18ec745849b09da3a8a025c35d00361494287863b0482007c000856103c2012c3bc41e18aee16c41fa81e11b35158655d8f4712ed149631d873e86bb2c1c5638017003e26320d4c03501ca38ec0d4835d0ac214942498317185a274400d868a8a4b38ec00d85af0c7614940e1868b1e6a02cc0e1859f047e294c481837f1b4e16f67fe80708b3f2e542cf85dd06fe172c4978dc1120516be75f831d0b5e274218ec313081a1834257831d0d5236ba2b0c01b006a03940d4835d0b7a38ec31d8621092608641f5868903861a2c05986910ac208fc1f38749135e1cf627b8a508ac3070c2b08b9b06f62472348ca4f10ee1de2345c9a710ee1cca344c9d116062b0c0598e6b1939188601a80e503520d742de8e3b0a4a16bc01a80b303863cd431d892b03ca0e941bb859f047e294c29c86950d21167e0e18b95187217843ed85390b3e17e45cb8d2900de008c3be45bd803619bc71d801f0a4a16bc059892b0c4208fc3a4896914a216f44814621972a176431085bb0eea358c4b045af934e0b1c4e64525962a1e0452b84df800e123611f8fca86bb06a401a80e50db20d7400d863b069208641f58f011bde2e221aecebf00360d263ba89330e923eac52b42738a72070c1bf8da7187218fc11885c11c8d08966988ede83c30d7460841a9806a039471d81a9003634c401a81f104e63a2c1a481c305b6126c2a48ea30e7a272c4e6873318a614e4089868b0d12393411281e086932c344e88eb71f1507c624d8313140207c417b8c2d067a088c43c852484e70d6c0f88e7119aa3a8a0f8c49b0626280442982f7016610fc1a441a99a6238ec13981a9003609045ca85d90b76178463381c30eea07c43bd85391f5a123426f42738142126c00d8853044616bc13941a9961a2b0c00a801b0351) (ReplayFast.packedGroup 6 0x3afc00f89ad090200fc2378087073e0204162408786563cf44f0403f8902021c01f81c316fa05144f4403f8aee172c2bc895f0fda0ed463d8b7d02520dbc01f408791ea2df40a287ed11e226cc4ae4081974a0bec1ae40578e3e1cec39787370b020ed40a28f070c320d7c5be8caf0af20dbc111803f834e0202016c01f1d7e01bc01a803f00ae30ac1cf846f174a0b1418780c3005a0a9c0634057855e3afc03380570afa173c75f80871be208f477385d11335021e2be85bf090229fc7798a6e80af15e42d3857d0bc2173c13a827d019a31ec1da808703de07b406c808304d60f440e18df1172a025c5be8b810d4608cc2d68160807f15f42e785bf003e00fc130805705e2281c7738b4c80af13642be85e10b9e015c503823d1dce23840d58f47038239d202bc481053d00fe2be85e10b9e098401f89ef1be23b9c5a7403f807e08f47738915035500fe4868c4b16fa2e040f5813d02120cec189803f06e61184083805719b10dce5d28a210862300a19dc90d0cba36ec1bd8a79029a0cea130c57d0bc21204130435d8fce2f647b287ea869329dc771880c86673afc5b6432b838223ca178c9051e26298a14fc46f053e0704485429f8afa178479e84ab090a2a0c24b8be514e509f63a68ee70f2d09d63918ee70e5509ae2bc85a7019a3e0463d83b507da0e0404142618e32302c3a9422383821c620d6c007001a1b4c81a8bf70db901be0378173800e00d424088d1006905be23084650f1501be037813f9c2e00d2037c9d702de038c037801f006a05cc11182610afa17840d685810bf618242fe813e8447007c24d85eb0446098661783eb1952253a111c49b0af216cc2d38675133a2ddc13e8ec91dee2dd20b9c03501c605bc0b942099ffe02ac7a3898e82e7007c4a78e85002e3a9a0b7c9d701c601bc01a816f044637cc2be85e10b0218240b983690412070c255903a84132cec0558b7682e737cc24c85eb204105be01a80e300de05bc0b98c2b08de0e7c1628351003e368410484c31eba0b7c22c845514e20e5413b854c841308245a98b551322325c59542099a4215020b9c57d0bc2007c0b981c30bd612ac13a4173967634845a8416f81c601bc00f8035093626e42f5817318560e7c2378aaf174a0c3c6d0816f005a030a0b9c5790b4e12d40de8a19133a03341da8c7b1d5a020a037c03500de01f60088007041101be00f80e300de21940e086ff00d621ba037c06f01c600d413089d70b0201f40b9822f8e3224f4491833105d106b60e185eb095609aa0b9c01f045d01f66fa817304d601f40d6426b88ca126424a8b3f15ce40345b841739bea007c135827500fb15f42f08173185201f2135c26b0bd609d624c8fff16a9098601a873f1cd108be4a088e3002e248a0bac9250952250a037c0e3006a01bc0ba89d704c22a1c11784990dfe236446a82411f55098600f886f11863a6c45c417580de038c39f886480df038c01a806f13ae15f42f08175150e09844a881c30bd612ac24c895484c32a1c2bc859d003e07046fa81ad08c2119424c8a2f0f6a2e644d041ad9bea007c2f581ad16ed05d60ba89411a4224f20bacdf502ea126459f82359a422d520bac01f0bd605d42378fd500fb37d40e0857d0bc2007c0d58231027605c403e8be3134105d66fa8175035b07042be85e102e606ac6788231027605c403e899c80df038c037873f11e501be24d80e3003e17ac0378675150e06b44a881c11bea01ac4d1406f893617ac071801f0e7e254424d80351faa250403788e2845f2a1c2f58e0c835b17ac3dc8df50e3506a6242870283171ed45aa8a3b15cd05d65a08d2116ad04fe59d8ae304ea1ec2071c481006902ae1988b8c80fb15d45d58a1f0b56331c19b8b3c80df3de47bf40599dae2f7469640359ff63c84709801b0069012e6c28143174500d603e804b006a0164055806f016613ba037c0ab006a012c037807d01c6016409f81750af2062c11f8877195e06a41788508835302cc323418b80de01f401a804b027e0164071817514aa15f431e8f631b7211fc1f58a59185e133452b836b03863eac1b78d3482eb00d4025807d01c61d247b1877e815700d4025806f00fa038c02c813f0f92275c05584ef0c7637cc1c88419069102ae1fb8fc70af216cc0558fc50283007c4b440e3827e296c3c2800701c6050458f41618322161a0a0c0070789038e52d87c901c5016609f814102c20164481870f000e3d8c498405981f200440e08059003e15f42bc8b7d1702312c2f0859d032208446d28a37047e08d411d86b10e9225a414f8f3d0b5617ba02cc1c1002215f45c08c4b0bc204240f58da5020e08c402c4161827e1f244eb83f702c2240c5d7893082c300446fa413f845e04fa0a0ca5b15f61e1449b800703822df407182310f9204947758b1e81c73d8458f407d80de06a403e80e30282007c0b0800702ea143a0b0c06f009606a403e80e3006a050400f872702c218ec059836913ae325c3c1416181c615f42c081ad0c121dfc0e18d3b1e4a1e020a0c0e309de0504000858f02c220a447b8b13092a123c2f58b1a82c31604304857d0c7a36e479883eb05f6062c0b081c30bd63eac232851b195a0daa0c5c391177a118c16241758af216cc1fb8db91d92261a0b0c5810c1236e41f58c2f105635dc561414189de1b6c2c086090efe))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc03789ef03e2070c7688ed280df29a40f8806f107908ce01a8ebf046609843e78275890229da130c233006a00a407181ef04c202cc0f8826b08f60394483426b88f629d2130c1c31da200d411cc48108f6210a119c035046600a211ac48116d908ce07181ef00de088c0f88eb884471204427406f80de12045b141ef892e10447858dc3061e0c4c1eb81ef111e222c3df8bb90bea08c4299848509962242107c9f918962e040b88e2a83df10446e18f0b05f60c4c240834882f3203c7718a7881c7038c0bc8ebf035907b637e82c70e0906b62be85bf0bc206b40e18b9501d208fc0a287ae835b1ee424687aa82f3038c2088dc31e160c4c24087b103863b545be81450dc5038e07181790e9a1f3c3cc417982f202cc75f81f10e121d543a880e50eb105e6240814d0f62070c25a8ebf0ea1053600085bb0f62070c25a80e9029a1b5a0b0c7590bd61ee2071c4111e16370c18983d70eaa1d4436b81c31bd5031e19882d50705025e01a80e31eb1020662e8cdc805300d4014900480df0b5c0404029806a01bc014800713ae025c3de86ed0dde1bc406386f702c21c0480f8df30dfa1be4773861f0b9d058611e8343172a1bf42f084190c3e0e4437c40c7847a1bbc3de80070022003475f86fd06863b9c38085cd03da0aec0f74097805200540378035018e025c11e8161035a2a1c60f8767185e0cc41f5857b019a05e20d6c007002a06b43b48767003e2fdc39241ad835a001c008820f203e1c448198bf7003e1ca2107c00702ea0cc4107846f047a05147738bd70b9e0bec30382c51bfe0e7c8194175800e40a20b0c007002a3a740ba823d000e0044006816108d6088c5ca85e10bba181c2e58f1104660c7c61183910e3108ce003800d0b0a1b7473980ab0dd5088e373871b072210620b0c00700221cd41988161099a12143db83430f5905860b083431dce1c6c2e78c63177905d611e8007002a06b40ba82230ed21d9c3b8901b1729088e11e846b063e308c1b782231fa608cc3cc87870f3a2e5431580aa846708cc1988e1d18e2070c3dc42338f2637a43c74223844612143cd4223890a1e447cf87b682eb05d439a820f8f2e2fdc00f872a835b007c0d64175893e0d0c77387350f32173c1988d40818f001c008800d002a025c06381751d3a07b66f9838f0da105d6063823d000e0044006801503da083c0ba846f04463afc5d2839f0e2d088e2c283110dc5083e107807f0ed9083e15d807f0dc507b6063823d002a3b9c2e681ed02ea07be23781ef06262e9451086bf073e0e6c104c8fd19b507be2378007001a161481a86eb073e0fd4242865109861ba20f6c007002a101c74e41bf8ee21b9c38d816f062633641c8833d05ed05d63b486f317de05e2063c007018e08f4003801502ea13843b8876d04322e541f585e10b6a3ec40bcc01f0e4105d675f816189021ea2063c3430e19025e0038286805300a409f402d88f62222014c06f006a00b44eb85810afa18242e785e1018e025c0b08a071dce05d40148331176a02ac1f58c2f05d205e403f87b482f3302c38b402982ea15f42e78ee7140e1e3416a80e1140e17840008b3f1c7e37d42558029127905d650385810c1205d40bc8331176a02ac1f58ff715cd05e65438acc82eb15f42e78ee7140e03841988bb5079238fc1f582fb027a30bc7fb8bed1c7105860b085811f220cc424082e90ea505862c086091f220cc42408a4516920b9204bc03500de00b44eb80c7012e281c2c0860902c205d4055823482eb05845038b2b140e1604304801f041105862be85cf1dce281c0b083310792348471f82fb027a2fb45a641618afa173c7738a0701c301fc59c4097812e275a063c035005a275c03780c7140e37c411e8160805303840144161a0461ec2063ceb90afa031c240857d0bc2317c0e18b8104222df40c88b95046608e42d280f90d6a17a42ea8179143e007c4b740c78b7e1d2c7798a5e812f12045338d2114c100b601a802d018e05840ba85810bf606fc0f68097159d07b678d82fb1a0506fe00085bb037e07b404bc23f1ec612146578145012d07b64e28df3041e23e20dfc40b185e3fdc4df88ed1e261cc20bac161018e00b401a8579172605d45ca823f090219d44fa4175890227c20b0c0c700de26b401a40c7805a00d42c0857d0af217ec2d98161140e05d40df882706de07b42e78ee7003e2fc41f584851f62031a0f6ce3305f6340c16a857d1be2281c2f0800116ee38fc6fa84ab01c200a44a841bf8afa281c0df85cf1dce12145438ae5199a2b720dfc57d0b9e3b9c5038df1066640920baca0711a1058601a806f137502060898026805b00d404089dd010200b401a84810b0200042fd8e8f1382209c1bc88f31bee278204bc9f3199a27a2048ce33010f33f47c04081805a00d4037808113de281c7424081803e15f42f085cf0102281c6f8823d1dce06ac0e080870122005c2428097018f267c6668998812f0b540e08df1000205d401480e11c7d024611e8a07012e25e42be85e1047a06ac0de85790b4e03347bc83b518f6020c1b7809100ee0f3c6668920812f07842428aeb15d211ec47740878afa17840d581c1037e021c00b872c810f09ac3924081803e2e4400b8fee80af0ddc413403f948e29e4772880e805b00d4037801f1d7e00b402b803f1352276c74089d8807f) (q (ReplayFast.packedGroup 6 0xd40128029007e0132037c9990e5a031c4bc404d806a12048104025804a012e8168034807f0cc42be85e1172a08c40e18c4b03d62e04084857517562ed41f58f15020d0096014803500de009433a840d007e0134706804b0432028405c81ec81432294163889e8097070c33a80a1009602e602b8f990bf5012e382804b0d9d0286452804b0f81013601f804d044a00b2026c03f009a02840e1840d01720b5424280cf11221efc61d8c1d0926222a05cc6f11d6e06a2050c8831d6e228a026c88f1d6e08ca01fc03f009a02842068219017219d42c081ad0bf6015a05cc40d043219d4575848d15bd013602680a1838610342be8b811896178408481eb172a041c00f8231016236d444c404d807e19d42c0857d02be17ec2e7804d00af0b54206882719be0dbc17d86aa807f103402b803f0172089414380e301ca11941b580a106d9039616a840d043230b461d82fb19be17dc311848514f602cc6d3890e81c719d413540b9881a19d405c82d5019e038c232849306d612041b78a771e722032071cc2d05f638ca067cde31eae0bec07340b9838603e405c87cf0b4a1b5c3518fbf1702312c2be8149029608442f08b9508f608ec2e240b98eb2126c0b0403f80ae103401f8225090a29242668bbb06d6028605c8db280af015c05082251d71028638680a1101e3adc242885481433b94719823505f6124c6164057881a291c75b8ae9077205e2012c06f005200d401280a1019e03e40718e651c420ddc02b8705047e2e542f182c881c7237445087430f96038c059885c81c7231409180e31f32124c77a80b310c5033e0508f0b05f6125c06781c301ca1fc437c82d51f32039e2fd8cde81cb125c2088dbf1e163ac476a87c11e1a0c5410688a2819f3c2c17d87011c662282050c0f90142126c7068f571cca220471040a1910e1bc4447805711050096037803502ba0094050857d0bc212045ca823f15ce08545aa40a1804a05740378029006a028406780f901ca27bc2588481169a2d5413980b31281039666a837700ae16943ac86a30592070c2e085e3174e039c5ca8c5f032209a411d821108f61712067c03500de2b4401a806f019e126c5c840cf806a00a4037815d004a028474e803303860b842f585a514961ab40678a43062e086405983eb03ca26bc1d28901173615fc346892717c209a411d853b06120444087860a819f00a403780e501662402050c0f9007e028402b80cf093627ba067c0f900ae17ac4f7405785aa070c721805706ee30341d08a2d022617ec2fb83ad0bc6188c5ca81f518bd028610a87cf0e9900fe050803f0926126c13a403f807e070c2f5820f066e2912050c1c31da20aca01fc7cf0e8d009601f815d006a01bc01480a10b0215f42fd85cf004a053424080cf104e2d441bc826103de0244059801f11c909860a28129047e02cc4ab40cf8afa17843dc823f0166147a012c57d0b9e013424080cf02be07bc0128b571b0a20f20f7c49316d900960128091003e1f920afc6e70e861ee2067c49f028a06b46578ee5047e215a026caeb1b0a207201fc0351d3e00d4014806f007e00d4037814d090229fc014849b09da02cc4a8403f9d3e1c34050803f029a08d42498223004b0b5402f80270002160471981110b1217f470382fb004a0bd4194804d13f20b3414280ce829b1204571403f893e053401f815f05f6378c1f581ef1dca088a0f7cf8102f3007c4bd415f9dc6088a0a6c481029905760378029006a125c2088eb11e1636fc17d815f02ba05e47868315041a070c5be8145016612142858c8115c105e60e184971daa2df40a2801917ca121440f893b107d057620884971b7e3c2c758817903de3c3418a815d14ca290c3a8820d074229ea0f7cf0b05f63ac4194849707ae070c0f78e33041f083c40241ef8e8e24ec3a641799e160bec7588411092e36fc24f8179062a057410681ef05ba402469e83a1003e25c2106c49717ca2fe463e41ef8e8e1d3469e801f0e4505e624f8411092e36fc7858c651d61057e0148f0b05f601bc01a815f02f207bc7868adf1c661eaa0f7c1ef1f9a38cc40e41ef892e1b9c3b884851036409c3db4179806a00a4037815f1e160bec758841102f205142c08b7d0bf6070405989251a8e1c2a0bcc49f092e32da0afcf0b05f605e40af8f0d07ae1d547198a4682bf057c0ae8a7882f3127c0af8eb902bb3c2c18a8eb10822125c0ae825d1aea153c6a2415f9e160bec1eb81790ea9038e44788d3041a2372037c02900de038c6cc80350cea3afc18e815f038607bc15684c9009621dc37141ef838636640f787511212007c035896c83df070c18e8ed12029057e6cc831d01c6057c33a81ee82bf24344078ed114f1038e6cc815e80df038c03780350052098475f827d038611ec467820d118d09f646988dd041a1d0c42e80b30f950986091849708223c2c6e1830f0626137423d88cb0386157c76a85f5046214cc24284cb0f9908ce24288da83df120411940e380de00d401480e3090215f42df81ef1d7e08cc0e188771de603a40a28b60846715f42f085cf04662dcc11f8d851b4a212c059894c84670514657823f16ed07be2be85bf090210447858dc305f60c4c7e681ef038603a40a2884883df3c2c189884e80df04fc01a802901c607bc75f823300de09843e78a6484c300d401480e303de) (ReplayFast.packedGroup 6 0x12c012812501d200540898feb15ae007c02d83b3133d044e2c081130c322ac46d58361133e254c1bb81ff1b3e2dd2092c48101b103a600a84810249016e00a8e99093632ec6db805b02fa04f41f583630c1e1d042dd826501d207dc0de81b2824b0ed403c8c1107d6044c5368fdf00b7126c65d8de500b62f02089c3f5203103f606c804b004a03f4100861717d606f41188125022504fe30b81bd024b005405c41139f0e26ea07ec0d900960094240811301fa121400f899e81fb134c00a858119ca186423d8ecf01fa2f4a089cf871fd503660258015004a2fec267801f0402185c0dd81bd046203644348125022626aa092c201099e06ec1188617037a005450b80b911090366100801f01b226ac2238201099e06ec1188617037a0054089c0b90402133c0dd86170452037400d87490226295c70289031cf62942089c01b0e92080430b81bd06ee1cf206ece990936037206cc201099e06ec1188617037a006c24b8d95142e00540ec8ded1ec224ec5c080fd02261dfa043c47f0a61013600f898a8097021c0258ad10096021c732804d003e036402580870292049470c813f00361c82092c007024a00920a4c0250402007c26781491fd21d7c00d81bb04622b2c198814b12f225f474a896682970ed45e58481031505264eb8acb1dba0fcc7c08978827f0cc41da8bcb00361bca06cc04b010e0364003801b1d39049600d87e281b30094043804b009a03640878b910223080426780e6821f08042678e99093626ac30b81bb0452037608a8d2f1ca1036610084cf1f0e15dc30b81bb0b9606f41188b81021239440b8812b172101f600d8772809b021c818804b810e012c00d80071d2e001c6628007009a007c00680d90d9a275c059807c81b3001c0ba8bf70e510136012810f01b203740038011001a080426784810e32013470281ca821f001c291404b80963a1c0434091803e3f72025c01b0096021c04880250402133c4dd80e78c2e06ec072c1bd01c308c405c40dd8402133c24b84070c2e0be40dd40918436021a025c02501b2021c02580dd1c5200940488fcf154e40da06ec485010d012e0128091003e07c475f84851ed6126c2408b6f0fa2214402587b2810f258c04340d984023ee41614087810e384a048c49909a62f543648090817333245c08171156d025e0dd82311ea63d84526408797f6021c012809701b22c2c00085bb0171036610084cf08ee29440bb8629199102e6100801b0c2e2dfc439409785863a8a043c0871d46009404b864109a62fec7f489d717aa150c23b8f2d15e1025e5fd82011f723e3a048c4d304b212647dc8c8b03fa361c13c8d16810f021c01280911a1e2af2048c087004a3e1c0488a50810f021c0128d0f1d45021e04380250123006c2698bfb0402301c67281bd02d1021e0128f871dd900d611e80a8804b00d40128a1c810b0ed4699407188f62b62012c01b004901be5e28ebc80af0cc42c084fb089d01461c4840b1a7e0bbc160402582e60092026c6e501661c62025c0871dc500960128096807f0b545bd8e3305963df2014c01f10d5009609f8025006a00fc014804b0002166c2c0833105c212045da83eb185e2fc4117836f038201c2025c33105fe3fda014c025007e00a401a804b150e01342be85e100a2120423d8b37047e1d0c6d2893d016620d2028c57d0b7e2a1c0268fe10902038462c893c809b131c306840d08ce30bc24986750246160424085fb1ea2015c468404b804a00fc025803508f6120426380290c1a2f1c537403f806a00a4012804d00a202140378331090200fc5aa874319a202cc41d4085806a00a4012804d00a201bc19883c9176a0bec1f58091010a3a142be85cf18d2334405982a8810b0cc401f406f80de16041988bb507e20fbc1e482fb0c32136401f84fb010a1ae406c801f12f902162378c19010a007c474406f86620f2417d8bb507d6024401f806e812336f45f682311f8501be240809106620f242c084fb176a0fbc318861909b202e406c801f00dd03661da80d91b260d1c3f940b98ace158c25186b681230cc41e482fb0b02186423780851832007c4714085876a364c63987f280a3013401a80250052014404285810afa16fc04885e1090202e47ed8469092630a42428b590e8608fc41f8da50166251205ccb55091a2d32048c07f0bf602445648b290f0e219c62c8831016624e2048c4c50c621044785849705f611ec06e8b44810b40b40428481017211a42498c29090a120457287b30122007c3e840b9817211ec0a28caf01c708fc5b3408580fe12042c0902d098a18c42088eb11e16125c6df82fb010903760a284a70c4e32ba042c341089614ac29b84a715ba38cc3d44051806a013401280290902014423d8085199a40aa042cebf1f9d0146028808501732dc43a1823f109a02cc4244085880e2ce2028c145195e11ec11f8b67080e2cc2026c035009a26ec01a802900a23a1c1988481176a0fc423d8b6680a30cc42ba8bab197a05c402880cb04ba02145da404d806a013405c902c819f0af428140b9806a26ec0148025006a126c2be8bcd17d21214240847b000217cc24d84d9128e2d946148fd501fa2b5443380b301b9028657681f110b1013601a902d006a00a464689ba804b009409f403f838215f42ba8bb516fa17845d583eb035608c40928ec2804b))) (q (ReplayFast.packedGroup 6 0x2c941f585db040226ac67b8ff71ddd022e00d877e80b700a4010802509aa016c05181b9005a013405785db003625dc4c381bd17aa1c9c0bb8985000e022a051c0250052008402d8086809705dc19a80a30095016e10b89d7049e135406680d900b60244100801b182a08c40538ac10efe2f540038542814f0cd443a4091963a0f84025405b89aa016c100801b142e3a843a48a3d14aa0eac0038db91c960fac296405b83722962025c4d5066a05dc2ca859907d608c47378ced0a5e14d42758491029d008601280290042021c02680af088d00b65d6896880433bfc0108079009600b400a82af00520094053805b081a12e4737849306de037452c8efd162e0bcc0a2809081bb33dc73783d507fe176c10089ab09d20ea4059829c80b7029c26a80dd00b603862ed8201037a038460a405b963a016c4e940dd94b2176c72b8201037a30545c0826302120a2472840a789ea06c41f5840d04623c044e985db040203744d54021809600b4012802909f239dc27c8079002a029c010840d1cde3bf464182f2804311fc58f89cf1d12090c0a1814500423c0202dc5e71e0e016a053c015203a13d40d8825707d608c478089c6809700b4012804b0051024617d842c8097012c33a8af9142e0394526404b8cea0c92016c029004a00b40258091014e039c074cac5015e25da073c029004a039c0a08245003e1f844c6898b01fa00342ed8959037a386c1218ded1309039e27a81b10936007c30d8635131502460168086809700b401280291766029a016c02500521354016804b01222ae457c80978bb6395c10089ab150e08a40f483910f1638f4692409180f2009401480911f1e03f4073809701d103f6012840d1cde03f42ed8e57040226ac11484e900ea07a207ec40d1cde2b1477e8fed05e503a64de89d30bb608040de8c151c3608c46f689cc812313d40d883eb0462024478080e7801a001c00d86db048a18ea048c1b109ea186c20684d513a62f1c2ed820109cd012e0128029005a13e473b84f900f2012c2068d511dfa0bcc22187071a99012e02584f90ab20234073800d000e28ac06680e901fa090c04881770aa219cc33f8d73179d03f65638245105d03a651e8245100d039e80e8097137a273c122817713d61fa204bc4d50afa33942e7809702863c0c3248b1e812f016c048cac1048a20a202dc57d0b9e3c5c6758329105e32e458c404b89aa13d40d8849b1ae20fac11889c71e020034003801b0eca091436d402d805a012c100801b142e305433a823115ea29343bb892d1e21012e5d98af8805b13e45d98e76805300a401688c3090200b401488a8805b012c01680290121012e04b802d0052016c0258015004a3f6c07389d71e8a133c1008e0903761d7c0de8231090202e453340e786622ed41fb8e82812f025c016802900b6012c00a802501ce03a42408f4501ca299a074c02d00960054012833913ae2f0c50f40e7804a2cb459582011fd20cdc4eb8f171f72297204bc485005b00a402d804b002a00940168097160a2bbc5838201099e2c046c189c91c121d7c0dd81bd01c2293a04bc029005a016c0258015004a007c5828aef13023fa407e8b0113ae3cb4527402d9ebe00a604b80e70052007c240886e805300a40738097009600541da802d0b02120430c8cbf11b100b602580e7090a025c012802d0902039446b402d81ce025c07e802c8053025c02d802901ce025c025805b004a03a445e801b0dee1a4c60688611c0a22ea074c48501cf039c012804b002a044407440e7812e012c02d8015004a039c07484cf0402006c30b81bd0dea22143af89d71d1a3cf440a40e9812e22cc04b88ae81cf025c02d88a6812f012c00a809700ae012c01280e901ce133c10081bb046204fa074c09700b6007c7d7805b012e039c07480250402133c0dd8231004a3dbc5f7848113ae095c53040e9804a285c7c840e7812e309c02d8fb2812f309c025805b002a009407380e90246042c0898125099e007c100898d012e261a092c0250096309c07380e902160134089c015022200542c086090c322c941f88571146236ac4eb882d016624d2085c0e901ce309c0258015004a042c089801f1fd218144eb4113804a012c61380e701d20134085c4d30a2e00542c08ce50bce186431f80e5162e20b403f86cb002a0004590837719c2193464089d707620ebc059810b038e24d2072c01501c9039e613804b00b600940748af9099e00540738af881fb06e401240e981b2016c0258015004a03a452c8a4d14aa133c1008f5309fa06ec52d825b13ad03a606c805b0096005401280e9014e0134267801f040218143af89d681d30364025805b002a009407480fd163a2be47a98b2481fb133c10081bb0ebe08c44eb8eb51e0103a650b8339163a3a4457c40d989f22fea02dc05b1c46016c0258015004a036424280e9090204445a940e584022fac0728c0681d31214074848116a6043c53340e99f0e27ba06cc05b004a03647af80e916022c1426782011c12006c0dd81bd0ef208c478885c90b76398c57e40e9960a043c52740dd8452037206cc05b0096005401280d91f0e293c582820117d62c041188f6081b33d7c02dc05b004a012c06c80150222086a073c20101cd016e07e80d90096009402d801f0036043c240896f0ea61a4c606890b1c0a29fa02dc0fd01b2) (q (ReplayFast.packedGroup 6 0x5440798197026503a679b815903f2118423180ef194e04dc0db821f023a047a073cf9d1d5103960ea8d5501e9038669184c106a6116c2a584b281bb0a6c05885570825036e22a843d0881016e09d805b026d03661ef80da818f08fc58f40b98af215dc11f865a815b076c5ff40a18bf2181c0564055814232e402a8d8a815f003c67a85830b8502b60078303192a28c2055c30106060062053c16701e5025e265849904a6155404b40a3801e201a050ccb91b16363c10c4097885214d2048c93f196102360ea87d2810f339c23985ed01ed01f63b0816f06260afc66c4025831e0b9a006c1a3001a0e7c5db8c2b10fa30640ef84db1a0e009203cc23f1dad01c63038b9f05ce3154141406f9af2145202dc15104a20992026c00310fd012e2398c56804f000c0134049a0623532016cea71d4500a600e8006804b0f8c116400d88d60032011cb8f1e61005602484150325004668e8290801b0c6c1ce82c4800f3fec01280290046080460a85db09aa0134003821700223fd2003c023004a080401484d5182a00b47fa85db009a395c11480151ca2042400d8007001a1bbc7a5402d804a00a4011804d000e285c01680250052008c1008c150462176c0de801b000e012c37780b88097009401480230402305411885db037a006c00384d5001a140429480b9177a1bb2016c88d09022212011c0071c29008622b8326800f00940148023015e001c4ca8020802b0a2408a8262800f009401480230bb608040268c15000e085c4d58011812200365438eee800f00940148023009a003401082010902006c26a802d13ae00540258011000e1c643b781d306d233e41408bbc80970094014802301c20032016c201182a176c00d8e57024619d44d5826304520482011c21b004100360108025005213540068201005a008c00a89d70ebe26ea00ac0150402305411885db037a006c7808581170212041f585fb021239bc728836f02e2209c50f878c804700340258022809b080460a837d19ed012e0128029040213543af89bb0041008e014802d067e009400685db037a006c1008079004202344eb8ea1019a0eac72c804b090229843a98331000e19ac7e880231701012e1de8201182a176c50b84bd13fe2a1c753402d804a00a4006802d0bb619d426a840d07fe03745de82451a2500b62ed82010cea26ac114810f182a006c72b812104c50036010802500520134006802d00963fac26a81391a7200547d9848116de031c00d87b280972a0426a82570ebe0e9c6d881fd07fe012c1d58d250fde09dc689815304c9012e26a875f03d604e42409031003633e4628402d8052003419f804d0042009404689d7005a005402581b9150100b654080cd005a156403783ab1a4a33dc1f58071000e3ed402d83310af61a1c118851919da15ac34240718ab203342c08f010c1208c4676856b00e202ac59e83370d0e14643424071968636e45bc406f819a01e402580071f6a016c19883f70d020d14341405b80361e42025c5811f9e40dc30480aa805b12647dc8259035e05f409a8155009601c2006c04d004200a4012800d0972126c540400d80420094014802d075633dc1f5800d002a3fac0d8823100b500360128029005a0eac67b83eb1a4a013400689b1149209141c888110406243a006c025005206c4118800d00b73c044db400d801a001c00d807d048a1ba2016c02500520084026802d002a2a0427a81b107d608c478089b4805b0094010804d00b63fac012802909ea06c41f58231005a01bc7808007003601f470d87ac80df270c10589ec805b00a401281b1046213d41f5806f136e3d6c780802d0b6a00440038653003601f47248a87037d01be050802d13ed016e7c38a80809b1214010404b950e1592016c00d1da204347a440218052009406c806f02260094014808701b201bc016804b0216016c1578021066a05dc67189d701fa0132037c08701b2012c02d82af0042009401480a713ae01bc58e8201182a024605680dc80df0054157806f06ca0372037ca5900361e0c0378c90810f0364025802100520094043809701220cd4089409789aa007c0734091804a00a408589d7171a17fc2dd801f1316176c00d81bd0e4e398c4c1408781b2012c02d8015004200a4012809113ae021c58f8b1d1d8a3f1a048c01509aa1d7c6b88201092a403458b4087866a13542c08d830b2e170c2c681711632330c417404b80b600540148021004a085c4eb80d90372021c01680e5042e275c1278b1d07c2012a043c24f019a15f42e780870bb608040de8c15170208c4084810702e2165c095833514a9021e0488a5880b70084014802500b6025c04380e9014600b40888113930e02bc58e411189aa01342ed8e57040226ac5438c15045208c40f48ab3175d042e59280af1319039e708898a8147009400f82c31315021e043809780b6009401484d501b2028c56080971639028e0108029004a016c06c80a3014e275c79780e7158a03f61008c150a8a0372073c0250052135404b8bfa814f029c58f8a550036359c003877e814f033419a80a7000e3e6c1fb8bf30b2a08c46e78a58814f0cd478b8d8314b5028e26a80a30ebe35c41d381eb040206f4562801b02de1e0c38e842f1269028e4eb80a315820b0c58e40a3866a028c0038f9b17e608c460a82011f51028e6c18db9158e) (ReplayFast.packedGroup 6 0x84073827f04e20a840ab8f43017e2edc0778461026a03fc00a803f019e40f2072c1ad02c2118c0d880e51e86006c07340b5835a07540ed81df02c206b461f8265030240f4102806b020e119423180eb1abd01ae0b081ad187e09940c082051a92041c146806a811b05840d68c3f016a02340b080b5035a30c4231847308e2006c0768d1b003a30fc01082db0216062a076c42b071902d60b081ad003a30fc00d8d1b003e008415082a30302022407680e7032602d402d82db021611940c5d03d01b6099c1c383db077631141f440ed835a058400f801b05420a8c0c080ed0112062c09b80f302661194081828d02d5062e0d68161030203ac0838205207903b6230805b026e03b4073410b8642018416d810a82fb3474716836c82eb11cc3c5416b9a9240f20aac303170635920a7c45906d60db41c38e54804300840b0849b029e05fc020414f8052053c30680419d0e3a2a010c161005205540be802102aa00b2010c0290082067424d818b1ac2055c0b48021039a328415180c902d607920b4c01d1c3d0556014849b03c207340aa846303b205a40ac8d89026e05d408282291fea40f20b4c02903c2055400f846d03b20074157849b1c9e10242008d7d02d211741ad802908e2118c80084ff2079055600e802903c2073415382af0936062c6508155033a114472741e58ab640f20f0c01d0052008470f41858ec2117c0b783911b32100c06183e50b8e0afc17a41118c1a04420aac1b902a9016e0c2805a82270a8c08940978542025a03fc8970051003603f800c83b315bc0a741d787ba367c20e8028800f00740038e090402023a01fc6b30a210026004803e83a72e9418984251ca507466ce84f309e218e42a641cd97fa092474941cb8f6e2a1c3b941c9890a27920e3c9fb0e9100c60188992822f062460281171c8905e661f849902f106160ab8dd282ef14e40a3857300f101ae075813280bb03bc0de806a809f05dc19a8f030046017402740e188ee0092010c1c90041010624d81c68043126c07081850082053c6ae817f093600820c2c1850393126c0a781c797ca40f20c2c1c70616126c0c28d610082053c00d81c908aa0b7c81e8157187e30a40fd82fd17b614546bd85048393379c1a08bc0838f126c0a7817f9b4640f2010ce4f082e371c6d484270041053e0a7817d88e600b20bac17f1bb1053e0b0801b02fa11b42388c9f02ea19d40a7847b200a126c240903d13ae2d8c5b38b5b0fee160429c824107d63dea0a7c46d02c2126c0ba8675143611c42a4847300360b6c64f817d01be071c0e4814f1e0907264e88c53139a27544e7853909761a820a7c49b0b02195423b903d16362c4c58f814f0fed071e24d8b1113963ca4547900b0482160432a903d1dee39220bac175038e2bf40b081750036327c24d8471038e24ec58641c782ea05840be847101be071c0e48aab13c6005c00f8964839305d40e381610036327c7d141c789022d1a0bac47b1d1611dc0b0817d003e275c0ba8a928387133451740d7890a3d1410a8b688193007c00e83c101ae114c06441c1833616020dfc11701e506e60b080291ed240f2089c4cb040a044a09fcddf0bca0c641cb413b827604fa048c1f3076e2e7404841b581260dc463a41b3952e2a3454283f11f06204a0d8c01f02c106be00d8160835b06a40038160835300740b0c48302c1069e11880b1019601ac0d38cf28347061c04e415387e63e0a042c669010903a60748152834309040f0408f839a074426789ff011e06ea026c04d0f85067624980e0832f11b454e41738df6227445f8ba110d905962368bdb02ca05cc0794195890a1f7a0c9cce7072202d47f94191865e365a047c08f051a121c7284111881a36646e1831d0221063e5778c4915e1062e6ae802882e711b40b94187844e08ac07a4169864e05a20c2c45d08ae171c6b7417d987e35b47a0866082b711c4623847d014d03c67a08119188e156c5ed8107030e03d2070cc3f02b611b46ec8d2b02fa3b1c08c80f103ae03820bec46d02b6347c2594179912e092c47341678906059a0bac017130d05ce2438165188505ae3228e4508762f9a038c34d07e201c20b4c2f71b1a0bd20b3c0df005205860b08a2908f628d20b0c6110902289a0afcf59152505761478e3682ab126c12e8eb1082232f42198e4f030a35120a9cf371aa63d520a8c46508c635720a7c3eb1c0501462398050829b000c05c414b8a7207141bf8c38805f37540b5831f005e34020a4c005017100960a38305000215dc1e4862d0b96180c252802519e904ee002800b0db504e63bd800310490486404830314b9044e2aa8d4881fb044c09d871281d305646b680fd08c204e472f813701d2065409040fd9ada05646ae8d5319ae119407e8e6103420994126819d051e06ea0a2c6551c91050e2498cc0827f1c3c00187d48277044c00586de824b11cc0b68277024904ae1d18423058904966ac8d5b0589036e06d8fd68247001437041218392099207ec13904ae35b46a9875f033a03f41478264823f00143b2411d836a398208ac9030016201a051c0a3147904360868e408227001400187d680a32a1c2688d1100a215a2088c7611a2605b2087c3f11dc1043632c8cae811311c4044839303be21f42638a71005601da085c4bf067e0d62044c39303be3f64044807681fb)))) (q (q (ReplayFast.packedGroup 6 0x15a45794021802a3e3a007c03302ce058402d8015001e27f401081a9110a00ec543847314ae021c4818115038a313452c84cd145e006c0e3408782ce005400789fd00b6058401081a9110a00ec23985a917b60e4452c85e500362f443a48077000606f4626403b806600545268a3d01460c0c1584021802a003c0198021014628f40b080010be600ec00d80870c66119461682fb2025021e20682e118763094693836f1d9900ee00a800f0066008405185770b6215f42f08a3d02ce27f402d81a5134e1f246438a59099a050c5298f3906de0dac1f580a880430054007816713fa05840d28a870222295c3e4801b0e9201840018b5d1205003e0b38161034a00540108087142602340078ac702221f24086801b012d003e02d8021010e059c50981a5002a003c2be85e100762c6404c87c9190e01a45924099892630ec7ba403b801e00042c78147060e00ea046c167010e284c01081a5002a11cc236860d158e2c643e4800f0aa5021e010816100b608fc014801d00360234238847308da183404380031c4e15dc4e68e311159021e3b28781010e1df2046c161005200cc05c814d193e04ec0c28764810f0c1c0bb407388ee40e2010ceff004200cc0b0802900e6118c266801b00fe0534535407f803604e405c407380e601fc3388abc80ff01cc23b8671158101ce0b0802902c211cc00d814d10e500860b3816100b6284c7b98b25099a00845438473003605d45178b230f0a24dc1b78f0e804300cc00d802080d711343d14069892611b46d140618ec20e44043807d00e6030a02dc995088d014e47d891e809b00541f3810c807f091c08f891c80432b1c58887851d5620ba00ac02102c206b400a803f0352007c00d805301d20134072815700b60a8c08c8f41030e032407a80d1037a08740838171025e119c0308cf12079018605f857d0bc240f42668e1f13ae0234309841b00c2287c06688731d6a024c336406193ae03044ca84ab1319016e0d6804d01ca055c0b0801b035230fc01f801500a603a4030801f004205e404c826500fe0604232806903c603d4081805b00d60f0405a80c113ae2654120898c81833fe44ba40b5817e0cfc05a80c1200a224c2e9875c818323ac488891b122e064448940b58c260cfc70f89d700860904049894880b701a402d83c100d70a640b5406983fa06ea02dc0bf067e40f40088e1f13ae184c02380cd132a25cc5ae8988809b00fc0d68161003e01a4098812d01e2016c0d48161003e1804034812d026206b40ab8c3f007e02d4118801b002a014c07480611a3600840bc82651af60934233817f0132135c026812b00de0f0c282404d809a0302034c053007e00540b081ad187e03dc6ab826d04ca09340f1405382c2006c0d48015035a30fc6238053019e0994128806902b20472034c03f00a601a40b081ad187e311c0678265003600fc02980b500d60944543801502f2131c0cd85790b6608c407b903d1fea37145f883eb0152275a067c03f1e6606b205ac5b704dd01ae02981ad02c2311c0bc8c211a36006c00f81a9007e005461f802100d607741328251051a06f411880b50183066c720900501d902d60de8231016a130c7fa85071b8a195c1e140b5819e036c72080d9112a29f454d406b835a014c01f80f700d304c4614903c80a7058400f801b002a06b462381791a3606a401f8c3f004201fc23280e502ae05640978265207a081408380eb1bb6143403583d901ba0302013cbd9059e009a026c1c10bf6066c19f8e1f011a184c0168043009a01a464780530f2d01ae543806b016a042c13340ed83662a2a072c03f035a058407981010265036e0ca813a81b339043fc40cf81fa15f47208653154a2a8c5508a990ff6148205fc6d5090204ea05acfd7077a2002035c4c7177e0ff41c5874480a7382c3be84390f0901362fd860900a628cc1bc833f06422054035804d00be3ce43338303165d01360b9804c80d7381c412405380a61f1445488671181014e02982d509022d34271883a80a72bbc5e48822809b22d4456804d114d00fe81e81ad08e600b4010808d02c2006c64f81ad08e2118c02980db08e6118400a8671201a01ac00c8159194e362409b855d04e20f340828501007e053c72e408da05a3bfa029c161003606b423980150042014c0168613205a063c3bb4053835a11cc016801502c206b400d8471003a327c2c086190c12014c05a8e1e80a7058400d81ad08da11c400a82e5011a02ac18080530e2e1e5c3d7810f0f5502d62c085fb06623a2c73582b905c631e2046c1610036327c0d6847308e200541d28ef9003e11b400e802105ca0c04285833f0c261a7c0da82d5142901ae0b0801b08c600540d68053193e35a200ac1ad002a054479d80bb007e0754035903c807f06b40ac81611e6e03bc2308ca7090d00560b0801d02c206b405a808d0042005468d803f08e22edc623887d186205e40c0825100b6119400f8ddb14e2144c08183d901b9025e0018784807f023405a8015207a06b404b8473007d025e0b081ad1a3630fc0108f4318622f6c0fd8181003e094404b805b01ba11941ec403f82c206b461f846108c6007c01f815703f6341406c8076807f06b40b080ef02323f9200ac161003e05840d680b5011a00541538bdb188e3aa41108d05207900560b0801b02c206b405a808d01ca) (q (ReplayFast.packedGroup 6 0x3c23d85770c060c0c8068cb316b50096010800f00221214012800f08f615dc301803b166a0c0c6598b6480770584007802908da11ec7b480b909022d9a012c00f08f615dc301801514be0c0c6598a6e8043004401081af001e11ec2be85cf004a00ec3cf80790cea1e9a01dc00f000217cc43382d508f606bc2428033099a15dc2d881a5002a0adc719836f05f60dac68183eb081a1fd405489de80672d7c43387a4804b0084007847b02c200a42368069004a134405c848516d500960b0800f005201a4010805b08f60abc2be85e10c66072411e8c8709022d92010c01102c2006c01084cd02c2003c0148143000217cc00a84810ea6219c53b4021801e11ec00a848514e5006623d800e802300440078015202900460b0800f0052016c00c84d100222a1c239801b1ba228bc1b7822309021b9478787dc80230044159800e80330044007857d056605840078029069a252a008c00f000217cc0b08029002211ec00c82d5090a211c42284d11ed2210415a900d05f6340c4194019801e058400d85268023003c2be85e102c200a411f81ab195e06f409e811b00220b5416986e0802305840078029000217cc00880b908f6006415a8301106500461578161005215f42f0823f035606f4657813d02360b6c0b081a5001e00a411f851700b6005405c801d08f63e54231860d0f8e00440f387eb019a19da007c161003a003c01281610f86006c0078015004a201c01081ad006604443068675102e20bc64f80b88067003c0128021035a00cc64f813b00c2205a019c00f002a009440387e9047a3d844144025804206b40b0805b034a005400d8055003a19d4011803b004a02cc04487c903ce151c019803f0092327c01e810d08c201341f585b906d9013602688ad116a383c2c08144809b3c042bb89cd13aa193c026404991362afc56389bd0cfa2b0a01fc01514a6221452d89a70cfa295a01ec463021900ce0be80d31c5a01aa012c1ad0042058400d801d0046016c33a803f006610340128c2d095e0bcc23283ab088a0dac1a0836f1c5e0e140ad83c7040a012405880cb052a041c084803d00a239b4049804e80a31dfc37a8f630f09013e03685a3010501260b0802100660094257840d05e6111461681ad003a0d0400d802308ca0dac7178385078e056c102836f00b608c414481070212012401ec015147a1d244818e7914a10096010803302c206b400e803b034a006c011867500aa016c00a830d004a28f43a48a53110a296c4818093007a08c43ff8065009e052c52b404f8036131c0ad8c1701360a2414582ed008500f6186840d0c1a02c401e80b71b6a355c07b826703c60e145f84025804200cc206860d02c2006c0d6801d004600fc02d8675017201240128784809306b401080330c1a058400d801d004600fc08640338042058400d81a5035a0074011803f0076016c33a80150f9200cc104804905f60fac0268f011c3d01364de87331e46272a019c30d006501260d280210cea00543e48161003606b400e8023007e00ec10482fb00920dbc0278021035a058400d801d0046016c33a85791726321c640804d158a11843fb404f802a320451e4049804219d400a81a50f92058400d81ad003a008c01f836b0d5e118c086818280770fec61b843106cd00ce22d803305ea1184062827b1a9500ce22d834f19b5008e00a8111062601f43b08ddf04120d5c1a58dcb1b5d00860d6816100b600540118021147a006c3a48015150e295c2398033120616a40c14033802a07146e4836f0386060a010c161001e06b4011805b0042205c00d8a87105611cc36d80330fd201243ea813b038a372405c836f0075012641284730b5232aa019c82508e608f40868479027616a44164025834e24da010c161035a00cc010801d005e06bc0128015093a05fa012ca87035a016c2688dd1145e0dbc012877f16363c3c498402588ee184c3bd8f0f161900860d78161035a008c3b2801d113600cc02d8021009226f4059803f123a0094086404980b6216c5604033835a008c0b380868043058400d8161035a008c55c805b003a1ddc2398021000a24a42d48e768047058400a8033149a295400d801502c206b40078807003a221402d8c9f0e9236e401183eb0602294c6ce81bd189a294452c8f3f099a324a019c00f006620a40078404807732d4417403382c2006c0b0801d00b6327c0108e1f0066016c64f85770b6215d45d5804f139e08f4052403382c2007464f8575175602cc01d80331262013c42f403b8efe013c37a40338aea2eac000858902c206b400e805b004a32bc09e805d0212350c585804f1155009611f81a707d6103c5da8b1f066a22d2010caf5114e1ddc7b08a071ec6112457d80b3081e069c494400f8042003c26880250ce23bfa012c675001d00860078161007600a40128ac1004200cc7b4801b17522afc3b28ab90006401c070403382c200a40248025a07a003c268803b145e0dbc0ba816100a22a1c010803300b63da400d813b011a051c0458b0b15e23c0c012408b81163bc2046c77d162a3c3c497408b804200cc09d81610a7a05a201dc1ad02ce00ec043c07308e639fa039ca0b08e62af201dc021001e13440b3803b2016051c1838b0b0cea2bc405080af0c5e12da01dc16700e6003c0b0846d007611dc045403b9e7e3c8c755836f060e) (ReplayFast.packedGroup 6 0x2600581af02c200ac64f802f001e00a400a848108f600243d082d50046276441b8a63164e38cc27182fb168a3c2c23680b91695008e0b08029035e00ac64f848108f6003c00487a10352005410a85770aea16042c8858b059200f401b802308e233346e64037801600ac0d78161193e00a4242848108f6003c3d08581059215d42c585770b2206a446680d7006e3e5201ec8b710662ccc01bc05f03be00da004c00b035211ec0d7802b193e00f4004879500ae1bea004c00b08f60b540048ca302a900f6005800f08f600ac0d786e1001220da01dc0030052037c6698a05021900be006802f00721204544816100520034685903080730584014800d150a342c6a6402f805e3c84019c00b02c200a4685801f1eee3e340b080291a16075c7c48377035e327c01984791e7e1e0a019c0fb161d00be00581af02c2327c014847b200a00960eb8d0b01ad003e0b0801f017605840078033016600a40128487207a00e47c280ef08c6058c01d402582c2003c01980b3005200bc012403982c200bc014402582c200a400e80b30072118c07b813d207a342c0124039801e0a940b08033007240f401dc00b03f634141ef807680730584014801d016603d407b813d020606dc012403388b200a40ad81df07320a8462281d0801f02cc0b08029001e075c5db813d003a00960d78015001a00b44eb8e1f0042327c71f8f0302bd003e0b080290166003c0068025005f06f40e7800b001a00540d7802b193e00bc01989d71d76293c00b8ebb12d100ce005875b151a020454a402f801606bc64f8015001a11ec017875b153e0204555402f805e25ac75d895a805f002c01789d90e7230344f1402f8016005c75d8a62805700340164025801602f403b400f801606bc0b0802901be0054006809d034600ac6238d81044204f40838d0502e2060c09385cf0afa327c818800e8047002c5a38b0b042a2d8a008c4711b9900360d7903d00220584014800d003a008a006c473002a00346e6402382c2007c0058033002200940318161005211cc5ed806f0046342c5e883c31f76141428180d508ca066415082a5052e0a340838355005e3afc0cb80dd0ada039a017c00b1c3e00a423983c317b601bc68584f9002200540338ab50c4a0bec1a88341008600bc1df803108ee29545498b13163605dc58f403382c200a42398011002a08140b2803303b605b2019c00b02c200a42398023040e0f0c5ed802517a208140b28c350022018c0378d0b09f2005403381fb090e06fc604867b156a189417d8351086a17b41918d9504be1d8c1758e1f008600bc1df803108ee2c4c52a877f15262c7c11f8058806300a45288a8f00fe2c42017c48108f626ec80280e308f6011c02282cb00f6025434c402582c200a42398023002200542f2813f1569008e0b0802908e6115422b82df1bbe0bec2f28d0b0022005455a80751fa614fc70f8be7027a008c7c783bf004a164c2e78c690252031c5494025986621ca008c1ad02c240f423980ad17b600cc00f803100de02cc00a8d0b001600740178473022608140f389d7002220e4232802503a63ad43e4841b067e1a5c34e869b09162052012c00b090211ec8028e87137626540428b668047002c23d8481200a3a1c4dd8b6700e240b2010c9bb1f1d006600c8483144500665ef80291a16060a007d00300e5002e00580191e42003c0b040198032002e0d8800a803305840079004802312fc0cf81be801f40f410085db011e00a2005c161004a0b44010801902c206940078029001600740088025004602cc46484cd02ea016c00a8a41137e08f47598ad4804700e454384730036008a01cc01b193e014a019c487014d008e2668467003a00542d48023093a044c7c28ecb0312156c7aa4025801e11ec007802502c200a400884cd150e006c2398a2f09020dbc02d85a90f42251c7878b62804b00940078015137600840b0800f005211ec2408033003619d42bb8b5b0f422d9c71980b9047e0bec2308c3d0c9d00ce007848108f600840b0801d0b02182440a8b5b1a2a2cc2010c1610022003c014800b003a0054017801b1d4e26ec64f803a8023086c007400b801e002c7ca80110042058400780290016006c01c84d1193e00cc001819519ce0bec242801503961eec3d681770ead00e60b0800f00520044005803302ea0652019c4851bad002e0b0801b002205840078029006611cc2d4847b0016048c3ec400b8016000c38a40338022327c012cea7001d00860088161001e00a42368021099a119c00d8c9f004a120436a816f0edd00960078011000608e2010c01102c2003c00d8485095a000c7c940118022008481e8161001e00a42be80151ed211ec24089bb069a2d9a010c00f00423a9a008c021001e15f42e78011002a00cc01c802508f6290403c867515b50096010802500662b2c007403995a6003a019c00f007a00e4019403d801e00544dd403982c200a400a80391ba2049201cc00f0afa173c008821300f200940b0802908f6005459b811113cd0096008800f004a00ce2408ff0804b003c2bb860302c203e400a835b205e26ec2bb86030002163c2be862f0b9e01e40a383050a7a3b5c67a82130c6e192c01c82e7046e0cb420f818d02f60fe430e85d680430094010800f08f600042f98011090a06bc01984cd007a1e244338b2e807b))) (q (ReplayFast.packedGroup 5 0x21ca004c00b02c2003401484730996007c007801b1b2a00240008003040a15541ec829b0462095408689d7000a012c3bb400f8016132c01484731fa6006c0078205022615540ae82890a0e143480082df013e1794272852e801f00546b9802908e6121c0c481170556029a006c00d000638ea006c16100360024001887302c200a423981490001002600a80208003000430940038012000c00a847b090200044a38161207a00840028e0b0052001c2be802d155211cc1a68c9b021a2d9c4eb8d95003a2cc440a8bb507d6007c0d389948013002c74340038bbe11ec240801b0f41000600581af02c200ac64f800308f600a40128001200a000a000c00308f6000400781af02c20054006800910321dac520823d00750026001847b090206bc3d081af02c2327c000800308f600a406f801505aa004470080090afa020476c8c9b14bd0026000801100060b540d78161193e11ec01480df002a38cc2be857701020bec2d880090e9e06840c18d9514e900460058003035e058464f800108f6003c01480150afa38cc17d8011002e326c0558b26802f002c0904011801606bc64f85770b62000c240801514ce002600081610052326c01a84611879000e0058e8b00220584004801d0002003c0d780030072327c01988130eba2ab4449805f0aee164400b86791521005e014846d1fa6333454b8fb71529000e000801102c200a400781af01be003411e80170eca205c001810d19a63d9a00bc00b0002005c0d78161193e004411e800900521604086846108e2007c23a8ef48023002c0b08001002a00345278a3d0066004451c4009801600040b08015001a019c00480191472293c51e8011802e0502004c00b1d160024000800f035e00341f98011007200cc409875d147e198a008c001001e05840068011102e005c1494011800208f400483f302c206bc01480df001a2e1c00887651ece000c086401182a60002004c00b0002003455c8aef00662a2c00b81b112fd000600580091d16275c015802302c200a400a81af193e002423b802f00221dfc16c800f0aea00040408c770b1617cc17d8ddd1e160dbc01881df10fa23fc03b403194ae20ac5918c99029a11b458a4011801200ac00781af02c2005401480310db61ddc7c1899707e20ddc3c2878103720042018c023035e00ac64f80010be611dc0048af500560b64004800f1aca0efa011c00902c200ac0078029002a008c578800b15fa209406f8f83132e0fc41bb8b111e522c340dc8dcc8047002c017800915fa058400a81af0056327c0d2800f0052007c2c0857913060244587802308c2125c018402380162bf46bf88811619) (q (ReplayFast.packedGroup 2 0x111c002800100120de400981b4801706bc00a400980160102002c00b00063a2c0168161003a00040b0801b0052003400a80051c3e002400781eb189606f460481090021005600188728023058401484730036000c008400f82c200a4239801f001e006c00181070212121c13b801197ce3e1409e83bf004e) (ReplayFast.packedGroup 0 0xc0008005144900060008f20800b001c81e4001a07a058400f80030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22751 : (runProg 6 (evenMask 217) (s22751,get4 s22751 0) p22751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h78 h99 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u14 := (R u78 Z671 78)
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
  have u80 := (R u112 (R u96 (R u78 Z819 78) 96) 112)
  have good : Claims4 f s22751 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6965 u116 116),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1401,(R Z7513 u99 99),Z1401,Z1401⟩,Z2330,Z3663⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7098 u99 99),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7683 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u51 (R u49 Z2587 49) 51),Z5286⟩,⟨⟨(R u67 Z968 67),Z7228,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1930,(R (R Z7778 u99 99) u119 119),Z1930,Z1930⟩,(R Z3047 u115 115),Z6745⟩,⟨⟨Z1185,(R Z7363 u99 99),Z1185,Z1185⟩,Z2162,Z3327,(R Z6853 u99 99)⟩⟩,⟨⟨⟨Z158,(R Z7001 u99 99),Z158,Z158⟩,⟨(R u96 Z1445 96),(R Z7569 u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2359 48),Z3759⟩,⟨⟨Z618,Z7134,Z618,Z618⟩,⟨(R u96 Z1643 96),(R Z7714 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2754,Z5784⟩,⟨⟨(R Z1041 u116 116),Z7252,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1973,(R Z7794 u99 99),Z1973,Z1973⟩,(R (R Z3131 u53 53) u57 57),Z6765⟩,⟨⟨(R u96 Z1244 96),(R Z7394 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2183,Z3420,(R (R Z6870 u116 116) u119 119)⟩⟩,⟨⟨⟨Z300,(R Z7022 u116 116),Z300,Z300⟩,⟨Z1485,(R Z7646 u116 116),Z1485,Z1485⟩,(R u112 Z2430 112),Z3854⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z7153,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7737 u99 99) u119 119),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R (R Z2891 u116 116) u119 119),(R (R Z6580 u99 99) u116 116)⟩,⟨⟨Z1100,(R Z7274 u119 119),Z1100,Z1100⟩,⟨(R (R Z2028 u99 99) u119 119),Z7816,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3189,Z6798⟩,⟨⟨Z1315,(R Z7449 u119 119),Z1315,Z1315⟩,Z2231,Z3496,Z6891⟩⟩,⟨⟨⟨(R Z400 u80 80),Z7045,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1515,(R Z7663 u119 119),Z1515,Z1515⟩,(R u113 Z2507 113),Z4743⟩,⟨⟨Z894,Z7183,Z894,Z894⟩,⟨Z1871,Z7761,Z1871,Z1871⟩,(R (R Z2970 u50 50) u57 57),(R Z6725 u116 116)⟩,⟨⟨Z1131,Z7310,Z1131,Z1131⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7836 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48),(R Z6833 u116 116)⟩,⟨⟨Z1355,(R (R Z7475 u116 116) u119 119),Z1355,Z1355⟩,(R u112 Z2281 112),Z3560,(R Z6923 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6975,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1409,(R Z7532 u99 99),Z1409,Z1409⟩,Z2336,Z3670⟩,⟨⟨(R u67 Z547 67),(R Z7112 u116 116),(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1600 96),(R Z7693 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u51 Z2600 51),Z5380⟩,⟨⟨Z989,Z7233,Z989,Z989⟩,⟨Z1949,(R (R Z7782 u99 99) u116 116),Z1949,Z1949⟩,Z3052,Z6752⟩,⟨⟨(R Z1198 u119 119),(R Z7367 u99 99),(R Z1198 u119 119),(R Z1198 u119 119)⟩,Z2167,Z3351,(R Z6857 u116 116)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z7005 u99 99) u119 119),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1452 96),(R (R Z7601 u99 99) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2377 112),Z3784⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u14 14),(R Z7138 u99 99),(R (R (R Z643 u5 5) u9 9) u14 14),(R (R (R Z643 u5 5) u9 9) u14 14)⟩,⟨(R u96 Z1649 96),(R (R Z7719 u116 116) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2780,(R Z6077 u116 116)⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7257 u99 99),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1977,Z7798,Z1977,Z1977⟩,Z3147,(R Z6773 u116 116)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7427,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2188,Z3432,(R Z6874 u119 119)⟩⟩,⟨⟨⟨Z320,(R Z7027 u119 119),Z320,Z320⟩,⟨Z1500,Z7650,Z1500,Z1500⟩,(R u112 Z2434 112),Z3864⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R (R Z7159 u116 116) u119 119),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u51 Z1773 51),Z7741,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2928 113),(R (R Z6588 u99 99) u119 119)⟩,⟨⟨Z1107,(R Z7280 u116 116),Z1107,Z1107⟩,⟨(R u112 Z2058 112),(R Z7820 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3206,(R Z6820 u99 99)⟩,⟨⟨Z1335,(R Z7454 u99 99),Z1335,Z1335⟩,(R Z2241 u99 99),Z3517,Z6896⟩⟩,⟨⟨⟨Z475,(R Z7059 u99 99),Z475,Z475⟩,⟨(R u32 Z1521 32),Z7670,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2553 113),Z4923⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7187,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7766,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2988,Z6729⟩,⟨⟨Z1139,(R Z7334 u99 99),Z1139,Z1139⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7840 u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z6841⟩,⟨⟨Z1359,(R Z7479 u119 119),Z1359,Z1359⟩,Z2292,Z3614,(R Z6937 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1418 32),(R Z7536 u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2341,Z3699⟩,⟨⟨Z565,Z7116,Z565,Z565⟩,⟨(R u96 Z1604 96),(R Z7700 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2712 113),Z5636⟩,⟨⟨Z1003,(R Z7239 u99 99),Z1003,Z1003⟩,⟨Z1956,(R (R Z7786 u99 99) u116 116),Z1956,Z1956⟩,(R Z3100 u116 116),Z6756⟩,⟨⟨(R u32 Z1212 32),(R Z7379 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2171,Z3375,Z6861⟩⟩,⟨⟨⟨Z187,Z7009,Z187,Z187⟩,⟨Z1466,(R Z7606 u116 116),Z1466,Z1466⟩,(R u112 (R u78 Z2387 78) 112),Z3817⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7142 u99 99),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1723,Z7726,Z1723,Z1723⟩,Z2784,(R Z6459 u99 99)⟩,⟨⟨Z1077,(R (R Z7261 u99 99) u119 119),Z1077,Z1077⟩,⟨Z1990,(R (R Z7804 u116 116) u119 119),Z1990,Z1990⟩,Z3155,Z6783⟩,⟨⟨Z1284,Z7432,Z1284,Z1284⟩,Z2202,Z3445,(R Z6878 u119 119)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7032 u119 119),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1506,(R (R Z7654 u99 99) u116 116),Z1506,Z1506⟩,(R u48 Z2471 48),Z3870⟩,⟨⟨(R Z771 u80 80),(R Z7163 u119 119),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1820,(R Z7750 u119 119),Z1820,Z1820⟩,(R u113 Z2936 113),Z6714⟩,⟨⟨Z1122,(R Z7287 u119 119),Z1122,Z1122⟩,⟨(R u112 Z2067 112),(R Z7827 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3222,Z6824⟩,⟨⟨Z1342,(R Z7458 u99 99),Z1342,Z1342⟩,(R u48 Z2255 48),Z3525,Z6905⟩⟩,⟨⟨⟨(R (R Z484 u9 9) u14 14),(R Z7073 u99 99),(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z7675 u116 116),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,(R u113 Z2557 113),Z5224⟩,⟨⟨(R Z931 u81 81),Z7197,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1918 u97 97),(R (R Z7770 u99 99) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2995,Z6736⟩,⟨⟨Z1148,Z7341,Z1148,Z1148⟩,⟨Z2138,(R Z7845 u119 119),Z2138,Z2138⟩,Z3317,Z6845⟩,⟨⟨Z1374,(R Z7483 u119 119),Z1374,Z1374⟩,Z2312,Z3619,(R Z6950 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z6995 u116 116),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1430 32),(R Z7548 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2345,Z3706⟩,⟨⟨(R Z612 u80 80),Z7125,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 Z1608 96),Z7705,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2725 113),Z5729⟩,⟨⟨Z1017,Z7246,Z1017,Z1017⟩,⟨Z1962,(R Z7790 u99 99),Z1962,Z1962⟩,Z3109,(R Z6760 u119 119)⟩,⟨⟨(R u96 Z1235 96),(R Z7388 u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2178,Z3388,Z6866⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7017,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1478,(R Z7634 u99 99),Z1478,Z1478⟩,(R u48 Z2403 48),Z3842⟩,⟨⟨(R u78 Z706 78),(R Z7148 u119 119),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7733 u99 99),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2797,Z6567⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z7265,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2002,(R Z7808 u119 119),Z2002,Z2002⟩,Z3163,(R Z6787 u116 116)⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z7441,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2209,Z3460,Z6882⟩⟩,⟨⟨⟨(R u67 Z343 67),Z7036,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1510,(R Z7658 u99 99),Z1510,Z1510⟩,(R u112 Z2477 112),Z3875⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7169 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,(R Z7757 u116 116),Z1834,Z1834⟩,Z2946,Z6721⟩,⟨⟨Z1127,(R Z7298 u99 99),Z1127,Z1127⟩,⟨Z2079,Z7832,Z2079,Z2079⟩,(R Z3258 u119 119),Z6828⟩,⟨⟨Z1349,(R Z7468 u116 116),Z1349,Z1349⟩,(R u112 Z2274 112),Z3553,(R Z6911 u116 116)⟩⟩,⟨⟨⟨Z512,Z7085,Z512,Z512⟩,⟨(R u96 Z1558 96),Z7679,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u51 (R u49 Z2577 49) 51),Z5260⟩,⟨⟨Z936,Z7201,Z936,Z936⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7774 u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2999,Z6741⟩,⟨⟨Z1170,(R Z7358 u119 119),Z1170,Z1170⟩,⟨Z2145,(R Z7851 u119 119),Z2145,Z2145⟩,Z3323,(R Z6849 u99 99)⟩,⟨⟨Z1390,(R Z7492 u99 99),Z1390,Z1390⟩,Z2318,Z3639,Z6956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z6966,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1402,(R Z7522 u99 99),Z1402,Z1402⟩,Z2332,Z3665⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7108,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z7684 u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u51 (R u49 Z2588 49) 51),Z5287⟩,⟨⟨(R u67 Z970 67),(R Z7229 u99 99),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1931,(R Z7779 u99 99),Z1931,Z1931⟩,(R Z3049 u115 115),Z6746⟩,⟨⟨Z1186,(R (R Z7364 u99 99) u116 116),Z1186,Z1186⟩,Z2164,Z3328,(R Z6854 u99 99)⟩⟩,⟨⟨⟨Z161,(R Z7002 u99 99),Z161,Z161⟩,⟨(R u96 Z1446 96),(R Z7572 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2360 48),Z3760⟩,⟨⟨Z634,Z7135,Z634,Z634⟩,⟨(R u96 Z1644 96),Z7716,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2756 u50 50) u53 53),Z5983⟩,⟨⟨Z1042,(R Z7253 u119 119),Z1042,Z1042⟩,⟨Z1974,(R Z7795 u99 99),Z1974,Z1974⟩,Z3135,Z6767⟩,⟨⟨(R u96 Z1245 96),Z7396,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2185,Z3422,(R Z6871 u116 116)⟩⟩,⟨⟨⟨Z308,(R (R Z7023 u116 116) u119 119),Z308,Z308⟩,⟨Z1486,Z7647,Z1486,Z1486⟩,(R u112 Z2431 112),Z3860⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z7154 u119 119),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7738 u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2921 113),(R Z6581 u99 99)⟩,⟨⟨Z1101,Z7275,Z1101,Z1101⟩,⟨(R (R Z2029 u99 99) u119 119),Z7817,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z3193,(R Z6800 u116 116)⟩,⟨⟨Z1316,Z7451,Z1316,Z1316⟩,(R Z2237 u99 99),Z3500,(R Z6892 u99 99)⟩⟩,⟨⟨⟨(R Z401 u80 80),Z7046,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1516,(R Z7667 u116 116),Z1516,Z1516⟩,(R u113 Z2508 113),Z4773⟩,⟨⟨Z900,(R Z7184 u119 119),Z900,Z900⟩,⟨Z1873,(R Z7763 u119 119),Z1873,Z1873⟩,(R (R Z2971 u50 50) u57 57),Z6726⟩,⟨⟨Z1133,(R Z7311 u99 99),Z1133,Z1133⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7837 u116 116) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3280 32) 48),Z6836⟩,⟨⟨Z1356,(R Z7476 u116 116),Z1356,Z1356⟩,(R u112 Z2285 112),Z3561,(R Z6926 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6976 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1410,(R (R Z7533 u99 99) u116 116),Z1410,Z1410⟩,Z2338,Z3675⟩,⟨⟨(R u67 Z556 67),Z7113,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1601 96),(R Z7697 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u51 Z2633 51),Z5615⟩,⟨⟨Z992,(R Z7234 u119 119),Z992,Z992⟩,⟨Z1951,(R (R (R Z7783 u99 99) u116 116) u119 119),Z1951,Z1951⟩,Z3077,Z6753⟩,⟨⟨(R u32 Z1203 32),(R Z7368 u99 99),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2168,Z3352,Z6858⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z7006 u99 99),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1456 96),(R Z7602 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 (R u78 Z2378 78) 112),Z3789⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7139 u99 99) u116 116),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),(R Z7720 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2781,(R Z6079 u116 116)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7258 u99 99),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1981,(R Z7799 u119 119),Z1981,Z1981⟩,Z3152,Z6774⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7429,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2189,Z3433,Z6875⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z7028,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1501,Z7651,Z1501,Z1501⟩,(R u112 Z2435 112),Z3866⟩,⟨⟨Z724,(R Z7160 u116 116),Z724,Z724⟩,⟨(R u51 Z1782 51),(R Z7742 u116 116),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2930 113),(R Z6593 u99 99)⟩,⟨⟨Z1112,(R Z7283 u119 119),Z1112,Z1112⟩,⟨(R u112 Z2061 112),(R Z7822 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3207,Z6821⟩,⟨⟨Z1336,(R (R Z7455 u99 99) u116 116),Z1336,Z1336⟩,(R u48 Z2243 48),Z3521,Z6898⟩⟩,⟨⟨⟨(R (R Z480 u9 9) u14 14),Z7060,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,⟨(R u32 Z1532 32),Z7671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2554 113),Z4929⟩,⟨⟨Z920,Z7191,Z920,Z920⟩,⟨Z1899,Z7767,Z1899,Z1899⟩,Z2991,Z6730⟩,⟨⟨Z1140,(R Z7337 u116 116),Z1140,Z1140⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7842 u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u112 (R u96 Z3306 96) 112),(R Z6842 u116 116)⟩,⟨⟨Z1360,Z7480,Z1360,Z1360⟩,Z2295,Z3615,(R Z6940 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6983 u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1419 32),(R Z7538 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2342,Z3701⟩,⟨⟨Z567,(R Z7119 u99 99),Z567,Z567⟩,⟨(R u96 Z1605 96),(R (R Z7701 u99 99) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2713 113),Z5657⟩,⟨⟨Z1005,Z7240,Z1005,Z1005⟩,⟨Z1957,(R (R Z7787 u99 99) u119 119),Z1957,Z1957⟩,(R Z3103 u116 116),Z6757⟩,⟨⟨(R u32 Z1218 32),(R Z7383 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2172,Z3378,Z6862⟩⟩,⟨⟨⟨Z247,(R Z7010 u116 116),Z247,Z247⟩,⟨Z1472,(R Z7618 u116 116),Z1472,Z1472⟩,(R u112 Z2388 112),Z3823⟩,⟨⟨(R u78 Z702 78),(R Z7143 u99 99),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1730,(R Z7727 u119 119),Z1730,Z1730⟩,Z2785,(R Z6477 u119 119)⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7262 u99 99),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1992,(R Z7805 u116 116),Z1992,Z1992⟩,Z3156,(R Z6784 u99 99)⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7435 u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2203,Z3446,(R Z6879 u119 119)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z7033 u119 119),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1507,(R Z7655 u99 99),Z1507,Z1507⟩,(R u112 Z2472 112),Z3871⟩,⟨⟨(R Z772 u80 80),Z7164,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1821,(R Z7754 u116 116),Z1821,Z1821⟩,(R u113 Z2937 113),Z6715⟩,⟨⟨Z1124,(R Z7288 u119 119),Z1124,Z1124⟩,⟨(R u112 Z2070 112),(R Z7828 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3249,(R Z6825 u119 119)⟩,⟨⟨Z1343,(R Z7459 u99 99),Z1343,Z1343⟩,(R u48 Z2261 48),Z3528,Z6907⟩⟩,⟨⟨⟨Z501,(R Z7076 u116 116),Z501,Z501⟩,⟨(R u96 Z1549 96),(R Z7676 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2558 113),Z5234⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7198 u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7771 u99 99),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2996,Z6738⟩,⟨⟨Z1160,(R Z7344 u99 99),Z1160,Z1160⟩,⟨Z2140,Z7847,Z2140,Z2140⟩,Z3318,Z6846⟩,⟨⟨Z1376,(R Z7484 u119 119),Z1376,Z1376⟩,Z2313,Z3632,Z6952⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z6996,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1432 32),(R Z7552 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2346,Z3708⟩,⟨⟨(R Z613 u80 80),(R Z7128 u99 99),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1624,(R Z7708 u119 119),Z1624,Z1624⟩,(R u113 Z2726 113),Z5743⟩,⟨⟨Z1018,Z7247,Z1018,Z1018⟩,⟨Z1967,(R (R Z7791 u99 99) u119 119),Z1967,Z1967⟩,Z3115,Z6761⟩,⟨⟨(R u96 Z1236 96),Z7389,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2179,Z3412,Z6867⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z7018 u119 119),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,⟨Z1479,Z7638,Z1479,Z1479⟩,(R u48 Z2408 48),Z3847⟩,⟨⟨(R u78 Z714 78),Z7149,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1749,(R Z7734 u99 99),Z1749,Z1749⟩,Z2841,(R Z6569 u99 99)⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z7266 u116 116),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7812 u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3164,Z6788⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7443,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2218,Z3488,Z6883⟩⟩,⟨⟨⟨Z346,Z7039,Z346,Z346⟩,⟨Z1511,(R Z7659 u99 99),Z1511,Z1511⟩,(R u112 Z2478 112),Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7170,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z7758 u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,Z2965,(R Z6722 u99 99)⟩,⟨⟨Z1128,(R Z7301 u116 116),Z1128,Z1128⟩,⟨Z2083,(R (R Z7833 u116 116) u119 119),Z2083,Z2083⟩,(R Z3259 u119 119),Z6829⟩,⟨⟨Z1350,Z7469,Z1350,Z1350⟩,(R u112 Z2275 112),Z3555,Z6912⟩⟩,⟨⟨⟨Z519,(R Z7086 u99 99),Z519,Z519⟩,⟨(R u96 (R u78 Z1559 78) 96),Z7680,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,(R u51 (R u49 Z2578 49) 51),Z5262⟩,⟨⟨(R u51 Z945 51),Z7205,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1924,(R Z7775 u99 99),Z1924,Z1924⟩,Z3035,(R Z6742 u116 116)⟩,⟨⟨Z1173,Z7359,Z1173,Z1173⟩,Z2146,Z3324,(R (R Z6850 u99 99) u116 116)⟩,⟨⟨Z1395,(R Z7495 u116 116),Z1395,Z1395⟩,Z2326,Z3641,Z6960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z6972,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1404,(R Z7525 u116 116),Z1404,Z1404⟩,Z2333,Z3666⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7109 u99 99),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R Z7688 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u51 (R u49 Z2589 49) 51),Z5290⟩,⟨⟨(R u67 Z979 67),Z7231,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1934,(R Z7780 u99 99),Z1934,Z1934⟩,(R Z3050 u115 115),Z6747⟩,⟨⟨Z1188,(R Z7365 u99 99),Z1188,Z1188⟩,Z2165,Z3333,(R Z6855 u99 99)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z7003 u99 99) u116 116),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1450 96),(R Z7574 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2375 112),Z3763⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u14 14),Z7136,(R (R (R Z639 u5 5) u9 9) u14 14),(R (R (R Z639 u5 5) u9 9) u14 14)⟩,⟨(R u96 Z1645 96),Z7717,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2757 u50 50) u53 53),(R Z5993 u99 99)⟩,⟨⟨Z1044,Z7254,Z1044,Z1044⟩,⟨Z1975,(R Z7796 u99 99),Z1975,Z1975⟩,Z3141,Z6769⟩,⟨⟨Z1254,(R Z7402 u99 99),Z1254,Z1254⟩,Z2186,Z3424,(R Z6872 u116 116)⟩⟩,⟨⟨⟨Z309,(R Z7025 u116 116),Z309,Z309⟩,⟨Z1497,(R Z7648 u119 119),Z1497,Z1497⟩,(R u112 Z2432 112),Z3861⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z7155,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7739 u99 99),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2924 113),(R (R Z6585 u99 99) u119 119)⟩,⟨⟨Z1102,Z7276,Z1102,Z1102⟩,⟨(R u48 Z2038 48),(R Z7818 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3201,(R Z6809 u99 99)⟩,⟨⟨Z1317,Z7452,Z1317,Z1317⟩,(R Z2239 u99 99),Z3510,Z6894⟩⟩,⟨⟨⟨(R Z404 u80 80),(R Z7049 u119 119),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1517,Z7668,Z1517,Z1517⟩,(R u113 Z2515 113),Z4853⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7185,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7764 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2984,(R Z6727 u119 119)⟩,⟨⟨Z1134,(R Z7314 u116 116),Z1134,Z1134⟩,⟨Z2110,(R (R Z7838 u116 116) u119 119),Z2110,Z2110⟩,(R u48 (R u32 Z3283 32) 48),(R Z6839 u99 99)⟩,⟨⟨Z1357,(R Z7477 u116 116),Z1357,Z1357⟩,(R u112 Z2286 112),Z3579,Z6929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6978 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1412,(R Z7534 u99 99),Z1412,Z1412⟩,Z2339,Z3680⟩,⟨⟨Z557,(R Z7114 u119 119),Z557,Z557⟩,⟨(R u96 Z1602 96),(R Z7698 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u51 Z2637 51),Z5618⟩,⟨⟨Z993,Z7235,Z993,Z993⟩,⟨Z1954,(R (R Z7784 u99 99) u116 116),Z1954,Z1954⟩,Z3081,Z6754⟩,⟨⟨(R u32 Z1209 32),(R Z7369 u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2169,Z3359,(R Z6859 u119 119)⟩⟩,⟨⟨⟨(R u67 Z176 67),(R Z7007 u99 99),(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1457 96),(R Z7603 u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2385 112),Z3810⟩,⟨⟨(R u78 Z654 78),(R Z7140 u99 99),(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z7721 u116 116),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,Z2782,Z6455⟩,⟨⟨Z1070,(R (R Z7259 u99 99) u116 116),Z1070,Z1070⟩,⟨Z1988,Z7801,Z1988,Z1988⟩,Z3153,(R Z6775 u119 119)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7430 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2191,Z3434,Z6876⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z7030,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1503,(R Z7652 u99 99),Z1503,Z1503⟩,(R u112 Z2436 112),Z3868⟩,⟨⟨Z735,(R Z7161 u116 116),Z735,Z735⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7744 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2933 113),(R (R Z6660 u116 116) u119 119)⟩,⟨⟨Z1114,Z7284,Z1114,Z1114⟩,⟨(R u112 Z2064 112),(R Z7823 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3208,Z6822⟩,⟨⟨Z1338,(R Z7456 u99 99),Z1338,Z1338⟩,(R u48 Z2249 48),Z3522,Z6899⟩⟩,⟨⟨⟨(R (R Z481 u9 9) u14 14),(R Z7062 u116 116),(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,⟨(R u96 Z1546 96),(R Z7673 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2555 113),Z4932⟩,⟨⟨Z927,Z7192,Z927,Z927⟩,⟨Z1900,Z7768,Z1900,Z1900⟩,Z2993,Z6731⟩,⟨⟨Z1145,Z7338,Z1145,Z1145⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7843 u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u112 (R u96 Z3309 96) 112),Z6843⟩,⟨⟨Z1363,Z7481,Z1363,Z1363⟩,Z2302,Z3616,Z6941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6986 u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1420 32),(R Z7540 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2343,Z3703⟩,⟨⟨Z588,Z7120,Z588,Z588⟩,⟨(R u96 Z1606 96),(R Z7702 u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2714 113),Z5726⟩,⟨⟨Z1014,Z7243,Z1014,Z1014⟩,⟨Z1959,(R Z7788 u99 99),Z1959,Z1959⟩,(R Z3104 u116 116),(R Z6758 u116 116)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7384 u116 116) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2176,Z3384,(R Z6863 u116 116)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z7012 u119 119),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1473,(R (R Z7619 u116 116) u119 119),Z1473,Z1473⟩,(R u112 (R u78 Z2389 78) 112),Z3826⟩,⟨⟨(R u78 Z704 78),(R Z7144 u99 99),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7728 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2786,(R Z6479 u119 119)⟩,⟨⟨(R Z1090 u81 81),(R Z7263 u99 99),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1993,(R Z7806 u116 116),Z1993,Z1993⟩,Z3157,Z6785⟩,⟨⟨(R Z1302 u81 81),Z7437,(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2204,Z3447,(R Z6880 u119 119)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z7034,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1508,(R (R Z7656 u99 99) u119 119),Z1508,Z1508⟩,(R u112 Z2473 112),Z3872⟩,⟨⟨(R Z774 u80 80),(R Z7167 u119 119),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1822,(R (R Z7755 u116 116) u119 119),Z1822,Z1822⟩,(R u113 Z2939 113),Z6717⟩,⟨⟨Z1125,(R Z7289 u119 119),Z1125,Z1125⟩,⟨(R u112 Z2073 112),(R Z7829 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3250,Z6826⟩,⟨⟨Z1347,(R Z7460 u99 99),Z1347,Z1347⟩,(R u112 Z2269 112),Z3536,(R Z6908 u99 99)⟩⟩,⟨⟨⟨(R u78 Z504 78),(R Z7078 u119 119),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u96 Z1556 96),(R Z7677 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2574 u116 116),Z5252⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z7199,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7772 u99 99) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2997,(R Z6739 u99 99)⟩,⟨⟨Z1162,(R Z7349 u119 119),Z1162,Z1162⟩,⟨Z2143,(R Z7849 u119 119),Z2143,Z2143⟩,Z3319,Z6847⟩,⟨⟨Z1385,(R Z7485 u119 119),Z1385,Z1385⟩,Z2314,Z3635,(R Z6953 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z6998,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1440 96),(R (R Z7553 u116 116) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2347,Z3735⟩,⟨⟨(R Z616 u80 80),(R Z7131 u116 116),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1632 32),Z7710,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R Z2731 u119 119),Z5744⟩,⟨⟨Z1027,(R Z7248 u99 99),Z1027,Z1027⟩,⟨Z1968,(R (R Z7792 u99 99) u119 119),Z1968,Z1968⟩,(R (R Z3127 u53 53) u57 57),Z6762⟩,⟨⟨(R u96 Z1238 96),(R Z7392 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2180,Z3417,Z6868⟩⟩,⟨⟨⟨(R u78 Z293 78),Z7019,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1483,(R Z7643 u99 99),Z1483,Z1483⟩,(R u112 Z2428 112),Z3848⟩,⟨⟨(R u78 Z715 78),Z7150,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1759 u97 97),(R (R Z7735 u99 99) u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2865,(R Z6571 u99 99)⟩,⟨⟨Z1095,(R Z7268 u119 119),Z1095,Z1095⟩,⟨(R Z2025 u99 99),(R Z7813 u119 119),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3182,Z6796⟩,⟨⟨Z1307,(R Z7444 u99 99),Z1307,Z1307⟩,Z2227,Z3493,Z6887⟩⟩,⟨⟨⟨Z353,Z7042,Z353,Z353⟩,⟨Z1512,Z7660,Z1512,Z1512⟩,(R u112 Z2481 112),Z4734⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7171,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z7759 u119 119),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R (R Z2967 u50 50) u57 57),Z6723⟩,⟨⟨Z1129,Z7302,Z1129,Z1129⟩,⟨Z2084,(R Z7834 u116 116),Z2084,Z2084⟩,(R Z3261 u119 119),(R Z6830 u99 99)⟩,⟨⟨Z1351,(R Z7470 u119 119),Z1351,Z1351⟩,(R u112 Z2279 112),Z3557,(R Z6913 u119 119)⟩⟩,⟨⟨⟨Z522,(R Z7089 u116 116),Z522,Z522⟩,⟨(R u96 Z1560 96),Z7681,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u51 (R u49 Z2579 49) 51),Z5266⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7206 u99 99),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1925,(R (R Z7776 u99 99) u116 116),Z1925,Z1925⟩,Z3044,Z6743⟩,⟨⟨Z1175,Z7361,Z1175,Z1175⟩,Z2150,Z3325,(R Z6851 u99 99)⟩,⟨⟨Z1397,(R Z7503 u99 99),Z1397,Z1397⟩,Z2327,Z3651,Z6961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z6973 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1406,Z7530,Z1406,Z1406⟩,Z2335,Z3668⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7111,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R Z7691 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u51 (R u49 Z2591 49) 51),Z5291⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7232 u116 116),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1943,(R Z7781 u99 99),Z1943,Z1943⟩,(R Z3051 u115 115),Z6750⟩,⟨⟨(R Z1196 u119 119),(R (R Z7366 u99 99) u119 119),(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2166,Z3339,Z6856⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z7004 u99 99),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1451 96),(R (R Z7599 u99 99) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2376 112),Z3764⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u14 14),(R Z7137 u99 99),(R (R (R Z640 u5 5) u9 9) u14 14),(R (R (R Z640 u5 5) u9 9) u14 14)⟩,⟨(R u96 Z1648 96),(R Z7718 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2759 u50 50) u53 53),(R Z5995 u99 99)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7255,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1976,(R Z7797 u116 116),Z1976,Z1976⟩,Z3146,(R Z6770 u99 99)⟩,⟨⟨Z1255,(R Z7425 u99 99),Z1255,Z1255⟩,Z2187,Z3427,(R Z6873 u116 116)⟩⟩,⟨⟨⟨Z310,(R Z7026 u116 116),Z310,Z310⟩,⟨Z1499,Z7649,Z1499,Z1499⟩,(R u112 Z2433 112),Z3863⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z7158 u116 116),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u51 Z1771 51),(R Z7740 u99 99),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u113 Z2927 113),(R (R Z6587 u99 99) u119 119)⟩,⟨⟨Z1105,(R (R Z7279 u116 116) u119 119),Z1105,Z1105⟩,⟨(R u48 Z2041 48),(R (R Z7819 u116 116) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3205,Z6819⟩,⟨⟨Z1327,(R Z7453 u99 99),Z1327,Z1327⟩,(R Z2240 u99 99),Z3512,(R Z6895 u116 116)⟩⟩,⟨⟨⟨Z459,Z7050,Z459,Z459⟩,⟨Z1518,(R Z7669 u119 119),Z1518,Z1518⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z4868⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7186,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7765 u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2987,Z6728⟩,⟨⟨Z1138,Z7333,Z1138,Z1138⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7839 u116 116) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u48 (R u32 Z3284 32) 48),Z6840⟩,⟨⟨Z1358,(R Z7478 u116 116),Z1358,Z1358⟩,(R u112 Z2287 112),Z3613,Z6934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6979,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1414 32),(R (R Z7535 u99 99) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2340,Z3697⟩,⟨⟨(R Z561 u73 73),Z7115,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z7699 u99 99) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2648,Z5630⟩,⟨⟨Z1001,Z7236,Z1001,Z1001⟩,⟨Z1955,(R (R Z7785 u99 99) u116 116),Z1955,Z1955⟩,Z3082,(R Z6755 u99 99)⟩,⟨⟨(R u32 Z1210 32),(R Z7373 u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2170,Z3372,Z6860⟩⟩,⟨⟨⟨Z186,(R Z7008 u99 99),Z186,Z186⟩,⟨(R u96 Z1458 96),(R Z7604 u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2386 112),Z3816⟩,⟨⟨Z660,(R (R Z7141 u99 99) u119 119),Z660,Z660⟩,⟨Z1712,Z7724,Z1712,Z1712⟩,Z2783,(R Z6457 u99 99)⟩,⟨⟨Z1072,(R Z7260 u99 99),Z1072,Z1072⟩,⟨Z1989,(R Z7803 u116 116),Z1989,Z1989⟩,Z3154,Z6781⟩,⟨⟨Z1281,Z7431,Z1281,Z1281⟩,Z2193,Z3437,Z6877⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7031 u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1505,(R Z7653 u99 99),Z1505,Z1505⟩,(R u112 Z2437 112),Z3869⟩,⟨⟨Z747,(R Z7162 u116 116),Z747,Z747⟩,⟨Z1818,Z7749,Z1818,Z1818⟩,(R u113 Z2934 113),Z6713⟩,⟨⟨Z1119,Z7286,Z1119,Z1119⟩,⟨(R u112 Z2065 112),Z7824,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3210,(R Z6823 u116 116)⟩,⟨⟨Z1341,(R (R Z7457 u99 99) u119 119),Z1341,Z1341⟩,(R u48 Z2253 48),Z3524,Z6903⟩⟩,⟨⟨⟨(R Z483 u9 9),(R Z7064 u119 119),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1547 96),(R (R Z7674 u116 116) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2556 113),Z4971⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7193 u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1911,(R Z7769 u99 99),Z1911,Z1911⟩,Z2994,Z6734⟩,⟨⟨Z1147,(R Z7339 u119 119),Z1147,Z1147⟩,⟨Z2136,(R Z7844 u119 119),Z2136,Z2136⟩,(R u112 (R u96 Z3310 96) 112),(R Z6844 u119 119)⟩,⟨⟨Z1372,Z7482,Z1372,Z1372⟩,Z2306,Z3617,Z6949⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z6992 u99 99),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1426 32),Z7547,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2344,Z3704⟩,⟨⟨Z591,(R Z7124 u119 119),Z591,Z591⟩,⟨(R u96 Z1607 96),(R Z7704 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2724 113),Z5727⟩,⟨⟨Z1016,(R Z7244 u119 119),Z1016,Z1016⟩,⟨Z1960,(R Z7789 u99 99),Z1960,Z1960⟩,Z3105,Z6759⟩,⟨⟨(R u96 Z1232 96),(R Z7385 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2177,Z3385,Z6864⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z7016 u116 116),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1477,(R Z7620 u116 116),Z1477,Z1477⟩,(R u112 (R u78 Z2390 78) 112),Z3830⟩,⟨⟨(R u78 Z705 78),(R Z7146 u116 116),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1736 u33 33) u50 50),Z7732,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u51 Z2794 51),Z6551⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7264 u99 99),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1996,(R Z7807 u116 116),Z1996,Z1996⟩,Z3158,Z6786⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z7439,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2205,Z3449,Z6881⟩⟩,⟨⟨⟨Z336,Z7035,Z336,Z336⟩,⟨Z1509,(R Z7657 u99 99),Z1509,Z1509⟩,(R u112 Z2474 112),Z3874⟩,⟨⟨(R Z775 u80 80),(R Z7168 u119 119),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1828,(R Z7756 u116 116),Z1828,Z1828⟩,Z2942,Z6719⟩,⟨⟨Z1126,Z7291,Z1126,Z1126⟩,⟨(R u112 Z2074 112),Z7831,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3256,Z6827⟩,⟨⟨Z1348,(R Z7464 u119 119),Z1348,Z1348⟩,(R u112 Z2273 112),Z3538,Z6910⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z7083,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 (R u78 Z1557 78) 96),(R Z7678 u119 119),(R u96 (R u78 Z1557 78) 96),(R u96 (R u78 Z1557 78) 96)⟩,(R u51 (R u49 Z2576 49) 51),Z5258⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z7200,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7773 u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2998,Z6740⟩,⟨⟨Z1164,(R Z7353 u99 99),Z1164,Z1164⟩,⟨Z2144,(R Z7850 u119 119),Z2144,Z2144⟩,Z3321,(R Z6848 u99 99)⟩,⟨⟨Z1388,Z7488,Z1388,Z1388⟩,Z2315,Z3637,Z6954⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z6999,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1444 96),(R Z7554 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2351 48),Z3756⟩,⟨⟨(R Z617 u80 80),Z7132,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u32 Z1642 32),(R Z7712 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2734,Z5761⟩,⟨⟨(R Z1040 u116 116),(R Z7251 u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1969,(R (R Z7793 u99 99) u119 119),Z1969,Z1969⟩,(R (R Z3130 u53 53) u57 57),Z6764⟩,⟨⟨(R u96 Z1242 96),(R Z7393 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2182,Z3418,(R Z6869 u116 116)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7020,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1484,Z7645,Z1484,Z1484⟩,(R u112 Z2429 112),Z3849⟩,⟨⟨(R u78 Z716 78),(R Z7152 u116 116),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7736 u99 99),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R Z2888 u116 116) u119 119),(R (R Z6579 u99 99) u116 116)⟩,⟨⟨Z1096,Z7273,Z1096,Z1096⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z7814 u119 119),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,Z3184,(R Z6797 u99 99)⟩,⟨⟨Z1309,(R Z7447 u116 116),Z1309,Z1309⟩,Z2228,Z3495,Z6889⟩⟩,⟨⟨⟨Z354,(R Z7044 u99 99),Z354,Z354⟩,⟨Z1514,(R Z7661 u116 116),Z1514,Z1514⟩,(R u112 (R Z2487 u80 80) 112),Z4737⟩,⟨⟨Z883,(R Z7179 u99 99),Z883,Z883⟩,⟨(R (R Z1869 u99 99) u116 116),Z7760,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R (R Z2968 u50 50) u57 57),Z6724⟩,⟨⟨Z1130,Z7304,Z1130,Z1130⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7835 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3262 u119 119),Z6831⟩,⟨⟨Z1353,(R Z7474 u116 116),Z1353,Z1353⟩,(R u112 Z2280 112),Z3559,Z6915⟩⟩,⟨⟨⟨Z531,Z7090,Z531,Z531⟩,⟨(R u96 (R u78 Z1561 78) 96),(R Z7682 u119 119),(R u96 (R u78 Z1561 78) 96),(R u96 (R u78 Z1561 78) 96)⟩,(R u51 (R u49 Z2586 49) 51),Z5267⟩,⟨⟨Z967,Z7210,Z967,Z967⟩,⟨Z1929,(R Z7777 u99 99),Z1929,Z1929⟩,(R Z3046 u115 115),(R Z6744 u119 119)⟩,⟨⟨Z1180,(R Z7362 u99 99),Z1180,Z1180⟩,Z2156,Z3326,(R (R Z6852 u99 99) u119 119)⟩,⟨⟨Z1400,(R Z7506 u116 116),Z1400,Z1400⟩,Z2328,Z3661,(R Z6962 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22751 ok22751)
