import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35747 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3162411) (lf 9076707902657212792870) (lf 1106053)) (node (lf 102816082665643) (lf 7527046286976412385308) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906181) (lf 9002893888271801679880) (lf 128107668906181) (lf 128107668906181)) (node (lf 942187) (lf 9002776801278559600660) (lf 942187) (lf 942187))) (node (node (lf 112711552868493) (lf 3473761) (lf 9224434994127162933316) (lf 112711552868493)) (node (lf 7583703087) (lf 7379517376979811090472) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 1062926485121351692) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399416012) (lf 1098969576328445974) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 117110136316053) (lf 900827138327379996) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 8855401042256591503444) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 137448349712396) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 11006148634) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 29140078370853) (lf 7896161305839299887120) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564857) (lf 6051198663690790535176) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 8707809036785230168078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093889002893577273406) (lf 7305658340891777351716) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 7748515309948968140842) (lf 13221798021)) (node (lf 59926672416805) (lf 7822320292945868685340) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486246157188972619) (lf 9224416946743304585224) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129453998121) (lf 9224281845351552991252) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014783430656015) (lf 3244397) (lf 135253218738246) (lf 1216014783430656015)) (node (lf 1491124) (lf 8855392010868080934952) (lf 1491124) (lf 1491124)) (node (lf 7583965263) (lf 7748380185467472363532) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597586608) (lf 1044942872669356054) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13745439023113) (lf 981894683016511560) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 108856349040666) (lf 16845889723) (lf 16845889723)) (node (lf 65426915254355) (lf 78067070582798) (lf 65426915254355) (lf 65426915254355)) (node (lf 136904835801273) (lf 945849385739436058) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 161631296618535) (lf 7379409281792660979736) (lf 161631296618535) (lf 161631296618535)) (node (lf 117111747322053) (lf 909801896485765128) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 9224470993237368012814) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 9002893903664964468772) (lf 2105593) (lf 2105593)))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 115460130095146) (lf 84122371432583)) (node (lf 103915460010125) (lf 9298239962830412316700) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 9076437672385918910476) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110232232) (lf 90162369609750) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 137452510462026) (lf 82209907429036952849072140)) (node (lf 101716973625493) (lf 9298086850338686091310) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 7748515293456293724172) (lf 14027399313) (lf 14027399313)) (node (lf 13724936103172250681396) (lf 13556596758) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107160603) (lf 7600743184681767469072) (lf 6107160603) (lf 6107160603)) (node (lf 12685107357) (lf 14094180434) (lf 12685107357) (lf 12685107357)) (node (lf 1108007568621101266) (lf 945833992576516110) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067163835) (lf 945864778902454298) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 22542605918217) (lf 9297978751853001097240) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 9127018504) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087583) (lf 738671705165348884) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 9076843009546522525732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624270987) (lf 3277139) (lf 108864805060676) (lf 13624270987)) (node (lf 97318524510375) (lf 7822239229252087496734) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 882782497342144524) (lf 130305886822541) (lf 130305886822541)) (node (lf 1126029664986939562) (lf 909817289648668694) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 9224471030620763357266) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 9298113876334496874550) (lf 12416639143) (lf 12416639143)) (node (lf 119860996235458) (lf 9076707888363561631756) (lf 119860996235458) (lf 119860996235458)) (node (lf 65428660084791) (lf 1099008059235991574) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 17044242358287) (lf 7822131135164449013776) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 76974940848136) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 93468018163726) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 15570108442) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289445) (lf 6198817663272125448220) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166964745) (lf 8707610875103090622472) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587295) (lf 90169885884436) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 9224137740059081523238) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 9076843010646034153510) (lf 1597575)) (node (lf 129205167022219) (lf 7895990175650529263644) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262142083443769540) (lf 108860778528776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 7453367392674450538516) (lf 1925315) (lf 1925315))) (node (node (lf 6346382602072256233604) (lf 3162467) (lf 9076897070334237114436) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 1125976880844062732) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399170220) (lf 891806189405683734) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 954848893111279748) (lf 963877533244899358) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319253) (lf 666610811652964366) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393833) (lf 765703198936973338) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 160532187676709) (lf 9298122862643030704144) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515697) (lf 7305577260705321746440) (lf 1515697) (lf 1515697)) (node (lf 122610245066955) (lf 9224317870850037137422) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578693311) (lf 91270471270436) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 9076680883258471776298) (lf 13355786375)) (node (lf 97318390292645) (lf 9371846795140289593372) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478226456770) (lf 135249057988616) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621357445551554600) (lf 8707908119275567382548) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113809185431687) (lf 3375473) (lf 9224480031222948347974) (lf 113809185431687)) (node (lf 64325524299813) (lf 8855401018067335692328) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448785) (lf 9002758782482003574796) (lf 5436448785) (lf 5436448785)) (node (lf 8255348851) (lf 1107993268392067094) (lf 8255348851) (lf 8255348851))) (node (node (lf 101715094446217) (lf 954876383787122766) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 270362) (lf 1548349) (lf 1548349)) (node (lf 65426781003799) (lf 891790796242731022) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854496202495295672) (lf 1098971775351734298) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005338443943) (lf 9371657641756916432920) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284611965122) (lf 9126985736) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853205) (lf 747678904554274836) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111941) (lf 3375433) (lf 127554758180906) (lf 110512261111941)) (node (lf 6936768500368374268044) (lf 6715371534432717832222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 108856348983318) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316511015053) (lf 3187075) (lf 8707908153360427843666) (lf 97316511015053)) (node (lf 134702859460773) (lf 9298113871936450363438) (lf 134702859460773) (lf 134702859460773)) (node (lf 63227757764691) (lf 9224254819355742208012) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641074869) (lf 1044950569250865174) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 9297843639466133225488) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 15570575464) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 1098956382188814350) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 1098987168514752538) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347790445215167578120) (lf 8855337958876459368472) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8486466157489772093634) (lf 6125057697579801018376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523604047) (lf 891794094777647124) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 137449960325156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 111063828348996) (lf 24740957921293)) (node (lf 96218744414351) (lf 7896107270340352737310) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 1044912086343401484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 11006148630) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 221207) (lf 3506559) (lf 134155988795496) (lf 221207)) (node (lf 16577454263) (lf 9372080996614564446262) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045651) (lf 115458116829196) (lf 64327672045651) (lf 64327672045651)) (node (lf 13798705064518622036022) (lf 16509747222) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 104464343359630) (lf 9297915697060171284496) (lf 104464343359630) (lf 104464343359630)) (node (lf 12819325087) (lf 639585915622244360) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 7453367389375915655182) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 15838576666) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128105521160329) (lf 7822131141761518780444) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 7453250292487068925960) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056849) (lf 7231871355800711905300) (lf 1056849) (lf 1056849)) (node (lf 3195173) (lf 107763280150566) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 10000343173) (lf 3359031) (lf 9224434977634488516646) (lf 10000343173)) (node (lf 1053944578930204810) (lf 7379517370382741323804) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769480) (lf 9224281838754483224584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 9076680871163843870740) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 111063962566726) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 9298059825442386935848) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 7305649320498383061004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 1062942977795899414) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5838675991) (lf 981891932693938220) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9395511308) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 6272559595874242691086) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 1044926379994693658) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810742502202318980) (lf 6420169582758764707864) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 81372987424776) (lf 1663171) (lf 1663171)) (node (lf 999920078253867210) (lf 129751902421006) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153061709118423230) (lf 7231889378995314442276) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 891803995215036551) (lf 3178821) (lf 9076689890457726533674) (lf 891803995215036551)) (node (lf 95119232770189) (lf 9298086840443081441308) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 9224479997138087886856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915977) (lf 129752305074196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 9224317903835385970762) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 9298239969427482083368) (lf 12416622741) (lf 12416622741)) (node (lf 14027448525) (lf 7453250294686092181516) (lf 14027448525) (lf 14027448525)) (node (lf 8255332435) (lf 1044943972181000214) (lf 8255332435) (lf 8255332435))) (node (node (lf 972878685320454280) (lf 1135024766928781398) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074925) (lf 135247849332762) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748167) (lf 1062927584632946702) (lf 119311441748167) (lf 119311441748167)) (node (lf 114248139091603013227069530) (lf 945863679390810138) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 819750800968704134) (lf 7600842268271616311320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 954875284410613892) (lf 738665108095582216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832804045) (lf 909808493555531796) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 8560199067492894195748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 129753781469226) (lf 7379454313395251101828)) (node (lf 8707709974640019669132) (lf 9297915704756752678942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 81373255860236) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255266859) (lf 213014) (lf 8255266859) (lf 8255266859))) (node (node (lf 114910844559503) (lf 3375485) (lf 9224416987425234813010) (lf 114910844559503)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 63228026216531) (lf 108861046964236) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982617780) (lf 1108000964973576214) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 103914386137229) (lf 7379400270195359711248) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 17248977012) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 7748371179367729233934) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 13556596762) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 8560027915313891016712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967070927) (lf 9932324884) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 7305676356389798494246) (lf 3375385) (lf 3375385)))) (node (node (node (lf 86321394720907) (lf 3490135) (lf 115461874925636) (lf 86321394720907)) (node (lf 792729753094504590) (lf 8855392005370522796062) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1695823) (lf 1107962482066112524) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 765703198936973334) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1946361877) (lf 1135014318145765392) (lf 137454792163436) (lf 1946361877)) (node (lf 3825655849) (lf 7896161336625625464904) (lf 3825655849) (lf 3825655849)) (node (lf 64327672045637) (lf 8707908114877520871436) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204444672183) (lf 1126035154961088534) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 9297978747454954586128) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 7748272096877392019464) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 9076680867865308987406) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 16375513114) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8560118009301034123400) (lf 9371657643955939688476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 110514274869385) (lf 93467615510536) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 91269397528596) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 7453376409769309945894) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 11074117765) (lf 3359035) (lf 9076897053841562697766) (lf 11074117765)) (node (lf 24741897609229) (lf 9297978754052024352796) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 9002956938666584981512) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108013067185733798) (lf 7748542319452104507412) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 43432789811215) (lf 3309929) (lf 9224317901636362715206) (lf 43432789811215)) (node (lf 16174686377) (lf 8855364989270316662824) (lf 16174686377) (lf 16174686377)) (node (lf 999912930287337614) (lf 6272640659568023879692) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057856689) (lf 1125993373518610454) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838725143) (lf 981891933633462330) (lf 5838725143) (lf 5838725143)) (node (lf 12685107371) (lf 111059332055062) (lf 12685107371) (lf 12685107371)) (node (lf 8117540287063797563540) (lf 8707529813608332689422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775325369) (lf 1107976775717404698) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98967590576260) (lf 9297861658262689251352) (lf 98967590576260) (lf 98967590576260)) (node (lf 1459212463857270853) (lf 747672307484508168) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1126021967331868874) (lf 134149948997646) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056889) (lf 9076563786369625047076) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 111062083518506) (lf 40134926016521)) (node (lf 130303739125901) (lf 9371900838335818137628) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458688581) (lf 7748272099076415275020) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789159081) (lf 137448886583316) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 3277173) (lf 9224416983027188301898) (lf 1187857)) (node (lf 16443220149) (lf 9298122878036193493036) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 93467883945996) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 1126008766681628694) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 50029859676187) (lf 5829855753602429288464) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 17248583748) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068499) (lf 747675606019424270) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140459) (lf 1098986069003108378) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1035927981531652230) (lf 7600878297068635340824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468220762757857351) (lf 891787497707880456) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832738461) (lf 9932292116) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 115459727441956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3342667) (lf 9076897056040585953322) (lf 9597722763)) (node (lf 34637770743847) (lf 9297942726354516951070) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 76967558955020) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 747687700647411734) (lf 15906726059) (lf 15906726059))) (node (node (lf 6493974569610265067656) (lf 3473789) (lf 134154512400466) (lf 6493974569610265067656)) (node (lf 11437260579666835849238) (lf 9298086854736732602422) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12470512453668972429395) (lf 7748542315054057996300) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69827109511283) (lf 1099005860212703254) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 990879889489035404) (lf 8855139796094808195088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228309039) (lf 630578716367486984) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 7231889366900686536718) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 1098993765584617498) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101716168335497) (lf 9371909843336049639448) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 7231871349203642138632) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587351) (lf 6125057704176870785044) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 8707628905994274553894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112711552835723) (lf 3318163) (lf 8707908145663846449220) (lf 112711552835723)) (node (lf 1450033) (lf 6715398561528040243240) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 765688905285713932) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 945847186716147734) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704687637) (lf 981891931351760920) (lf 9224480056511715786868) (lf 5704687637)) (node (lf 3825541145) (lf 9298239987019668127816) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 9003074034455920082956) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310323383) (lf 891802890870751258) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1319069) (lf 7822347307946563190800) (lf 1319069) (lf 1319069)) (node (lf 516129) (lf 9076437670186895654920) (lf 516129) (lf 516129)) (node (lf 67626072694859) (lf 9076689875064563744782) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 1126034055449444378) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1342104577880981547) (lf 7822176177757792567324) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119310502125705) (lf 7748515291257270468616) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810649) (lf 7453250299084138692628) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 8560199068592405823526) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1138821) (lf 3195179) (lf 9224281855247157641254) (lf 1138821)) (node (lf 96218878664843) (lf 7895981168451274506268) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502109321) (lf 9076680864566774104072) (lf 119310502109321) (lf 119310502109321)) (node (lf 23757471850) (lf 9076563777573532024852) (lf 23757471850) (lf 23757471850))) (node (node (lf 112710479093893) (lf 3490145) (lf 134153572876356) (lf 112710479093893)) (node (lf 3288670225) (lf 7822239234749645635624) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 9395453964) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399415980) (lf 1107976775717404694) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 99516339626117) (lf 927848736091652124) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622839) (lf 9298122900026426048596) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 9076897039547911536652) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117028512710705334) (lf 1098968476816801818) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1315079681447624741) (lf 8855391997673941401616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564849) (lf 6124985639985762959368) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 115458251046926) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893308837950) (lf 7453232293481722200100) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 8560172049193664806954) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 7896107269240841109532) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410416455883) (lf 129751499767816) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 8560235087493820203028) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014783430770703) (lf 3309933) (lf 137452242026566) (lf 1216014783430770703)) (node (lf 1523892) (lf 9298113868637915480104) (lf 1523892) (lf 1523892)) (node (lf 5436465169) (lf 8560036924712169029644) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597390000) (lf 1062957271447273494) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84628054252200188107210772) (lf 1080973874818842696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610987) (lf 108860308766746) (lf 138001528610987) (lf 138001528610987)) (node (lf 65427317907539) (lf 738668406630432782) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302812360920) (lf 1044928579017981978) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 161631833489447) (lf 7600770210677578252312) (lf 161631833489447) (lf 161631833489447)) (node (lf 112713432342661) (lf 945830694041600008) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369941) (lf 9224480000436622770190) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 9224254832549881741348) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92918464454791) (lf 3260743) (lf 9076743933653255077930) (lf 92918464454791)) (node (lf 130304812884133) (lf 9372026939125384740892) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 666609712141336588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129196200) (lf 91262015455254) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 82209907429036952849072136) (lf 3277175) (lf 9076897073632771997770) (lf 82209907429036952849072136)) (node (lf 134702591025317) (lf 9371873826633658515502) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 8560172032700990390284) (lf 16174948497) (lf 16174948497)) (node (lf 13724918087124272185396) (lf 1098989367538040854) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 6107389979) (lf 7822104113566684741648) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 14093918290) (lf 16980091067) (lf 16980091067)) (node (lf 1108004270019068102) (lf 1044913185855062030) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067032763) (lf 1044943972181000218) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 1098953083653931016) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054863) (lf 747678904554307604) (lf 6376054863) (lf 6376054863)) (node (lf 3326221) (lf 9224416962136467374116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624500363) (lf 3293523) (lf 9002902928456405270596) (lf 13624500363)) (node (lf 97318524510351) (lf 8855256897381701435422) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 891789696731103244) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 945846087204503574) (lf 1941613) (lf 1941613))) (node (node (lf 188437) (lf 3408255) (lf 9224480037820018114642) (lf 188437)) (node (lf 16577405111) (lf 9371900852629469298742) (lf 16577405111) (lf 16577405111)) (node (lf 119861130453186) (lf 9224281840953506480140) (lf 119861130453186) (lf 119861130453186)) (node (lf 69826975031351) (lf 1108015258624950294) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798358) (lf 7379454313390888255504) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 9002641686692668473352) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 9076563774274997141518) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 1099005860212703258) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128105521160357) (lf 6420178592157042720796) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 91268592222216) (lf 57729259986953) (lf 57729259986953)) (node (lf 778333) (lf 9076536755975767752724) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 7453367402570055188518) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 129753513033766) (lf 1597579)) (node (lf 837765199746654346) (lf 8855220867485170778140) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7969930299079227113608) (lf 111059801817096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15705358530) (lf 7748515297854340235284) (lf 15705358530) (lf 15705358530))) (node (node (lf 7526974222789667537028) (lf 3195235) (lf 9224471022924181962820) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 6125057699778824273932) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 909820588183601174) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519273109) (lf 963877533915988008) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 666610811921399822) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295513) (lf 882796790993436698) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517413531813) (lf 9298239956233342550032) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 7748299118475156291592) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003676356819) (lf 8707908115977032499214) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 9002758795676143108132) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 9224254835848416624682) (lf 11208351879)) (node (lf 97318390292621) (lf 7822347314543632957468) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 137448081276936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598065704) (lf 127553281785876) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198713999) (lf 3408241) (lf 8707809069770579001418) (lf 113811198713999)) (node (lf 64324987297813) (lf 9298122875837170237480) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 9076545758776975998988) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 1126007667169984534) (lf 7852679251) (lf 7852679251))) (node (node (lf 119307280490633) (lf 981897981551394894) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 1318938) (lf 4094124077) (lf 4094124077)) (node (lf 65426780905495) (lf 909805195020648462) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 1107978974740693018) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 6715371531134182948888) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 1098953083653898248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853197) (lf 765693303332192276) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 9003056036550084984874) (lf 110512261177481)) (node (lf 8707709976289488486564) (lf 7600815249972386922526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323595) (lf 7748299120674179547148) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 115454224056342) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697059469) (lf 3219847) (lf 127557442535506) (lf 114908697059469)) (node (lf 134702859460757) (lf 9371900848231422787630) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 7453376395475658784780) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 1062964968028782614) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 33537050976269) (lf 5829873768000938803216) (lf 33537050976269) (lf 33537050976269)) (node (lf 12684992669) (lf 17248878696) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 1107963581577773070) (lf 5973401685) (lf 5973401685)) (node (lf 138004481663163) (lf 1107994367903711258) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 89464347826477860678582280) (lf 9298059816646293913624) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7896134315035445444742) (lf 6272631650169745866760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6375989279) (lf 945837291111399444) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 9076897052742051069988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1206988891270283277) (lf 3490133) (lf 9002920942854914785348) (lf 1206988891270283277)) (node (lf 105015105904783) (lf 7822347315643144585246) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 1062926485121318924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 1098968476816801814) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 679959) (lf 3539327) (lf 137454523727976) (lf 679959)) (node (lf 16577388711) (lf 7896161328929044070458) (lf 16577388711) (lf 16577388711)) (node (lf 51132995624981) (lf 9002956940865608237068) (lf 51132995624981) (lf 51132995624981)) (node (lf 13798732086116386258998) (lf 16778215446) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 122058542678175) (lf 7822203192758487072784) (lf 122058542678175) (lf 122058542678175)) (node (lf 17114325179) (lf 6051171642093026263048) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 8560172033800502018062) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180221) (lf 1099008059235991578) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6789194545579406164104) (lf 7895918118056491204636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 7748398197666958622728) (lf 114912455614661) (lf 114912455614661)) (node (lf 663585) (lf 7305658332095684329492) (lf 663585) (lf 663585)) (node (lf 3227941) (lf 9002893904764476096550) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074084997) (lf 3424567) (lf 134151559610406) (lf 11074084997)) (node (lf 1053944579064422538) (lf 7822239228152575868956) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560262142083443753096) (lf 8560235080896750436360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 9224254823753788719124) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582788) (lf 3342691) (lf 9224281872839343685702) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9371846801737359360040) (lf 11879686289) (lf 11879686289)) (node (lf 936862535504150670) (lf 7748371178268217606156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577380161131920359472) (lf 11408850966) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 30238650343447) (lf 963877534318641198) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064422427) (lf 81366075260948) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510330671253) (lf 7305577264003856629774) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554777) (lf 1062940778772611098) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98967590600869) (lf 6715317487938654404632) (lf 98967590600869) (lf 98967590600869)) (node (lf 1728707) (lf 9076464691784659927048) (lf 1728707) (lf 1728707)) (node (lf 1126021967399051474) (lf 9003074035555431710734) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061708849987774) (lf 7748398213060121411620) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1122313) (lf 3195205) (lf 7748542331546732412970) (lf 1122313)) (node (lf 130303739125925) (lf 7896161312436369653788) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 5460875833932270125068) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 9224434967738883866644) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842271574581174410) (lf 3506545) (lf 8707908148962381332554) (lf 7600842271574581174410)) (node (lf 16443187381) (lf 9372026945722454507560) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 7748398199865981878284) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 1062958370958917654) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161560200) (lf 1144031966183538774) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094074909) (lf 135248588226586) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415315) (lf 9529638926) (lf 135804250415315) (lf 135804250415315)) (node (lf 114248139091603013227069498) (lf 1044942872669356058) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 1035927981531660455) (lf 7895990173451506008088) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630279) (lf 747672307484540936) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 945837291111366676) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 111061680865316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 134151828045866) (lf 7379454317793297612932)) (node (lf 8707709976289488437388) (lf 7527046288075924013086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9002677717688710758412) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 134148203429910) (lf 7181262891) (lf 7181262891))) (node (node (lf 97316510998665) (lf 3391869) (lf 129756465823826) (lf 97316510998665)) (node (lf 65424767508519) (lf 9298059833138968330294) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107619411) (lf 9002902897670079692812) (lf 6107619411) (lf 6107619411)) (node (lf 136355885252788) (lf 1126015363751493654) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 121506572181645) (lf 7600761199080276983824) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341807) (lf 5239505895649074839560) (lf 4228341807) (lf 4228341807)) (node (lf 5973385289) (lf 90169483231246) (lf 5973385289) (lf 5973385289)) (node (lf 1135045110511911098) (lf 1044950569250865178) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 128104447402149) (lf 9371900836136794882072) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 1098959680723697684) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 7453250308979743342630) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95117487743115) (lf 3539287) (lf 9002956971651933814852) (lf 95117487743115)) (node (lf 855780697969082510) (lf 9298113863140357341214) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 44535523139655) (lf 1125976880844029964) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314407980) (lf 882796790993436694) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5704458261) (lf 878288798956634136) (lf 135256305746036) (lf 5704458261)) (node (lf 3825655833) (lf 8855392028460266979400) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 127552744914956) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440087) (lf 747687700647411738) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 270361) (lf 7600959357463881646096) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 8559928836122088685576) (lf 12819226783) (lf 12819226783)) (node (lf 51133398278219) (lf 9224254820455253835790) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 16509747226) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8560118009301034107016) (lf 6715371533333206204444) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035271) (lf 9076563770976462258184) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827025) (lf 9076545763175022510100) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 8707755006783841157158) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 13221601413) (lf 3391803) (lf 9224471006431507546150) (lf 13221601413)) (node (lf 59926403964965) (lf 9371765730346996776988) (lf 59926403964965) (lf 59926403964965)) (node (lf 58829979623499) (lf 9076743914961557405704) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 8560199058696801173524) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3342697) (lf 127556637229126) (lf 43433863553039)) (node (lf 16174686353) (lf 9298086847040151207976) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 7231871351402665394188) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 891820483057057814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 927851487487967304) (lf 5838921751) (lf 5838921751)) (node (lf 16845873339) (lf 115457378631702) (lf 16845873339) (lf 16845873339)) (node (lf 9003002018649834406036) (lf 81373390077966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641238745) (lf 1125991174495322138) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1368103) (lf 9371648634557661675544) (lf 1368103) (lf 1368103)) (node (lf 178125984563269) (lf 765686706262425608) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869909) (lf 135249460641806) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 7748515306650433257508) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 9076707904856236048426) (lf 40134926082057)) (node (lf 97318390243469) (lf 8855401011470265925660) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 8559928838321111941132) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 9076897043945958047764) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 3309941) (lf 129755928952906) (lf 9346855575561)) (node (lf 12148056213) (lf 7822239238048180518958) (lf 12148056213) (lf 12148056213)) (node (lf 16174948557) (lf 9076563773175485513740) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 945866977925742614) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959660571) (lf 6420151563962208682000) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 13288874054) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 765690004797341710) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140443) (lf 1107993268392067098) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1384489) (lf 7822239225953552613400) (lf 1384489) (lf 1384489)) (node (lf 179225630408775) (lf 945830694041632776) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353181) (lf 1098959680723664916) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 9002956954059747770404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476770955) (lf 3457357) (lf 9224471008630530801706) (lf 11476770955)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 738667307118805004) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250187) (lf 765702099425329174) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 135254024044626) (lf 7674566190327676371080)) (node (lf 11437512784544570728470) (lf 9371873831031705026614) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 120410953392339) (lf 8707773006888699510796) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440377431) (lf 1108013059601661974) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 990895282853224596) (lf 9297861653864642740240) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4228309023) (lf 7305541231908302716936) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 7305676343195658960910) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 1108000964973576218) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 128105521160359) (lf 9298140881439586730008) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 7305658325498614562824) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 6272631656766815633428) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 93469628776486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 95117487743109) (lf 3375457) (lf 127556503011396) (lf 95117487743109)) (node (lf 3288719405) (lf 7822203205952626606120) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 882782497342177292) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057873069) (lf 1044926379994693654) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641405253634983526424) (lf 7896161339924160348238) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 134704738771155) (lf 9224434963340837355532) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 945846087204503578) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319065) (lf 8855364976076177129488) (lf 1319065) (lf 1319065)) (node (lf 401441) (lf 9224011622776840503304) (lf 401441) (lf 401441)) (node (lf 50033349713947) (lf 9224263827654508593166) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1126035154961088538) (lf 2089087) (lf 2089087))) (node (node (lf 1342130966160048171) (lf 7895963154052764991516) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128106595147913) (lf 8560172030501967134728) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810641) (lf 7748398204264028389396) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 8707773021182350671910) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1597573) (lf 3244331) (lf 115459861659686) (lf 1597573)) (node (lf 102816082649227) (lf 7600842270470639566876) (lf 102816082649227) (lf 102816082649227)) (node (lf 128106595131529) (lf 9224254817156718952456) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 9224137730163476873236) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3514795) (lf 135253084520516) (lf 112711552835717)) (node (lf 7583703081) (lf 7896026211044618059816) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1098955282677186572) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218401956012) (lf 1125991174495322134) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 963877533110681628) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 9371909876321398472788) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 9224470992137856385036) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050110474928310) (lf 1107975676205760538) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 160531650773029) (lf 9298113855443775946768) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548473) (lf 6272559592575707807752) (lf 1548473) (lf 1548473)) (node (lf 138003542139091) (lf 9002956941965119864846) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889951) (lf 8560036937906308562980) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8707746001783609655338) (lf 9597689991)) (node (lf 59927477723173) (lf 8855337961075482624028) (lf 59927477723173) (lf 59927477723173)) (node (lf 129207314784459) (lf 9224434961141814099976) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361844068098120) (lf 8707809040083765051412) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 96216999387275) (lf 3342701) (lf 9076897071433748742214) (lf 96216999387275)) (node (lf 1523894) (lf 9371900844932887904296) (lf 1523894) (lf 1523894)) (node (lf 5436448841) (lf 8707610877302113878028) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011328954544) (lf 13153894422) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054252200188107210760) (lf 1135017070347386952) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856939) (lf 115454224113690) (lf 16845856939) (lf 16845856939)) (node (lf 65426781003847) (lf 765690004797308942) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 1062942977795899418) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 161631833538599) (lf 7822131139562495524888) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111478853765) (lf 1044909887320145928) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241820701) (lf 81365605466132) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 7453376408669798318116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454789) (lf 3293511) (lf 9224317886243199926314) (lf 92918464454789)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 666609712409772044) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621220008) (lf 93461307146262) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 9224471026222716846154) (lf 82209907429036952849055752)) (node (lf 134702591025301) (lf 7896161322331974303790) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 8707745985290935238668) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781667380) (lf 1107996566926999574) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 17248698450) (lf 12685058221) (lf 12685058221)) (node (lf 1108007568621101254) (lf 1062927584632979470) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578791643) (lf 1062958370958917658) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023109831) (lf 1107960283042889736) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523604055) (lf 765693303332225044) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 129753378816036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 909820592747806859) (lf 3342675) (lf 9076689904751377694788) (lf 909820592747806859)) (node (lf 97318524477583) (lf 9297978755151535980574) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 909804095509020684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 1044925280483049494) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 221205) (lf 3441023) (lf 129757942218856) (lf 221205)) (node (lf 135802102669479) (lf 9298239977124063477814) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 8560235083095773691916) (lf 1744981) (lf 1744981)) (node (lf 13798732086666477846614) (lf 1126029657402867734) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 86441664369572614550765582) (lf 7600815242275805528080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325111) (lf 5460875831733246869512) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 9224137726864941989902) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 1108013059601661978) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104447385737) (lf 6715326497336932417564) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 9224119709167897591816) (lf 57729259970569) (lf 57729259970569)) (node (lf 778273) (lf 9224110708565712601108) (lf 778273) (lf 778273)) (node (lf 3522847) (lf 8560172046994641551398) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 106661890015364) (lf 3457327) (lf 9003074048749571244070) (lf 106661890015364)) (node (lf 1053944579064430763) (lf 9297942725255005323292) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8560226109437932765320) (lf 9002920909869565952008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 3228003) (lf 9224480030123436720196) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 7896107275837910876200) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 6272631652368769122316) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695761) (lf 945849385739436054) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087250813060) (lf 981891932425502760) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622825) (lf 9298239994716249522262) (lf 16711622825) (lf 16711622825)) (node (lf 119311307415701) (lf 6051198666989325418510) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528440295481) (lf 891803990382395418) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99517145063557) (lf 5829873772398985314328) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 8559955857719852957704) (lf 1614019) (lf 1614019)) (node (lf 138003676356811) (lf 127552879132686) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118619838) (lf 9076545771971115532324) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 7748524317148222898218) (lf 13355835527)) (node (lf 130304007577771) (lf 7896134290838605381660) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 9076897037348888281096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 9076843000750429503508) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6420178585566483398790) (lf 3441009) (lf 115462277578826) (lf 6420178585566483398790)) (node (lf 11363716799950966136852) (lf 9371909852132142661672) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 9224119711366920847372) (lf 5436416017) (lf 5436416017)) (node (lf 8255365235) (lf 909835981346619414) (lf 8255365235) (lf 8255365235))) (node (node (lf 828750302635262088) (lf 963886881576763476) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124061) (lf 1056794) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215151126) (lf 945833992576483342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732068411) (lf 1125993373518610458) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 100617059360903) (lf 7895963151853741735960) (lf 100617059360903) (lf 100617059360903)) (node (lf 918844288368394372) (lf 1107960283042856968) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980353243) (lf 882786895388655636) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 9224263839749136498724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 6198790635083801870468) (lf 3490121) (lf 9076843012845057409066) (lf 6198790635083801870468)) (node (lf 8707655931444491223180) (lf 7822176178857304195102) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 8559955859918876213260) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 127550328356886) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 3244411) (lf 9003056058540317540434) (lf 97316511015049)) (node (lf 134702322458773) (lf 9298122879135705120814) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 8560181039900245147660) (lf 6107603027) (lf 6107603027)) (node (lf 138555110105300) (lf 14093533206) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 85837127663781805736280084) (lf 6198808649475800924176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 16375513121) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 1125977980355690510) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663447770) (lf 1126008766681628698) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 97318121824421) (lf 7896134288639582126104) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 7231862342004387381256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523603999) (lf 1044916484389945364) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 9224471005331995918372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1207006484530069517) (lf 3539285) (lf 9224281871739832057924) (lf 1207006484530069517)) (node (lf 105015105872015) (lf 9371873817837565493278) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 9395421196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1107975676205760534) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 679963) (lf 878285499884830736) (lf 9224471042715391262824) (lf 679963)) (node (lf 1107989974287311014) (lf 8855365006862502707272) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135158341) (lf 9076743917160580661260) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672231) (lf 1108019656671526934) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 999903581619609742) (lf 9297942718657935556624) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819292335) (lf 6272532570977943535624) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 107761669537806) (lf 16711884953) (lf 16711884953)) (node (lf 139104664527069) (lf 1108015258624950298) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8560081976655523119240) (lf 8855148809891132719132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125765) (lf 8560054936911655288840) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 7453232284685629177876) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 9076680881059448520742) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221568645) (lf 3522871) (lf 135251071254566) (lf 13221568645)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8707809033486695284744) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 7453376399873705295892) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3178857) (lf 115462009143366) (lf 1171471)) (node (lf 16174686381) (lf 7822347321140702724136) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 8560027917512914272268) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 111225898279994892218925104) (lf 1098971775351734294) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47830836387863) (lf 981891933230809140) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924883483) (lf 81372517711892) (lf 67623924883483) (lf 67623924883483)) (node (lf 134705007206549) (lf 7748299121773691174926) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775456473) (lf 11140382746) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 94569275629700) (lf 7895909108658213191704) (lf 94569275629700) (lf 94569275629700)) (node (lf 1613893) (lf 74768535699464) (lf 1613893) (lf 1613893)) (node (lf 1126021967399051466) (lf 9076861011850404134926) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056895) (lf 8560054952304818077732) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 8560199070791429079082) (lf 22541666230281)) (node (lf 103915460059277) (lf 8043735265026314502172) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 6051171644292049518604) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 134150351650836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842271574581174406) (lf 3539313) (lf 127556905664586) (lf 7600842271574581174406)) (node (lf 12685058213) (lf 9372080988917983051816) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 8560054939110678544396) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159669) (lf 13288128534) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080612379) (lf 1135039060579942512) (lf 2080612379) (lf 2080612379)) (node (lf 8389107765) (lf 11408850977) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415303) (lf 1125977980355657742) (lf 135804250415303) (lf 135804250415303)) (node (lf 114248065300118170422165562) (lf 1062957271447273498) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1035923583082487942) (lf 8855220865286147522584) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 47834058006599) (lf 765686706262458376) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 1044916484389912596) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 9076707901557701165092) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767399558) (lf 3244363) (lf 135251339690026) (lf 7379454317793767399558)) (node (lf 1433647) (lf 9150359766565317345310) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 9076464693983683182604) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846266603) (lf 135247849275414) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697043081) (lf 3416479) (lf 9076861049233799479378) (lf 114908697043081)) (node (lf 65425170161703) (lf 7822347328837284118582) (lf 65425170161703) (lf 65425170161703)) (node (lf 7718232147) (lf 9076689873965052117004) (lf 7718232147) (lf 7718232147)) (node (lf 138554908508340) (lf 1062977062656868374) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 121508719730837) (lf 7822122127965194256400) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341791) (lf 5460866824533992112136) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 7748380186566983991310) (lf 8120901717) (lf 8120901717)) (node (lf 1144052309766652090) (lf 1062964968028782618) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 97318121824393) (lf 8855401009271242670104) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 9076536749378697986056) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070879) (lf 1107966880112656404) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 7748398214159633039398) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112709673787531) (lf 3473755) (lf 9076743947946906239044) (lf 112709673787531)) (node (lf 855780697969049742) (lf 9298239963929923944478) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 738667307118837772) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429734148749316948012) (lf 891803990382395414) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 3557007381) (lf 900827138058944536) (lf 137455329034356) (lf 3557007381)) (node (lf 3825639465) (lf 9298113886230101524552) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 9224416948942327840780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775440055) (lf 765702099425329178) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 270353) (lf 7822320286348798918672) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 8707502788712033533960) (lf 17114325167) (lf 17114325167)) (node (lf 51133398212635) (lf 7453376396575170412558) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 16778215450) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400875) (lf 7379454319987958022172) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 9224137723566407106568) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 9224119715764967358484) (lf 2105567) (lf 2105567)) (node (lf 3227943) (lf 108862791794726) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 11074183301) (lf 3473723) (lf 9224480013630762303526) (lf 11074183301)) (node (lf 59927477723179) (lf 7600896313666168111132) (lf 59927477723179) (lf 59927477723179)) (node (lf 1486246156383649867) (lf 9224317867551502254088) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642313) (lf 111060607123476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3178861) (lf 129755660517446) (lf 43433863667727)) (node (lf 12550856885) (lf 9371873823335123632168) (lf 12550856885) (lf 12550856885)) (node (lf 5436465229) (lf 7305658327697637818380) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 909834881834975254) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447049751) (lf 954873085252239432) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393259) (lf 1318934) (lf 138001394393259) (lf 138001394393259)) (node (lf 9003002018649834291348) (lf 9076464695083194810382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641238713) (lf 882798990016725018) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 6198817661073102192664) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521434181) (lf 882780298318888968) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369947) (lf 137448483930126) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 8560172045895129923620) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989886728896521) (lf 3162439) (lf 9224281857446180896810) (lf 1188989886728896521)) (node (lf 130304007577765) (lf 9298122869240100470812) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8707502790911056789516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465800) (lf 9224470996535902896148) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 44531361898505) (lf 3342709) (lf 9076861044835752968266) (lf 44531361898505)) (node (lf 16443154597) (lf 9298059828740921819182) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 9224137725765430362124) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1044946171204288534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 6715299469142098378768) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 17248600134) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 882783596853805070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140411) (lf 1126007667169984538) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 26940786663461) (lf 7896026202248525037592) (lf 26940786663461) (lf 26940786663461)) (node (lf 179226167279687) (lf 1044909887320178696) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826911) (lf 1107966880112623636) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 9076743930354720194596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3359055) (lf 9224480015829785559082) (lf 13624254603)) (node (lf 11142112670088899674126) (lf 7379517371482252951582) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 130306155323533) (lf 747674506507763724) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 882795691481792534) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 137453047332946) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 7896161326730020814902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380739748034) (lf 111060070252556) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511223) (lf 1126027458379579414) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990895282853224588) (lf 9371648630159615164432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 8559919828922833928200) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 7748398200965493506062) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 1126015363751493658) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402121) (lf 9298239960631389061144) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 7453232278088559411208) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587343) (lf 7748371182666264117268) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 9002776811174164250662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112709673787525) (lf 3408225) (lf 9224416979728653418564) (lf 112709673787525)) (node (lf 3288719401) (lf 9297942731852075089960) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720623630) (lf 891789696731136012) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507057627309) (lf 1062940778772611094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 8855392031758801862734) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530389) (lf 134149814779916) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371723990) (lf 1044925280483049498) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1319057) (lf 9150512881256066826256) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 666607513118081032) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 111060204470286) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243728959) (lf 6272640672762163413028) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1342130966965354539) (lf 9297915703657241051164) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128107132035269) (lf 8707745983091911983112) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777873) (lf 8560054943508725055508) (lf 1777873) (lf 1777873)) (node (lf 3424553) (lf 111061815083046) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1138823) (lf 3309867) (lf 127554489745446) (lf 1138823)) (node (lf 129205167055019) (lf 7822203199355556839452) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035209) (lf 7748524298456525225992) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3539297) (lf 137452107808836) (lf 112711552966797)) (node (lf 7583703057) (lf 9297978760649094119464) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 1107962482066145292) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135037413930401964) (lf 882798990016725014) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 810733705035423876) (lf 1080971123422527516) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622745) (lf 9298239993616737894484) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 9224479999337111142412) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 1125990074983677978) (lf 2039929) (lf 2039929))) (node (node (lf 160532187643941) (lf 9371900831738748370960) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548465) (lf 7231790284410349322248) (lf 1548465) (lf 1548465)) (node (lf 138003542139083) (lf 9076743918260092289038) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889919) (lf 8707610890496253411364) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 107763548586026) (lf 11208302727)) (node (lf 59926403915789) (lf 9298059818845317169180) (lf 59926403915789) (lf 59926403915789)) (node (lf 129207314800843) (lf 134149546344456) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098088) (lf 115458653700116) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113809185431691) (lf 3285391) (lf 9224471024023693590598) (lf 113809185431691)) (node (lf 1482805) (lf 8043744278822639026216) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 91268860657676) (lf 7583965261) (lf 7583965261)) (node (lf 7986913395) (lf 1098986069003108374) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252200188107194376) (lf 963882483530252364) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004373065261226) (lf 115457378631706) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 47834326425623) (lf 882783596853772302) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 11408850970) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059377319) (lf 9297870665461944008728) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 1062924286098063368) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369885) (lf 738671705165316116) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 8560181053094384680996) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499205) (lf 3342663) (lf 8707908131370195288106) (lf 110510650499205)) (node (lf 130304812884109) (lf 9372080982320913285148) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 6124985642184786214924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 107756703137814) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 3449251) (lf 9224480033421971603530) (lf 79724190736521)) (node (lf 103915996881045) (lf 8855392014166615818286) (lf 103915996881045) (lf 103915996881045)) (node (lf 50033618231379) (lf 107761535320076) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 1126010965704917014) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944730714125) (lf 8855121781696298680336) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 1126015364221583442) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568553951430) (lf 9529671694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204578791611) (lf 13288128538) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 57727112224777) (lf 7896107267041817853976) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486173319) (lf 1125974681820807176) (lf 127007486173319) (lf 127007486173319)) (node (lf 6376054815) (lf 882786895388688404) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 135250937036836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3391829) (lf 9224263857341322543172) (lf 1155085)) (node (lf 105015105904807) (lf 7600896314765679738910) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 945832893064855564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 1062939679260966934) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 679957) (lf 3473791) (lf 9224435013918372233320) (lf 679957)) (node (lf 12819292327) (lf 9372026953419035902006) (lf 12819292327) (lf 12819292327)) (node (lf 48933972369429) (lf 8707809035685718540300) (lf 48933972369429) (lf 48933972369429)) (node (lf 13798732086666477846582) (lf 16375513110) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 122608365592719) (lf 7895963147455695224848) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 639585915353808904) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 7305793436785970806798) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245805) (lf 1126027458379579418) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104984289417) (lf 7600770212876601507868) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 7231889363602151653384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729169) (lf 6272640663966070390804) (lf 729169) (lf 729169)) (node (lf 3178789) (lf 8707745999584586399782) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 9463472261) (lf 3506485) (lf 9076861025044543668262) (lf 9463472261)) (node (lf 1053937981860438154) (lf 9371729701549977747484) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262138234951729288) (lf 9076707886164538376200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582794) (lf 3260771) (lf 8560199086184591867974) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 8855337967672552390696) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728646) (lf 7231862344203410636812) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129722695729) (lf 1044928579017981974) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087519248516) (lf 1135014319756378152) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622809) (lf 9372081028500401651824) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771093) (lf 6124985643284297842702) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445950943320) (lf 945847186716147738) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99517413499013) (lf 6198808653873847435288) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 8707529810309797806088) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 9003056021156922195982) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 9224119724561060380708) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 108863060230186) (lf 13356032135)) (node (lf 103915460059301) (lf 8855364982673246896156) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058123378647646346) (lf 9224470989938833129480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404841) (lf 9224416953340374351892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 9076743951245441122378) (lf 7600770206283894702214)) (node (lf 12416622757) (lf 9150566937645734903848) (lf 12416622757) (lf 12416622757)) (node (lf 7583965201) (lf 7231889365801174908940) (lf 7583965201) (lf 7583965201)) (node (lf 7986896979) (lf 945864778902454294) (lf 7986896979) (lf 7986896979))) (node (node (lf 972878685320454292) (lf 1135023667417153620) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107771) (lf 2105370) (lf 8389107771) (lf 8389107771)) (node (lf 103367511432038939215052822) (lf 1044913185855029262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 891820483057057818) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127005875364007) (lf 7895981166252251250712) (lf 127005875364007) (lf 127005875364007)) (node (lf 954873085387358340) (lf 1125974681820774408) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832853149) (lf 891794094777614356) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 7748542328248197529636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379382255801213173892) (lf 3539273) (lf 9224416965435002257450) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 7895963155152276619294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 8707529812508821061644) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255266891) (lf 129749620047894) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059465) (lf 3277179) (lf 9076843034835289964626) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 9298239972726016966702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 8707754992490189996044) (lf 7718215763) (lf 7718215763)) (node (lf 138555110105268) (lf 1098993765584617494) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 85837127663781805736230924) (lf 6420169578360718196752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 16375881844) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 6125057700878335901710) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663447738) (lf 945866977925742618) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 101716168335525) (lf 8855364980474223640600) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 7305649318299359805448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967070935) (lf 1062930883167862804) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 7231889380094826070054) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1207006484530167821) (lf 3359063) (lf 8707809066472044118084) (lf 1207006484530167821)) (node (lf 855780697969082534) (lf 7896161313535881281566) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8707854109071898083468) (lf 1098955282677153804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 1125990074983677974) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 900827137522073616) (lf 134156257230956) (lf 1220629)) (node (lf 3825655861) (lf 9298086864632337252424) (lf 3825655861) (lf 3825655861)) (node (lf 46734814781461) (lf 9224317869750525509644) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672215) (lf 1126034055449444374) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 7822239221555506102288) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 7231763262812585050120) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 9002893891570336563214) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139104664527037) (lf 1126029657402867738) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8560118005452542083208) (lf 9297870667660967264284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 8707628889501600137224) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 8560036929110215540756) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 9224254833649393369126) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 10000375941) (lf 3309881) (lf 137450094542886) (lf 10000375941)) (node (lf 59926672416811) (lf 8855256896282189807644) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033081294923) (lf 115457848393736) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 108861583835156) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3211625) (lf 9002956972751445442630) (lf 25840603766799)) (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 90169349013516) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507057856721) (lf 1107978974740693014) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447000599) (lf 963877534855512118) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751533025091610) (lf 93467145748502) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134704470204565) (lf 8559955861018387841038) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 1098969576328445978) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 98967322140804) (lf 8855139800492854706200) (lf 98967322140804) (lf 98967322140804)) (node (lf 46734412161093) (lf 738665108095549448) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126020867820241098) (lf 9224434964440348983310) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056893) (lf 93469494558756) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 8707773023381373927466) (lf 40133852274697)) (node (lf 130304812884139) (lf 8855392004271011168284) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162635) (lf 7231763265011608305676) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 135249863294996) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842271574514024582) (lf 3178869) (lf 9076843030437243453514) (lf 7600842271574514024582)) (node (lf 12685058197) (lf 7896161321232462676012) (lf 12685058197) (lf 12685058197)) (node (lf 14027448465) (lf 8707628891700623392780) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 1107994367903711254) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 32437673631771) (lf 5756068777307456864272) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 13154656324) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 738668406630465550) (lf 122609976631495) (lf 122609976631495)) (node (lf 114248139087094465260372026) (lf 13153894426) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1035927981128999046) (lf 7379517368183718068248) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468220762757857351) (lf 882780298318921736) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 1062930883167830036) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 8707809048879858073636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399556) (lf 3293515) (lf 137450362978346) (lf 7379454317793767399556)) (node (lf 26941189316623) (lf 7822203200455068467230) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 9224038646573628030988) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726091) (lf 137447140966422) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 3441021) (lf 9224435001823744327762) (lf 114910844559497)) (node (lf 65424633159703) (lf 8855364996966898057270) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718264915) (lf 9224263826554996965388) (lf 7718264915) (lf 7718264915)) (node (lf 2023543) (lf 15570108438) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413179532) (lf 7895909104260166680592) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341883) (lf 630578716099051528) (lf 8523341883) (lf 8523341883)) (node (lf 5973385241) (lf 91268994875406) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 14093533210) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289447) (lf 9298122867041077215256) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 9224110701968642834440) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038159) (lf 1125981278890573844) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 8560054953404329705510) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112710479093899) (lf 3490139) (lf 9224317900536851087428) (lf 112710479093899)) (node (lf 855780147877691534) (lf 9372026940224896368670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232104534087) (lf 747674506507796492) (lf 52232104534087) (lf 52232104534087)) (node (lf 13429788191944845393964) (lf 909818389160312854) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5704491029) (lf 963877532842246168) (lf 137455463252086) (lf 5704491029)) (node (lf 3825639449) (lf 9298122893429356281928) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 129751768203276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775308983) (lf 882795691481792538) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319071) (lf 9298059812248247402512) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 78074452492296) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905995) (lf 108861181181966) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513899808129212) (lf 1108019656671526938) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 32438747504683) (lf 7600815248872875294748) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906183) (lf 7305793433487435923464) (lf 128107668906183) (lf 128107668906183)) (node (lf 1826977) (lf 7305676346494193844244) (lf 1826977) (lf 1826977)) (node (lf 3260711) (lf 7748542329347709157414) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13221666949) (lf 3506491) (lf 7305793452179133595690) (lf 13221666949)) (node (lf 59926403964941) (lf 7600959364060951412764) (lf 59926403964941) (lf 59926403964941)) (node (lf 1486246157188956235) (lf 127552476479496) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66528037642281) (lf 9076707892761608142868) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1215997190170869775) (lf 3195245) (lf 134153707094086) (lf 1215997190170869775)) (node (lf 12483739828) (lf 7896161319033439420456) (lf 12483739828) (lf 12483739828)) (node (lf 5436465225) (lf 7453232280287582666764) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597586640) (lf 945863679390810134) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 12819325099) (lf 2105366) (lf 12819325099) (lf 12819325099)) (node (lf 1761367) (lf 9224038647673139658766) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 891806189405683738) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1324087980348211239) (lf 6420178589958019465240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521466949) (lf 891787497707847688) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241869853) (lf 9076897040647423164430) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 107763145932836) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728962057) (lf 3211591) (lf 8707809052178392956970) (lf 1188989886728962057)) (node (lf 130304007577741) (lf 9371909845535072895004) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625469003) (lf 78074720927756) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465768) (lf 9224480003735157653524) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 26939175837705) (lf 3211639) (lf 135253487173706) (lf 26939175837705)) (node (lf 16443154581) (lf 7822347324439237607470) (lf 16443154581) (lf 16443154581)) (node (lf 16174948553) (lf 7305793435686459179020) (lf 16174948553) (lf 16174948553)) (node (lf 13724936103172250681428) (lf 1062960569982205974) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959676955) (lf 7379382255796850196496) (lf 3959676955) (lf 3959676955)) (node (lf 12685107373) (lf 14093533217) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176198) (lf 891790796242763790) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067163867) (lf 909835981346619418) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 31338833174565) (lf 8855256894083166552088) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167328839) (lf 1062924286098096136) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087631) (lf 1125981278890541076) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 127554355527716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476787339) (lf 3457359) (lf 7748524331441874059332) (lf 11476787339)) (node (lf 11142112670088899641358) (lf 7600878300367170224158) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306960629957) (lf 765688905285681164) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 891802890870751254) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 9076897078030818508882) (lf 7674638256168252850312)) (node (lf 11437512784544503480342) (lf 8855392018564662329398) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 117661972979906) (lf 9002920912068589207564) (lf 117661972979906) (lf 117661972979906)) (node (lf 69826975260727) (lf 15838576662) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8117414157133615890572) (lf 6198817656675055681552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228243487) (lf 8707493781512778776584) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 8560054940210190172174) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 1062977062656868378) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745223) (lf 8560036922513145774088) (lf 57730333745223) (lf 57730333745223)) (node (lf 14966972575) (lf 8560027921910960783380) (lf 14966972575) (lf 14966972575)) (node (lf 3522845) (lf 9076563787469136674854) (lf 3522845) (lf 3522845)))) (node (node (node (lf 95118293082253) (lf 3440993) (lf 129755526299716) (lf 95118293082253)) (node (lf 3288719377) (lf 9371729708147047514152) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720590862) (lf 1044912086343434252) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127393965) (lf 11140382742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339658901) (lf 878301993364799516) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639145) (lf 9298239990318203011150) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 135249326424076) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371723958) (lf 1062939679260966938) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1351717) (lf 9298086833846011674640) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 666607513386516488) (lf 1564861) (lf 1564861)) (node (lf 67626072629275) (lf 8560235084195285319694) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 7231871364596804927524) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1342130966965370923) (lf 9371702679952213475356) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 114912455598217) (lf 107761266884616) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445732885817342951584) (lf 93468420816916) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522857) (lf 9002920926362240368678) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p35747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1082939c269005606e2938d1eb077549be8f4839aa4db0b44150526b80be02da934c4ed0739499e1ec8398a307460c0d247c990f21f22932c52b077d498e38486e8a4c307140d148c3914e230a467c8a7119d497e014800ca4bb009c006525b83761fca92cc21b03f9495e21d9142a3a706243f3c60323a61f9a92ad0fd1065494e418839ea4a315fc89d510b8c9e15fc21047378e6e233688588cc911f223c301524fa296068a926d15f0349492e8a581a49127224c301488b9116180a924c4332281462e329918a80af0f641cd405580ae000402a524782e203ec17c8126a48b1e6c14286210d29490e14980dca483174c3c9453d8bb214f2207c1290219103620685fd081d48fe1a78776a37f12c48df523d897216ac2ff46938f361a4a91dc4c101b948e636585b30ee9057e0bc815ea46f0804544424f8526093a3b1c33b0ec548d62f083770f261e44919c60d232147fe00a91fea4570c0491552318aba175c25985fe888f0e5c25284468f9717b43e58164a45f00740cb522d87261424270522b8ac204ba914c025019a077c02852278ff6068a912c2690425488e00b922180b60032427c01702191f3e3e7882f109d487e45987cd910a1f3290ec0110019486e306860a829f169c0a792150ec948661c7801507e20eb290bc5a706761d940a6921591b61f7644287dca427183c20947e587e2014a3d9c7b30fc9484618a81fc90d7018400647d982e61f623eac8c70fa9209e413837c8f631ec443548158f662052408c8e1102147d603091f4829f0cec0a7487b8bda03043d788808f971f8443d47af8f5e1f2a907c8a90fc323843f051d9a3b221a2905c38d24154836031800ca417007c1d847d9824e1f640a748bf919622fa904c2d10dd5481e0e8819680e701cc006520580ba0032901d1dd073948068fd839aa3ff10141d651fd873e47ee8ee8186a22f017c88b51f9801e0032888d1110c0520163018311100947de3d187a10c22074c31f51038c06440c20e51f5805600328f9c39b23ba06123ecc7d911aa1f4a457c7af115d212e458884a8087010c00647ff8f661ffa8f8c1e5032947be00b800c80f301e400651ed877a47ae1ce91e9a24e20f28f3c287095e1a52469c8d511a5479688381fca3c7478c1cf47a58f4a1f9c0c451e3907647863f78188a3bf451c0d151dd8fda20e643c8838a3b7185c30551d9918e235a3ebc7b30fad475e16782a0a3ab17b444087af115e1a42418c6031062474e4648888a3a300f48aec7f10f6b23243da47fb8ff645741de51cf855606228e6c79d0bba17fa8e5c5af02b90f461c783d0a35717b48d584f6a39317b43bf91a710f5471e0bc834106ca0e2a8e2c4df0b21470e04d8099133d2a26144824e8bef0e3425985d123822a242ff84230ac60ec22fac5f50bee0e2a1d0c3a10b62119a8e0c5a90b560ec28dfc423092126c64d1809713612096412837ca20b180c88281faa37b04744dc4a8989662a242ff51bb884611aa8dcc1eb03e646de30881b8a36b0e341d751a9a3520df28d9c18b03e546c63ee83170f62207a544c3ed09212316330860a910f1ecc44347ad8f5a231253cca8906c229e28d7c7430b2946b60bc85b9010e05728d5c87d10cf235443348838f62220c2f651a99046469e47088dea34b108c2c851a38ad21c9a8d0c6550d0d467e19082e70549467632a8684a3370a441a2818b0491466631d86cca32f197430551958c22182a8c9c34505220e2a096c17b0259464632a860aa31f16dc3bc5177871a45da8c6c567230d462e20e9139a27207f28c4c2e7071504c60bd856b0261461e0bd813082d305dc1b48168a30b00c400647f38c061fcc0d047c78f8e21028bdc33b22f5460e05187f50f8f23043e351818722197c21847838f2a17143c1517f8cba45fa40cc8e1103145fe192821287930e3c1e4517d8f2a1e0a8bdc7970b4e0df40a7882511aa1f62414c79b0d260df445788b1105145e63cb879b0ce545de28384e0a2eb23044665173871a0fbc1e4486f91c221ba8b8c8a910bb238442e489d90022236464889c908b21e44224805911a1e9e3d38804a2df096c0ff516d834245ae0c39147a28a1fc2404c059228d1eae3d58808a2d320241cd87ab1075459e329842122cb44e40ff5163a25e0eea8b0c7ab0ff5457e3fd83bf22bb1eac42347c591961f128abc47922ad456e00e800ca2b3005488b51578c9644ee89d860290ab230442a47ef8f561fba8aac3910036114c1d8515380ba006c2298090a2a306248a7d1451001218e43c886290c3229c430514d87de18f28a5c6030fe71fcc465888aa293070c0c35147803600328a2c8c90fcd1ef646487bca287192c8a0c7a9083d440e8818854a27f031c012913d80b202c289dc89110ae1082894c43b083e44a41cd5139900e215e43c8856a26f10ec20f47a990ae180c3d48890a26b0164016800ca2671084898c3bf225f20fc429512d887644ae20f839f22532144893c8c91061449602c80c70161448e16b81a2a243089c88fc441223b051c037511b801e182488cc059222f0094006511580b20032597c43b073d2c7e58f80e9165d444e30183bf2223222c41fc8cb107d201640281fca21f180c88281fea21b2304402510b8f4e44264468602a20f180c882c805220723044465101834a43fe40190fd91961fca87dc6150dfd) (ReplayFast.packedGroup 6 0x1a3438486050dd21b94443835d0aee0854178881b03314a467a3852522122244886872b25221814443821f25a3202464152cf804210cc20b83b109ca136240dc6e50c561dec1e9874d075a1e8e1a487a28d1b0084445883f0d1a085410e819503a2206c384909f184e4a761f183bc8d1b4424448910d111622040fe86750cee1a34197861d1035221e0fe86770622221a948c0212521206e884910d111622fc37486e505a20d743c081b911c6095440d831703fd2d3630188571072185c5a680ed1e6e45e621d841d08e20f341e9928a969b185c884910d0c06215c44588bf11024b3c07692d11ee21c24374862705a24a740fd468d842e45e40fd81fd0cea19dc12a83530d1a0cbc0da81bb0c561c24385870d169a20b2968d2cf01da008439592d108660ec428b92d381ce3742968c02101da185c948d291042a0af40cc5291a212224410b910d111622fc0fd81fd04aa06e41688677065e4a42967c60310ae14a430b851f07a211c4210857b1ca14b2e0108215259606ec0ca52cd85a206ec0db52cb886619b41d683d30c511896010843307620eb427283d30c494b261f28bb8a58f03b479752c58e121b0a898c47922621072164d1c103a20b240da81b725870db41c552c187a60ef295fc31b05454af62bd9140a57712f406f52b98ada0432163c2c703314ade0758e4ca5670c440fe52a7839a06d27d4c0bb00d9397e953802b005e009c950888b111220fc8a292b3256a354c7d48e5f114d4ad610d92aaa5672ddc5d48c09256311e493252a7a5424a9c0758e68a55f0a9c36952a7911245148848891221a222c45f821b03fa07ec1888255255e4ac4953860525660b440d881bb03060a9c14f52b38dd61ba43bd874f030a1d5c30f8672a56314942948eb4a55f185c9534e5f8a4a14a472f46278dd20b440db81bb0c56189c1e9866d136326c41e652918dd61ba43ca83570e1a0c5c40c881b2522238c2f28780a55b10ec277839ea4131dec90452ab838e0612954c43b073e131c20f52a7836a06ec0c252a181d64a82952c1fd031222de18888b6904f0a0441352a387e20eaa950c0ed1c994a7e1e683d307354a6e0dc81b704aa06ec94d529d84aa06e294dc1fb2533453c0c247698ed21d4a94bc7ed100e491a94ac835112219da949c7ab248f06140fd9245837609540da5243871a0032920c38d0c1548fe3849235911622fc374521781da1a3e0758e42842f1a3c10b8674a387220c47451938eae1a2c338517b80420ec2335c21f088219da312c7090d7e19ac31249b188e2107246ac02103310ede1db88cb883a0f4c21983ac9193110420e48c7a2124434460c1fd06220a8c15391d291730bf417648b7854e0a8a458c2a3054e0622453c479077d228645785ec829f05c40a7479d8f3a48d244bc171242d22168e189b090f305c48bd48778aae491a207c011081d1f9600a87e4888f168422347638f2e1d8a417c30523251c3e3cc870e829b05c40a6477f8f2a1dfa3c0c7950f0103160ba80c4818305d406046958f361a52093c173024d048e0b98122824b05cc09247618f2e1d823b2c7970ec91d7e3cb875e8d231e6c34847df905e1f7a438c88510ed213644288709043221442647e3910a1f8a3e1c8210f851eee41087ba8f8321e43e047b990f21ee242fc8b110bd216e458885a901b22c44064869918e21a2409c8c71025206e46a881a912b229c45c4891918222823dfc8c10f7d220646588968f6f232c3db487f919222da43ec8c91129180e44886028bdb22042f6482b90fe17b240bc87d0bd90df6415837c85f7205c17d4809871a20220b1c16f02c5030e0ba80c282cb05bc0b25239895649128dfc5d1237d468e3ce92408f3f1e7c91c47a18f42468a91dc79f247d48de0be9242a45305f491d43af80420eba903c33f246d479e0099228a3971e6c8f351c18026481a8c7c38d238105e60bc91ca874312e41d047a38f3e463a070c17d01c1036e0be80da81b305f406c40df82fa037a0adc17902b50eb61c683ac81bb05f406e415982f205620abc17902ad05760bc815c885b0e44216416b82ee05aa352c7a30d491a8e3d186a28d431e8c350469f8f461a7a1d5c38d07550ec61c683b089bf0e4c26f44dd8726137293cc653083d0ea61c683a8879f0e3c1e743cb871e0f2a1e6c38f079913861c984e088530e442144431872210c2099c17b026504be0bd812e88570e44215442f872210ba3bcc79f0ef11ca63d087288f271e743c947278f421c9a392c7a10e491c8e3d0872282db05dc0b647918f3a1e423c7c79d0f1d1e363ce878c8f171e743c547778f3e1dda3bac79f0ee91dce3cf8772a457016c93c51ff871a47fa8d6c17b245546061a591ac91c3018c8c047fd918e1ff2443c7570ea520b61be85ed110e20b246fc21b24fd208e1be83171032208a2bbc77b0ae215dc3aa87810622237c0fe88e1043a4a46411837ca51f0df4417882ca51b00b41e8513380b2031c04644998386068a249c64f0a4a15e48994277893217cc249427184e20e0c13b528b88760e6a944c4e507394a1e12e92859152202e470880aa5070eec940c83f0fd149fe3f3818491132224301527d803e0032912c05f04d200ac05b511380be48923d4c7a9084215c488984e38726138a93dc015082149e632c82390421444e28f9112a4ef47a41de5275a25e)) (q (ReplayFast.packedGroup 6 0x3b479b80e707b637445e08b3f803a0aec0f281968fef230c3fb4887a732442488680ed01ce374415d83de90bf06540cb8345049d0876308821c8e170af49da46e59a7a0f6c5b44329842e0ca437286031072432c84a936320e11b9610b832927323d5c884910d07be0aec346c0e51c4d15ce16881a287bf00849da43dd88f210721dbcf470e164182194c3b70c0621141ee8329077a03ac75283d91dad0ca6301883922122154194906087bb180c41c910910aa1a341dbc2552732198c3958577242e096c97b80212212180c44588551122211443180ed117e3d1c7b08b290a4a0ef41ee83e307be0edc5e08471259e11dc8929279190615cc10f86e50c3a19d2386c3db17791c2e2bd9136887f14941de421784aa4e643318415042e183c10e843f16822d14802825b1b061c2c94f90708e170e3c01092fd25d20fbc242848d075e0eb497185f58b6211aa21fd399087e085a2bac4b5079910fe331843f0c1e4ec221fc38f082a008497e92e907de175c1d783ad0b6210de258846b10121252194c43b099a49e210ec1d30369085e12a92bd21964424301910d10aa224441c8217200a096c6c1821d20e24b94238928b07a60f941e68c170c0a44948e18ce8843b4af410b900504b6360c884889110aa443412a93990042087493c841d0ae211c419486052386221c89e8ce88653442442a841d08e216fc44588811686432c59f83b31eae0f342ba83d307e2305c0e2862b0c521c2c250885e843b11044048ce8842f4af45a190cb167e09549cc8617036a06e40dd81cd039e085c21d832920e1085e30b825503720b440da81bb111622fc4409109112221543959279083a085c2df8471079a0f441e9851f0c564824375870d043a0d848d4878086530084444887f11162204884910d168a2d0c59f8b41086610fc21b862525960ec41d690d903fa158c28883d307d60d4c2ff862b0c5216f4386870b050220b419482e70be94af61c7825527322d3490b825b275e181496893b3257a4424301910d10aa224441c9279083a470c2bd84711ec23cdc641912517824ede1f2928aa57b4af46a353b3888210ec6b693a5198d4b465a6939925ee4b449d953b583320a8c10a92b2a7670084884910d10aa22440769279083a470c2b884711906221c89ed13d224a032410a819503320c140f84b4da7322d3495053af84b64ebc9d8d29f10354ebe9cc92f725a24424445885501da43f4440841d1ec211c41e683d307e22f040e281a30c560b443848f71275b0af415052d1888203b496853ab9b1a18946cc53a990a2449c59753a7897a48da9d2c01922294e8e10f806ca7431d0436a539f83ca0fec320539d87a6147c1e7539b8c1e0f3297ac40525e94a7e21d929ea7334d149ca53978b661de29cace6901d23c029c9c0e91cb92e5e0718b968127024c001808ea723138426f8531265d4e3e017938d9d6a03a47a3538b9c2e038c75a538981c63a929c3cea5270b03a479b538389be13842988571083e108421d8471166e2ce41e683f3265d4e06636937f81c631429bec0591ad94dee2ec8792a6f31d4c3a7837123454dde69e937581d2349a9b9c7550e9a0d0c3bc53719e5e4dbe0748e9aa6db0d243bc536b86061c929b4c42126cf15c427053658a0213829b1c3d925154d860748e62919711e446547a78f4e1faa9afcf5326bb03a476448cb91960eea9a9c83926a54d6e21d9359a212180c42a883926af107c9aac57126a71384272839ea6a30fcc1fb932f09c6138429b85010bfd4d3e9868fb8a69b0fbc1d6529fa5ca180c2388839253d4d2e28184e0a69314141d853478a0e137c27083ab0a620fac99749b187a626c29a2c21b1163442488681fd062222248a288b0a68739d40718dea9163086c458515788f2455c98d83bea683147c271533f9cfe4cf60718df0a67703a4785533988424c6e28f931aa66f190431e9335861a1c92425c84b0bd94cce1b882a4a5534aa437553318bb2138a997c5850b1617fa996c55d09bd4cae1f7932980360eb2993c7530ef20dfc3c9532585ae1262991c5b309c14c8627f84e0a63f451497c531d8a0a137a98dc57109c54a46884860310aa20e494844cd899a0e7a98cc0eb1c814c5e893839aa62b12ec3515313896a1a8a313c02f0c2e1c243135311908a0ef2987c5fd0a8148264458603221222fc42b910d1122107c0fd81fd0cee15c412a83110eae06e49048750a61b03b4985c0eb1ca14c260eb81b4970f039c5c353078e4a18fa982c02f25d14c0e3e1883aa60300541f891b4a5ff0fac1e652fd8c1e0fbc1e6481990320c5a97dc0eb1d694be60e08184a5ef03ac69952f5802a46d2979c4b107594bc623583a8a5d3183c9745285a50a097a977c25b25db0b5c0d24163862e058c3f1881ea5d7096c0d2485f88fe217c2f652e987de0f3a973d11107794b9621d9102a5c7006c8da83ad0ab616c42ff52e18c8218f418692df8abe1c9296ec01100a54b6e1e984e523694b6610d92a4a5af442412d910d03f54b5618892a985a20a92948c39f099a107a8e1c21f0882221c2b8841e9cbf096c0fd46e58dd21b943ca835d23861e0240dc0eb1d491a3629292a920c115de72f92a1169a4424448910d0c06218c42b888b117e220441f872b004203b45948f47165a14941db847908ee351c967841f042e15c42b992911ee2) (q (ReplayFast.packedGroup 6 0x16469c439981da039c685421791a620920fbd3990732008400e801903ee186c10b84c50e56442430187bf10aa20e43138cc71c1e087c220911d0b7d15de0718c6c886f4e2470743df89ca4d9a1ccc1f70732183c30886052732085c33186d72212222c8868855112222fc8e18437110e0f7c88a86ea87bf4e6410b81f70732183c884910d0c0a215444891c30c2210dc59c81fd042a0f7c0cc44378c0621141c9870b0aed0e665a8939903ee085c36b8437110e4424301910d10aa20e40fe8215043e06641ef9115083e15c41cc82bd05761384271855b0a3a17bc2a24399a22a10742388393079a0f4c006938309ca0e649be8cc687bf4e640fb88870c36085c1c98663082a0f7c39d82bb001a2cdc02c8870886f2d440fb843727311c2e653800d22ae01646ab44378e1610dc15d911ea22b0e4c220843b198e44546b64b5196a24e64188913ca3ef34cc0718d1aa31303a4699513d8c4a447e072909b81d236e25a8d39903ee186c10b8393098a1cac21b91090b7e221c64191151a8d221e12d8886886f3c540e991f7043a06dc0ca8437032d2ce69cc81f70c36085c331841507be442430187bf10aa1cec59c821f088204f620f813d00dd2d2604d80c2967310541ef8b390866050c20f4b39908a0ec4283881f119621c44048b3781ca3142438c0e51a35207e0728e168e77180c422910910aa131439585bf1e8e320c46588091a8d16fe4488855221a087c220841d0b7e107a385c199042a47922dfc5bf03f619dc33a859d050212842c08693115e21d221bc36d068a0a2417e8b2b07150f7e1c992fd25d20fbc2eb83af075a13fc21b41f7842e4e6436b81f70c0a0f7c8848603221a2154448883923861c2c00c801300422d849db8cc68e1707dc36b9399042e0f7c884910d0c0a215444588bf0cc61cec0fe821503320a9c40f86eb883e15c4194870b0dd6138c89e832126f5207e444887f11162204884910d08764b2c337870b168a420a39dc1f72732085c884910d0c0a222c45f866306221bae36b870b05460a9442f82d126f21dec39d93410dd50f7e30283df003233cc884910d10aa22448e143df8c0a0f7c30283932212180c8868855112221148e18cf3001a01646c6916f22ae401c30b909a87bf0c443319109221a0ca438582a3054a217c9bc837116921de20fbc3df03ed189615d82a287bf442442a843b083e180c41c9355042d07de884889110aa44343df8217098a4e6439581f7003200740108e0f198e087c220866b00de07ec0fe841d083e0cbc2d3814706a616fc40f41f7a212443410b8393273207dc0ff81fd04aa085410f83df166e2ce46639209001a3fa402c825b1ad90f7e12a83df111221fc44588bf2212215410b93990cc618940cc841f054e15c45a881b9053a21c25a8c4e109ca1414962901319fa096c4048d9883ef0f7c444887f111622fc884910d042e4e6418881f70e160a8c1529083054e0b4438486e90d862d3e28f8b4b89ca137a0fbc6252212215420f857127320c4444588bf221a085c33181f703f608540cc887189c2138c27f85050a3e4db43a8877b255107de8848855083a107c2df8891042e131439581f706a619dc2ce832f0286207e18b858110e2207a312c3df111221fc44588812212443410b9399086611049658625076207ec282825519fa2d445a792091012404c12d93aa87bf4e641ef800300320084679907b043e110488492e50f7e443423893a303f602e404d8255016236321efc21707be4d6c83d4b498bde1e4a1efc3df220e4e645a48b4b03f607fc10a8311032a066418282a52312221c80343dfa7322d245a58255221244341ef81fd042a087c0ca819919e60c144048d8d04b6401c92d81b887bf0954884910d0f7e4e645a48b4b042e0e4c18881f71ec20f7c15282bb001a0abc715925b200e096c6c68059223e33ca92dd189036948260da81b9039e46260e69188a3531394362518986524622666c3db199944f63a6939709c144de23883be96d33c2c5a6c0e91ce5189e21d9356876f05ac05b4217a732085c1db862721962da48029109221a07ec92d8b4ca20b0d14144838a96d3074c8828b4d842a087c0ca801919d1189e1db82172732442488681fb042a087c67480190c4e401492d81948c4f4e641db8217221244340fd821f19d2006410a86031072189c83893b7182e2cf60e881948c4f087c67480190c06211488488550c4e425446588091b05189e884885511162204965841d08e2087c6748019042a066445f861707a2147c31382bd21b1217e3aa874f0b5a4db21dbc21716d24e641db885f0032007459e821f22092cf60738c5090bf217c0e992169677038c73f457796762cf47fa861103a608740ca8197036e0a241a282fd25850ede33192170aee2d348848855076e4a84301883926c6198c2bb881aa24b1c2431550618ae249e25b4d1091116443487e81ff25aa06925a2c7090d81221e92d885f832a08548824329856a4afa10bd3990cc607d412a8217065208744439095200a096c6c18b4520e2180c41c928b07a60f6c60b801303ca0144063885e968b4e640108887042e0ca412a821d200a425433186031116211487e88bf1d9a14ac16b83bd0dd2068c1e9870703760eb4322819509762d0e14a86a2968300143054887a7320ca410b92fb0a4a221c3018845077a) (ReplayFast.packedGroup 6 0xaec91740b38166001c05a54db87f600a41e654d9809a014c2609236a9af0a84128c33d05490936126838704a1535617e819690570a1c25786928a8f0e3c1c884b5091d150e2a385f10a8512a625485a11055534e17f828b034e07c2a29c5e102d905a6a2981690549514e1b7945302da175427154d18c0a533e0dc81b705420a941b3828b060a0ae41c554cd8ac6156c1e754cb8c2e00bc2cb85950ba214dc1e854c98bde17ec24a4241848608f41c5423b847609041c546fb86e2176437d8792a98f50841e8479f86921e7aa62c6570c15530e41c8898a9830184244842ca97f51fc2ba86a4a97b185c017943d07a2157420954bb851e5104a3f943ca973184432054b78c2a182aa5ac55f0e4552ce3da803ca96310bca57c4b7295b174424b54ab80321164122808ca953074400980270c2208740cb8b3d294f06dc1b682fd163d52963b987790bde16b43c98754a94716b43bb54a186e21e420c6c001031a06d2a4fc20f00060652a4ec7770da9523e10182610402523aa4dc211042608bc11482670715080e0e98003000e0654101821ca8eb18440e98309060651d40cb548f83a6083c10894770326099c17e948ea9331834a03541b8b6e506aa4bc28d015603723c7c5d30e921e3aa4ac65f06ea0dac9e754938ad215941d754918cbe0db41b293cea8cf0dd4a33541ba8361ddc1a18210a913197ca3888e1079a0f44a2cc5cf28b1520e1198686a78f006411893c7290652240cc548f867a0e2aa45c255041d521e00380010422083c0ca8199290e0cf4a455489867a5222a46c65f27a2083ca45c36729130a2c1c5415f8b72057aa43c199060a0652a42c3e50735520e1188019278e0c140cc548189c613842ad8544a87b00bca1e547f897e1a92a3ec01303a251e2a3dc5b10bfd51e60ca8345032d51de0e98611032a51d600081b6a8e700bc1e854398cb208bc1c3837f041a0844001805f0332065413a834903a650e2a38c063085911b6258849488d311b42fd8468a8df157c394546d8bba1e42a35c7bb107551a61ed839aa8cf17743c95465804e07640d84b398c2e2ce2a31c121007d50fea1f862aa8c3163c271545f84260cfc107545d83ba4b0aa2cc55d24794f9630b802f036a5164109408f847248ac04793e50682005c0ad545b80c6197c30b802f279e06d4a2cc20f06ca515e17f9450a8ab084ca28820ea8a70dbc2ed816ca7a3197c9e8545185220cfc1c5544f89e60e72a26c1d30c22190aa24c02b289105ee0be817b004e004c0e8804ca89705f40bb944984d202b2a23c433073d4c7e98f87f0a88b1a0c34283490b6e1dd2a21d441096a1a9424782770536177c0565441896a0a3c352543f908a2262a1ec617079950ee30294398d0e50de341943589761a92a19c55b2863175c2ff542f8b1e10ba20ec43b083950b61b4942b8baa05aa9efc34b02b5036e07080db051a4f7aa14c6f726d5509e2af8726a787156c9e154258a8214240975423868a0cfc1515421816a507e2ed836f02d5507632681faa5171144945541b869a19fc3bb41338ada0c3c0995419853603829dac1c50c564ed40d1541785720a7aa0ac56d025d504e33d86a2a823054400b8106a81f181c31f540d8b1e1382994c4612651502e02d820f06ce0842a04c5ab0b621382882c5f902a6140c0878109060e461a58fcb1f22094d1e58f9346a6a32c7c9a842c9963e0b229c8cb1f27214cbe58f932ea47b2c7c91e5231963e48c22fbcb1f0bed20be58f882ea38f2c7c8e345ff963e17fa1c5cb1f0715501e352869f051e5016116820ea8072c7c10781b5037208b417f838aa80310cc238842ca7ff197c30551e18f4e062245ec6c523c222f23d2c2a70f4947ee8fd839ca7fb11c41dd53fb83a206da9fcc45323fd4fde2448430a39317341b191c893cb27ac08989949327279408a89928fb71ebc3ed52cd910222fc31592cd0dd14fd60108194a7e711c489d53f1862a07fa9f7ca4f152e02644b353ed8d5a180a9f5c15b01254fa62ca84e0a7cf15fc18a9166a7cb016c0465133801e44ca9f1d145030d4f8621e9102a7bf017c10753dd805e06da9edc39f086602429ecc39709b14f5e3108184a7ab224433a53d38382489a9e8c06304214f3e0318212a79b0174229842ca2c711e48b153cb8a0e137a9e4c02f079d4f1e118801903294f1600f83ac967b004c59e53c389b615029e0c87f111145968b2841ca77f070c0d053bd8556061a9ddc219239d4ee68a381a0a76b458444d53b383124ec616893af854e0a829d5c02923f14e7632c860aa72f011c05752638d4e498a9c4c6ab09da13629c1c029079d4df6014921ca6f7196411c805b041d4a6694c81fc831f063c151536d91a6205a9b3c83107391b9e9ce862a810b1b9c461888e80f3021403c5363a3be06129abc88b110218aa971c16b016915ce15090fd0ae5458e8b1841ca5a300ac40448e7915e239a967c1d125854b2e32b805d08b210b2961c027036949fe10c927ea57b1fbc0c2526f87b249ba954d1e9077549be93783baa517195c216525b86061c9a904c0070006037406d829700a505660ac815d068e04328e1c34102b9455e2d48594a27b00841d651158c0a0fdc1e7855f0c792d4614786a2967300bc0dc48878ac6156c1e448259122442239dc28d01c11c2e38386e88dd71f0c42c45bf98ee)))) (q (q (ReplayFast.packedGroup 6 0x1462af2c089011a16e40ad446388c617faaf1c5d122ad57861e984712879577e1e9851f279157762cc862896e7070c0e08b72abb7035424a52bb886210b42e785ab0b25024604492bb012101c600380170ac215740848071009d57661848728abaf0c1c694c561230d344e68980e31a515756418955ea3f7071c8fd559787b2565a69acd3501c6347aae9c55b0a39574621685d10b25573e17581b2ab9b06ec0c355cb8bf6125aae4c3250421571e1c48274ab8b1d6439a55c3831219dc44887eaab8303a469a5509859e0c94a8455bf86da2c7a1ccc3992b7b34540718d2cab7703540464153802e118c0a98090846b005c0a88235011156e63c9874cab6f0d941c54457889a115aadac4870a6e484aad9c3db077956c61b28367167156be1a0815aab5b1d0c1a18774ab5715fc8a054318862548ca1855a386ce06e2172c38b05ca568aad4c5ef0be21472ad3c5fb0bfa1472ad2c027036d568e0ec81b6ab431dd4344466f8c9219baacfc28d01bd567626f84e30b521472acdc53107ee4f22accc3750f21091e123823f0715565e1ed8b72ab2b15ec20f52ad8c9620c49565593861a1ca2ac8c2eb0541563e699958d81d2351a2eec4312a46177424b54a1a9421c0aac5c3db07394bde97b8d82ab1316a42d8842eab0f070c3fb55858252014aac1c5650e45560632984208fef0b5c0d187f724c555fe2c48544a4ab4954217480b87b20ef212ec80b04b955f61ce91e9087d55ee1ed91eca9170c941515433842a522aa17c5cf0a894ace2c7942f24ab50cc21848bd8aca137a41bc02907f60f3a35dc1870d7618aa334d2550739189e32586268ccf4acc15146658cde19941cf883b106e1fbc44a8667031119963348665117919be447889324a622543f786c50cde0622abcc64b0876494aabbc3d926cd55d60e183d923f5496610d915124b155ce1ed81c123f5115e22b85feaae3095421981a524aa0e7aab7cd2901d234faab6d459086104c68c381310ac20f228c6c107231a043aab5c2e3054155a60758d34a8071964a0152cd8d4e4b32093c557024d22863cd88a0a3ab05d48ea54258ac250928e4c16f239107de32581f6a5cb192c97242c9804e0b22a9cc05d2a7112a60ba84a8a98f00b4a63548f840e523aa46c0632919023e02d808ea78f0d9c9e353e5a7ca2ce2882c01722092d163538b44a58b1a9c9625347803e4d1aab3c64b273119ae325866a829f0cec0a75555896255522ccc2870b31535617f94d4a9ff1144a7f54998c0a526206dc51101b51076325841ca8b7516c59c48978f2e225aaa5c6592a951a462578690aa7f1834a9f553d8c1a54f2a73c5a729cd54a60159528aa4b195ca9241ef803e145c8da41ed83de0e240f655038802540aa43c233290d53ce03094f2aa0f0174a8354ab80ba52aaab2c301025d4f0e2e793c2a8270a24a09542f8cb650baa25c05f2895558e10f941ca893017ca24539f8c1e4e7a3f2c0290fc91d8e2d38762aab7197caad486786d6219a043c34b010d549e2b2952682ef01840bb54738c2e51ca2a3c5dd0a8d536e30794daa8a70ddca2953c98c2e4f22a54c17b2951524e1c69492a853157ca14541989865062a0ac30f28291e3e1b5878ea79f197c9e7523b8b7648eaab0c39127fd534e32c8233032606640018013041e534c150555f87ca0e72aaec30b025d556e031842eaab316cc3bb51db871e476aaabd4df0541555625983acaaa70c64a874599895e030490f86908b2f16642f78596aaa314ac1de554f8b5a1dd2317c2990c5e545aaa6c019048a06528e5c2810d25219e3a484f78ba61e42093c0fb024e13dc3e9c8670fa51d962d387648b3b16743af48a1895e22848e5554b84660832aa4c88910fe1b12aa3c05d085d4b3638492ccaa8b14ec2714691850e1a428eac287095e4752aa1c65700ba116421755418a0a1382a9fc7110c7954f6388863eaa7715e48a054eb8c9253aa378c6f10f2554e6229801b279a10bca6085f707591da62d58768aa6f16bc0ad53df8b5e4f7aa9ac413097e12e4344553386320a8aa98c219030954be2e7853eaa5b0f64973552b82e205d4035552984d206d2a38c65f28e1021e043815eaa4f0c2436487288a230a4c070450b8a1614442ff552588a210ba92cc64d24b147861e784b307a1180630091e08ccf199c36251eba3d60ee2a91c42f096210c2a90c6550ece1d4aa8fc7750686547615a82a2aa37087c2209138aa3322043f45517896a1a929c1c3f127055456272810eaa270af436a55118026445aa87c26b04c60e2aa86c6cd06121b52a85c2a32a130bf4152550788a610aa909c5f10be60f4490983caa90f1964a4355058cb64dcaa2bc3650332515c0cb543389625024271943309c110661cd84190775540e27c91b4875f0e341d7550186420ba41525119801e4462a7fd28b0ba210baa7ec60d248153ee13580c7071604a402654f98c1e0fbc32054f7844e0612a7ac2bd032d05f61e981bb0c8505de0be817729e700b424480aea9e31d6435484f329df0aac36253b983824ee497c5147a28e0612a76c7110d9d53ae3ac86a9104b209433b5139a4f2194c89c54e98846024aa73c33b0ec1539610a8188a9c7449c8a2839d01fa061aa70c301036d525e25b9496a9bf0c1417e81b6a9bb13cca61c3e50e120e74a61862aa45f00641228198816b) (ReplayFast.packedGroup 6 0x8a62da815a831b08a4a4f860503195bf614d80dca93f08a4130949eadf7000415e82a12df3515c15154e38f6a0704a71803eadef137c0009458adeb0db4147838aa827074c0cb81930002504c10e56f383a61844a3b941303655bc636a86cd0ad20c2439356ef8d0a1a04b76c34d2dd716cc3ba52558c0a4952a18c55b28615ba62d4855b0b9e17faa2cd45923695b9e95c86d2adcb10f420f56e3897e1a02b70d523239a10c2b6fc2fd06061b3aa2cc3b128b21382b6ec5d309c55b6e2e885feadb3175c24a547ba36a0eb42ad947a8aeb0fcc2ba863ca867114c1d6415f84b64012081c1c125f250cc0d040838106040c0af53d387b64f4a172c61505c945f6259917c80e3156c03841278b4a049a450c175114147563cd91d4a3931e548e454978c2e525a85dd633217559461c8965082f7009c0bd566d8c1e59b29fdc61527f54ace32d92b2829f1e5c0a752118ca24842878c64d21e108be00e822eadaf0e4c8cb56338c9658ca29ac6130a6908d602d8234a7e319449f855c98cba5722b6ac4a1239553fe32b94fe906f183c41b56d3801e031c0128050a9f7003ca7d56d1872200b4435520d8722483289ac38f22695b3e02295fca89719548ed53e5805e512c02f93e4ad9b17c42c856cb8ece1d32b64c46f08555b1e0e19362ad8b0fec32156c3897e2d0a0c6c193031a0652ad2c61103ba56929bec38f26f9525e0179496ad83461c2fc815cad7f07940098196ad7b017c108562d800a0024a53417780c212240168176a92f536c1fd81dd0022525a8fac39123e94a36244928ca91300b4a4451a180c258b2575c767234104de5758a33026e29bab3cc65b2cf1582e1ec9605108a20e4b0555cd854e5732b5dc3d90386489ab5cc6e907a65ade3838642ad6712ecb5956b58c865ace14c86a2ad63195c90d54a78c22529ab57c7110d99571632495c4ad5b195c35156058fda1fe4b0255618c1a5582849d0a30ca240ba2bece890ca23ae22bdc57d0af6424ab55d1612c095aa63b38680ad4f193c7ba568f8cb25a3ab52c4330d0d525e0da949700a1037e25b829701bd5a8e2ec878aad431944775569f8ece54843a7943b2d3b0e0c8d1569b8ca63a4ab4cc4c108255a5e329864f1d3159e63b396789fef194c7fb569584b6360ab49c653208159e636a86cf2b1259e2b48c4e52c9d5a3e11c84590d09597e3b3965f2a415a361fc83caad171d9c36a56898376068ab43c1d303295a16820865121b940ceb4290330c9e4112b42c6510ca642c2878c65121e15a0e85d864f21e15a063278e1cacff10f410c9138ac0f0a9cb0386d2acfb3bac3278ec0acf7194c76056798aca1462b3bd25b0da559d67bd86af2c9559ceb2686af1de159c618a916eacdf17643c851798c9620ec42c9178acdb0fdc38d863c82ef0f340bb83d0acd71d5c39a546da8da1bf2b07c2a72c1d59a64468672aadb057408552cf8e0e4aba163c65b086108be11782c6a2fb17ec2f984b90b2610aa0bdc17b259d1ece8be81650f6623aaaafc7110da505de0bb84892ada5302a35c3e5038a557ca35946284631d5c36a419984620662426c84d101d599e38886fcaccb197410956638afe107aa3ec3f30d4542be85886ad215d4b3ea3e92cf03a22cf40db819705120db4a6f838aa94f08740e98197294e0652b30d4df163d597e3a6965d86d61e4ab2dc5b708dd4f9613493e4acb31b5436696578612509ab2ad58909b9594e1e983caaca3196c305564f854e1b52b26ced10d5a3b4ab25cf5b0d5a3d72164cb3d259e0a24164512d8c9644b2b24c2ab2589491e3269246a7af111411393d683ef1a9c0fb564787a64a22231c45d08c558ee3299297ac764a5ab22c21b03f54ea69d4841cac8710ec3259634ac830f94a31562f8c9658bab1fc5ff265e140426e563d8c963ff2b1dc43b2c6958e606395e490db14ec1e847df8fbe21b2246c48d090a17fab1bc7ed2c6b20e442b89b193620e6ab19c65320a10b9613082e4ac0b070cb0252478436491a172c26705c958c69ea839eac5f193481c45358a6a0fe41e7562d82ee58b2a44c48902ee52220aac155021551b6381837128d958b6a608489287a55b4a3946eb88824484375841eac570c0c394562986d205aa93ac47924ea229ab13c7c10fd94ff69fe913eac4b087cb095303a60601bab11d1452c3558862ef816aac3f1114113806eac3b070ca9851478386451c9df561b844e473ab08d6111111233646695c4ac2b13bcb0a47d78fae2372b0cc1cb0ffe22d2b0bc44500ad58562768e00ac2719340fe5611a24e015a337c4f305561aa433752a987b64aa2b07c7572b85583610d8600a52f086c94b560b8776500402b560989f61372b03c7070c55580eb01907eac0b0614a1993beac071934813560183720bfc0da53fb85d64feaaffc0c701114aa6954946897a30f645e855fd836a06e417f81f2abf73f143248fc8abf3070c9de46bb838e1aeaafbc3db077557d61f281c723e54f5e3019109111220e4448914527ae0e6aaf9c3db289d57c61ec91eaaabb557402855ef8bde17ec247412d825a0132af6d145239d4f569ea8834abd70f6c93855e98c92434aa52c1c702420f94aaf946b007d4f5e9eb86748cdb0bac381437386e605aa314d4a526f115ae1ec9145224e21f40c280570cda18a2096c12d025e15ac02855e78ab6)) (q (ReplayFast.packedGroup 6 0x2f641ec8bda97a3070c5c14bcf979e2f445e64b9f9d363ac41f28b9eafcf07045be57e58a4e3a5a996c5632659480e9018188a42b48540a657e38622584abf0c0ed1b895f7e1be87dd02995f767b5821b1e5131e663c822704323c9263ccc81043631e2bedc03901895f66340829504915f5e14380c2afab007c2839458a427174490957d38c2e51cc8f085d10bfd4bce2e885a909f212342ff85f725e55f4610c81888bb717542ed84e28b7719743c841d983aa07641c5415b8b760d3c0ad57cf8bb21512be6c4b12f970ff41d657c98bae0eb4258947aabc7137caf184e2af8f1414a2c57c587264642039c029071e003c8f881e500e65f0e1fd802900a159d600e9456ac9759d4358964aaf830e1418285b490871aac453883d108620fc893886111160e7c20d9388af7f196c0bb5459a8b2137a8afd15f034156c615282a12b625be619e838a963b2c74b7c56fb963a5beaa67cb1d299d516658e9458acc32c74b30547b963a51ea286cb1d0a195d0e58e9742adeb2c74b7a5431963a50c2b70cb1d2dc15bde58e96f6a4ab2c7492a5713963a5c4aadfcb1d2b7d5c7658e971cadd32c74b745721963a5c82adbcb1d2b6d58b658e962c88c72c7423154a7963a529a164cb1d05910b9658e82e4ac7f2c74b1f448d963a1232959cb1d2565115e58e8456848f2c74123450b963a142aa9ccb1d2a71554e58e955284772c7411d549b963a526a120cb1d0481521e58e9486aa1f2c74a8754fb963a53eaa2bcb1d28ad534658e94d0a91f2c74a475455963a5152a46cb1d2919514658e9450a78f2c749e3545b963a516aa01cb1d28052c7e58e8b1ea68f2c749a35351963a4d429c8cb1d27214cbe58e932ea47b2c7491e5231963a48c22fbcb1d0bed473658e91cc905f2c7441745ff963a17fa1c5cb1d07155ef60748e5aaf7713b489557b788925edcbdcc00308595ede1f5844907595ed658e845107620ea400183ef07da0faca7f95250bfe16b43408687052a51fa288c0810a2119f601081952e2e44f48da867d0c82191430685650d920c2439257b3847a0a640ca57b180c253fab6dcb1d0c2616a428c853b23c25b6c1e8573381ba48dcb9951738c1e45cabd7c9e514295eb6228928b00060eb2bd5c6490c0558be00a886aa17758bc85d57a98c1e4902bd3c22725555e96003804eaf47114432b8680ab8b1aa4ae251f1802647c28b2c509057e1b528a8c65322c91e9e10c87a72a61397e21e92789657454472f4b1d963a03a459557a180224972bcfc4e522555e7632b8686af370c44300406b826a01aa464c64b11915e6619282a4af2f192cb41579583825e4e8e881a2af2307040c347fb8ff60692bc7c7f903455e3610c96c6af1729f454d809d14a15dc6bb8916eaf130864300578790a6216487e97858f565e0e97592d522dd067e12d819eaf03441c90842058cba08149bc577f88a20eb21d3c3a709c15df63089240aef707040d0577987de46d28a1c6a722112b46353914294d329a4568811514b929a608b811314d106ce0e9861103655dde32981faaeeb10cc89c57739cbe5dc687f92eaaedf096c8a3576d8076250a435c39110d55dae12d81a08a2703a4b4d450d8a1a144c2ff486b804a21aabb4c36b064d5d9e2d8851aaecb0abc15057638bf61042bb0c5d70a81524ea498726a573159495c575f83560a82baec5170da55d6e30a8702aeb30af4369575787b247b2baac43d22555c161b49704aea71584097425185d60944ac855cf8c2a573aba8c4e309c2156c2eb8544a6471854175974a8ef3173c27047738ee61de42c29322ae9f1514ace574d80c202daa37d4272b22549c15e946f09bd509e393942711795d2e0db828b03715d260ea826525855d1e3b994a326ca1dda998c343064d468e3c991a32661576618382a08ac315842b384de8203159c08050fba1f65c1c2af95d8ae8b0a5c070418b83161b52ba1c55b0b6617fa473c655262517961b382a487cf0d243ba437b876a0f9a1bcc5eb06f60de42f2869311ce1e02ba0c34505455cfe145804cae7b1814340573b872218241c686830d0e16e425d8466ae7312f423357378526092240cc81911a15cd61b282ecae670a3410756fd89865bf2b7cc2bd2df15cc630b817aae5f1c241f293b49a530c0469455c98602461aadbc2fd2b6d533e3038009299d4a9e13292a6ab7f0bf4ae495bf22fd5cb63b386552a421d3c2e985a90b215cae171972985620a82b93c2a105460bfc8e357258f7220e401f839d023e5c8e272810ca4c3142427084df2abe173cb738544a2bb49840e2915d2c8116d6083810d0b6a0572b90c241240d5c7e307860aa9bb13cca3541e3838a537205ac4df167e007405a82bb021a078c694571d8b52174c2ff516d838245b2080c101025d5c6e173816a8d3f12d424793e50c2e1964a9486a303ae1a7ab8cc65f00c60c7c1338212ae2f00840cb57159ff63f8c2228c9eae27018c32f949aae230b9c0d85431ab1250c25a8c4b516a1520e32c9482ae1f16ac2118594ae1b018c32f820eae1716ac2ca5709857a064a129c2530b2d0636130818cae0f0bac30a870491730a9445c82a284a7164c2d5947080ff0a4c03f8252ae0b0dbc152418d839a0632b10c0ad2c4202c2b81c2530cb2084ab80c02b03615bfe26186a48bc317840b5549f8b760572475c81511d5) (q (ReplayFast.packedGroup 6 0x193cbff559f896e567aa33c2bf0541515e15f945385460a8418882d12ee14e3e329864b17dd4c8e15d92b98546458ea2b82a0a1f31aa4bd550e18b9e165286fc4592f3941ce95c87228f1b192c8b1473d85d65d6a336c4bd0d0917761c5823b03c307840ca41f185da07341c541ad87060b9c0f841a98322438435690de83231ac435790f8831f063c84586b120e5063e35486ab20ed04de09b831106ea0954bb2818f10ce064430286150c2e06a40c981950f1a519c8d1970905766004001873d064a0a3c13284310d0606b4c3a4191831e0dd4bb281910f2259bc3c685f105d619b4a3b93ad0e51064609b8867031e0dd4c3887470e7a0a2c132938f0bba4c8c0db9467309610c400181908bbb001c01785dca71f514c9c79453026e0dd4c38818f0e8e1cf41459323036e1e4ca3391a3309617640c89473003a61d2a29c137064a0dd4c38828f031e1d1c39e868305165c24132831104aa06b48a8c3930c1507de76b80e31c5506b60d681f71a8e3d447b491511e4d07de0fb80ed208242b4869915188f210ec8a841f781da360a0d6d3f52c06409c9fa907127ea443c3559082826f0dd4bb2818f05460aec15a82bd07160a2c0c6826527ea0a9417581af035a1e4c3c694672346514c2ec95a92ca251cc09b81f730fb371cc3dc0e31c8d07de07480ed1d3d04de0ca801930ea055c0fb8f27026e61e60748e8c83ef0654002919130f203a40768ed11d763b2c0fb8eceb0f34b4c7a7cf5b1eb23d540fb8f4eb0eb61d407497e581da3abab0ac0eb1c8904deb0a81370a4a5f92c3bc0ed0d1961d6724987381c637220c7c3752eca0a241c582410476481c58f818f053e069ca3c587186360c941c5826f2ecb0b84bb2407583ba01d29fbc06127ed61be000986d8c2614ecc35c4e309be0f461e891e10ba216a4a6685feb0d30bcc08b8122a3b31d848ec84f4a80b1964a0255b7867a56dac33c5d1096217fac32c5690e4951f6307864328fa18fabbcc5d728f558b600a883725ea4864a6d855b0b62175cbe685fea5e70fbc307853b079e0f24000977925e6138a8cad62d2329618e1c7971eb03b017495956678c1a599aa31c3e328c501d630892c3004e0e34202801523fe014425e925d014a01d4c0e586184ca06c2600d7530ace5594aec4bfd97fa3004c2fc6a72acd61763538602b0b7111410f8676b0b311e41dd48cd8c921aa44665857864a5a3e1519491054951069bd968f28824b2ac2ad2e925fa0fbcc23c5d7308d614e27084df0b0614cc2ff47a186061bd43d058518daa007c1519825b04a043a3d0c6310f41613e2229468ab3f02acacf5555aa864b2c2e8845900365dfcaaa83b10ac6463c2ff53578d4e1c249ab584d84325ddaa48c2fd279e4f44a488b1eb0970a749bc55ab8c9e56aac13d8270341612630b93dca5070f8c94192aab08f007c1d691b509621432c22c0610859610e34286870ede608a79fcf3f00ba31f2964c3db177d1c3696483d90e194b269648f42a3d356cc8f49468b0831114929583f80c64acac1ec58f22ed477e8ef818680830104044583b888a089cae1512d89c6137c2b884e5225960dec168ed6a3f760dc3014fa587ca47ec7d247a988f21ea2c1cd5190c5560ae41c982ab06f211441c83bd306b147c5a5839cb067193410f91e4a6a744e40fe857126a6201abcfc4df0ae25e7a966c51f259948061ed81c1240160c6325843b2c21458e21d9162abd357a486e582f87ca071c9005401908a20e41dd940107351b0e9e086c2b05b0f6493b8056b057215c313415982b20422c14c60307c64c42c13c09b007955b6427956ca37f174400091bf075612cc24884df0b0648c2a18c4e3286213821bbc3770bc126ae2e289aab04b0d0ca4f582385320bfc1c54637853218dc35257f585e2067416e42e5804e0b92b6ac55d07825fd2b0cd23900721884b0c520f864e0d9415047b38b9a02743d95171adaa02741af920e88ff1284b6a917108fd4cce19093330ea960861ad85cb02c9607e1bf838704e5607614680dcb03710ac00183b0861b5de48a694f900020c3496f92e8a4f70ec493d83a8b03315742ff581786ca5142c0ac34307155f5e15083650545487e415921f2fad604e3f4883f114d2c7658e93acb023142426f476586761d92c07c5c9093e220a9b6c1710b4e4db43b14639853218e28d5c553072e46aa31ac6350f41603620091b48c7318e4a3f580b98f231d477a821f1dfd602608982f302491f2e2e587cab00f0c3c2b69186a26712f42884a85801e0164899834b011529262b6830f0e4926ae371877e933b267452489ad023a26aa524c113022a2a124ceca4f133a045c5245805a5be0c3c08348278f36209abebc4af2fad333e10d8219199d46ee25891bab00714e42714d559ee6394416b8f1482bf35540af8fd4b0030cf41b3838aaa771ac4a9d57ff8d6215e489d57fda6163d5a8dbc2e1236d5986010802f0c2e06d49ee9717032a0db4b3055d7abae0422b91c001030e0e741539722aff74a2ca9285f72efd5fe627c85feafef1814970466b843e19ac397c72f03f94eae30493aaafeb12cc20857f38002001c21685f7085d10fe3579111087d5fc60d290ff2eed5bde28296f6afdf12dcba257ed896617fabf5c3890d49483e9078164afd3401c0e38f889d63136c36a4ddf9bb207146ef4bdb8386) (ReplayFast.packedGroup 6 0x114414c829b00aa03ac07389b6937b039472349b79b4e36d46d6982f16f926ce5c98e111c5a60bc6f149abad3e0cda3c7caeb0caa1d9c34184bb0d9a5a2c4d585ab0f1d26b65d68e6d1db660bc75449ab95d619543b3868309760c24a90833d06d60e2c34c899f31b2597a034c65500d2182a4cfc5f11f4d1e3e2e985ff0e361c4c3c749919cc639e47578e9f24022e8a3c7d69d0d4901a632a87670d061b3431680690ea61d3c376878e8fb33b340afc0e91ead01a6c6b968b067a1d9c36686550d0618b4034851f15d612ec18486630e56636c2d587492b5e137c14e832506420e2c14c828f05365054a15899b016626443ec851f133a045408e81170e4e267ca5b815e9323147ca1584df0ece1b34331872b1322264c08a85ff0b7a389c4d08783137624f44dc89c10f2a128c2a5936c934303ecbb641158a9215a408a499b8b5617448d2499189be3b323e8c9a10fa260244cd89910dc61eca4d0c5c7234e1f844d58165013a283a08ac115023a045c4d189a1131a21a44d34115932626b42e381150f0626dc4dc89c10f2a26be24f936c935b297c52e8a6510d3170c24f879726d91f666d9833981ca392a034caeb0caa1d9c34184bb0d9a5a2c184866331ae636c2d5806930ce4cbc2ff85d30baa173c3a795af232218b439386d7296e1a9431b86f504f20a3c14d80b30e560c9409789d11c4e0ce407d8a3f141228b450a89eb06c227943d94339936626f44d6815f833a057a034d68b0ece1b3432a868331ae636c30587670d9a1c4c2af85690ada1c6c2a48aeb0b56195434184bb0cc61acc395878f0e9e56bc03486a4866f05c407d89c713b2275c4e687950ebe603c46d406984f20a64147829b13a25a7c19c8af71572275c5558989147a0be401d8069066e03ec3ec43398f2e1d7c46b88d911ba21a43d784f5135e265450189fb141205cc19c82f9251e0d8451f49af81f6271c4d78945135a01a425697da93a32c0cac18b05156e2a7c56289d114661e5c19c82f906c2085c3b158db86121954b65952106d60cf41c586990c161bb439385f12cbd6366376860ab1af0afcb45569f8b4a168c51e478f8caa1e3cb4f51d98b4647625fdc6550ece2fec2e9829d0e9d2fee14e952097b329fc5fd81c317b1464eb5791932a7d6356309853b07914c4698893eca5b321643d58851228a193496c58d3ab220bac30a9894b1a30a8427184df313e1c143069526b19f173c2a298cd8bf21652c65d7992b7f56fca4555d7abae137ac64c2b305720e2ac63c00f226963160748e66a3870afc1518509245a042c42785af238521b6016861310d9630e32d858f08516306228977f0ac60ec2286c451251653fc28647398e724902b2ac61300c6197c29d946128da4f142c19654a78b121c24085ff0aca614a286d20b278a12cc28658bfa3fe4bd420291f12d7e079404098bd80aa040618381008087017400c954d008652aa9e3d22b278e4dea721c0e51c8555ae159956ab01b0c8c1c557eb8aca6032bf4c02500b2031cb10577990761fbc41990fd2eef068caf9d3b1030d4776af991dd277959b60178617036919f60f284050cf90c3630783ef0c7a59b438a856506195c8e3da9145224e00fc08f9722aa2b0fbcbbc49c38ece1a0a1b9c0af06e602c23dec0032f8d05163de912700de0e7c0a295149353086cbbb48eb8382071c6f74783938604744d442dd8dc60d7417981170f0623ac16e47838dc61e0a3e9c0fd05ee13d43e98122af4b12b440b576d822a045c5304b9f876a2e7a4e9c9d313a21b8c4dd56ff942628cc3718a38ab47000cbd2558382ea05c44aa49019202053c49251ab8012181c1b295a291db0e341c78b4911da2f6c5fd48ed807200ec4764fa78f0a5fac3934bd185365bfa5e7c38d071e5fa45a44bcd86be1eca5a4ca7f179e0f941ed8fa6806b09f401a8b4894ff2f347ce81c51efd29e6aa8884527d927165c68bd11701129625285a1235517162e185c51539216e3639582861f15b418787268bdb29e41ae835914fd111e2d085530bda216c2234987930e5db44ba4987807200d44e2496f930e250c04d896f1b1a2ddc0e28a4c930f2a940ce8ae292df0d7c3d98d8d16ee07144ce4943930e25844a1896f06c2044c3d958bb81d21c32bf4d8b92fd22f8ac5cc1c10386307ac5bce51316b03946dc478386ba1e0ac59c743294562c61b1877e81070d1c0415839838e60e495a58af8042529ac56c5f30bfa14fac55c5d92d9562a632d8428b14f121401683eb0795629622485fea89f0f64a2758a38386477ac50c5652a4e496c150589f854a219c380589d8002000c2e885d5016d626e38886052a7e190c14c81eab1331ac444456cb8caa5b2ac4bc2a1312b623415256c98b1217cc2f7943109c6195c2eb96c8af6f1204bdb57b1af62018428584832515624e27691ecb1234eb492d9758b11f1c0c37f836b2cdd6236ba581b929be6002c45c2b7257d62261c492df0c0a5fdc14c8642b10f0184959588589c613849efc537278313fc2ff52c58d4e4f049625163803e0aec8b1408d81164f7c0464eb18e863ac2c41d8070da56206282801b28b161fe8d1874cb0e312cc26080aeb06b46d4a9f84bb0a155ffe0748bb490170f64c1a880aaf57120c2165779879e0f34be69778aec30f3cbb083ccaeb712eca3d43a78a0a0ea41d391b4ac07))))) (q (q (q (ReplayFast.packedGroup 6 0x112c22a85ff0b1a1e14b65418b80d20a241498291047a08fc3b386cd0e26001432a94b70dae1a0410a968b0d66062c1ca845f08b617fc3c2874f2d96619c14d85d5230202cc14e82bf0c165054309856d082200cc04b8db9133a26342f08d0f1a1a070c68b45e1910a24e417c8126812f02cc3c78d33110a24e404b80fb0bc21e0a3c7c0b3131a1bb42e6cd47028e30fa2b6c0b300aa15b42e680971a6618de4c68637139a46f44d14637934203ec57d4097910a24e407d89e712a6025c50245cd8166173431b8d33110a24e407d878393c602644a746378166263431b86ed910a03ec49c46379a8e355c0a38c35228e30ea2e6c0b30bc234cc2e6899c8bc3221449c809d013603ec4a545cd816626342e68c1f024222146a181471875173605985cd17c625bc0e180fb110a2daa2e6c0b30242071c0e288851a9d15b66dc899d0a8727144758dde8a7b152c191418b8caa001430587670d9a195434086f3031511762a9936c86ef168c3af43238f2e168c2e6418b80d208fc00287670d9a195426f860b102e1bb4b654005ad1601a41a287670d9a0a9c32a86630c0e0e440058005071e0e340048393031611742b683230a3e17841c18295047e08f4144829105261a040da8051053a0afc219881702665b2c1bb962104ee18dc29e89910f06150a37ac5f90bfa119a2f0c309071656dc1b596cb0e0a1c9c2fc96cc8adb19543a9874f0ba616442fd85ab0d02124614a86a488bb1bd425c96e286471d9cb4586cd061201a41c98391068a1954191836907160a5434085e109d50c8e0c587672d161b341848069068a1954c6b84a50646055c340829507160daca0a87670d9a1acc248845d125a241407d88f686471d9c184800b064612948cd839300120e3400283910c0e0d148c088172d960dd41b581b504820a74b9b8051026612443c7856c902f16ac2c885f308cd1296190824683171d9cb4586cd061201a41a2818b052a0e2c19084a48b9b205c469875e88bb24244938931125a247c499816f0b9a1172252c7672d5e19549bc82a488bb1e5c252433d82ea1534bd2418b8ece5a2c366830900d2002c191838d0722181c32a8681067a062c120954d0c8212e423385ab0ed20dacb654323868a1954116838b06461d3c1ba9664867b1d9c32a86810d9a1c6cb57838d0722181c034968b0612236c22e8641080e0cf412384670c7717bc2d5965e867b1d9c36686550d020e4c1c7968b061201a438d88db0c0e11743208407067a460430d8009000a0d1433186b307060924033808108c601342de80bd0f1217442ea874f2b6e0d9ca0a88ef01de053c4978935126223c42a588a088bb01a43b386550d024604366871b0c360e4c004838f000a5a2c18486630d6618ec41782912336019c22e808108c60cf402785bd017a1e242e88bfb0baa50543a780ef06ce2404477814f125e24d447885531143169445048ef91f6241c47e8903120a23fc476c11d22e1236e32a86810c0e236c320882f0522466c0f5846323561e243a748db871a0e3c25c840a86eb0dd458f47b385e21bc60ce96188a87247c48e891b11de248c2e1854b0b46475229ec0090c0e06d44928bcf121d13aeb6585ab0baa1642034c0690caa1d9c275874f285a5b2a275c37700d31d9c36686552d1601a414e87530e9e174c1b886f0867b157c14d96cb0dde14f214dc5ab0b9e17fa034d68b0ece1b341848aeb0caa1a0c034833d09220a6a19ec38f072212ec32a8767067a13ac3a785430a8f174424745438012002c05b80af051a6002275c3910b560e4c2e98590867b002400596cb2a42151c19e836b016e02bc146838a89230e4c1c785430abe54bc37796ca853701a41c7839115d619543b38683097613ac248829a8deb15a4204429b80d20e4c004838d071e0014005839115d619543b38683097610ccb4582a70d9a0ae415f9513054a0c84a67941531921a6414c828f05365794026973b08ce10342d5856d0c6e264437a878f0f072e7c3c1892a8f1f244c48b819d12151e0e1c6838f173e131c49446f5923e247426389208c6f0e3c1c6800500120134206899d0c6e29a447a4637871e62ec476456d871e0e340028009009a103473f899d131a15b447a88f311f223b409c870c8adb0e3c1c6840d14d200ec5a48bdb17bd13ae034860715d619543b3868309761b34b45830909d61a6405e85d30e9e0c84c6444eb8be2267c382872689cf39fc092c0e91e2902f6b6595210f125be2034c6550ece1a0c36680690c5a4642034caeb0f1e5b2c2d5968b0ece19543a780690d0612ec36683090cc61acc39591910ada1c9cc3385ff0dae1a9431b86f50de616f42ea8279051e0a6c05982bf2b5e50544dd87831a66221449c817309ce13ac07d87b30f2e1d7c46888d711b6469c3ea8883017a252cc58895c817b02f4251812505f227da49cc939127a29ac04b8abe927b026404d8a56927325e44a1896a910b22144a08939013a24ea3c1c9a509ce13ac4c680fb0f0627644eb89cd128a1e544c947838f061e544e0811d239224f425189b8938324e44d389a31327128c9b6498daf5e264c08e8117131926ee0758db8934b2744bb689a5023a26ea3d9ca31148e27bc5068a1906ba1eca2b6c7670d9a15a42b685f115d61e3cb6585ab0caa1d3c03484c50d0610ccb4582a7057e544c19085913192) (ReplayFast.packedGroup 6 0x29d4587811d0dc62f3223fc28509de1a54459882108fe026c2cc921f1aae0b340e08d5289432bbc56c8ac112fe030457f447d806e1d9c36680050caa182c31886810e365abc2c8832306ea045430d847d15f2262c5868b07159e154c24f80390506026c1bd87cf018511f63b3968b0caa1b3401b96af000a182c308984b0c62618c340871b0b220c8c1ba81150c36198c14284a106f222cc41084ef08fa5e8c8da81ef09d6000c00080af08fe166604d8d1a89df25dc4c4897112da0ed40ce8ff488fb0a141bc88b3104222a442e84a108fa11fe5648acd157a152c01c837a88fb128404d847d0b321054389445d8ea6174c3a7437989421a521bac6550c66182a191c4b130ce4734b6541158ece1b3401b871b2d5e195408a98632f9e05bea1796ca822b00dc00287670d9a195408a86310c1504563b386cd2d16045427782bf282904563b3968b0caa1b3418480372d5e612c30d868100d2198c359872b09d6045424d84bd06f20dd40b7845d152e293c5468a9f1556172c191445d88ba170c2e38a4a88bb117429e8a9b15622a4453e978b076a11fa22eca83149a29ec54a88ed154105be0b7817512bd0de608a849b006e13ac3b3968b0caa1b3418496af3096186c34080690cc61acc395874f0ed246042f683790b8a17843bf87970c761b8c4f98a8108ba2a0a31dc78515490de654b8aad151a2a7c5558aa906f21724191c5530645045601b84eb022a18ec3b386550d025abc2c8968b0d9a0c2438d80690bfe174c3a784a508cd1dfe55a86e3150d04563b3968b0caa1b3401b96af30961a0403492f503de44cc08a463b806e13ac3b386550d025abc2c8968b0d9a0c24c2580692d965484b2f836b0be602f4123829308ce4bd40f781158266267408a45918caa18ea275c0370ece195434080050f3a137c27541158ece195434080690d9a5a2c18486630e5616443a791810ed204540598d328ed30d9c58f41158d660452389c06708cd164626f968b0ece1b34184806909de195434083450e260e2c1b587890ea61da42c847138ece00dcb57968b0d9a0c240348375016613bc32a86810cc61acc3958383047e1e4c2f785f308ce46d404181151a6513be01b87670d9a1c6cb5786550d0210cc002968b00d20c2415386630d661cac22c97a308961154a3085ff23021634b6580bd08621e741ba823d0526000c03081593096267408a8d091a4634b469384ef23f9045644293ef0aa20452378cb9516ae051c5be46ed852246ca348ca2f15fe21dc3eb8762831725445128a1f1446289c3768a20806f5a2c3b386cd061200dc0c587270be2597434846ed895e170c29e46918ece195434080692d16544c366818b2cae0c2401b83750e4e17c42fc83450ea615b422c93cf2d3a09222a4c9cb01f62bd208ac6ed0a92258c5488a8d151e2a2c2d381148a931bc42a484ad0f2e1d949b688d9115e1a4455485c315311bc64b3896510d225a2376c9f713ea25344fc89fb13fa170c24f8175064515265518aab15362ac42d281148a5f03ec4c08979130a25d42e189ae866f256407d8982861f1d8c07d8b06822b170c8ea4113928a24dc4a0893f10d2252201bc7670d9a5a2c184818b0e4e17c42fe85f92cae195434096cb0dda00dc211899b263a119a01bd68b0ece1b3418480690caa1a040c596570e4e17e42f8874f2d965bc48c08549061e10cc15386630d661cac297877f070609e411e828905220a4c02a84df053a0afca15859101665e8c08989b7022a0be401b833701f622140738d2c866f03c44e94037adfe188419b85ed13ee25344f989e1131e00dc3e8462194221b8c51443378c4227b45178a4102de172c24f853c85f303947264115822a26ac4ca89fb1412255c50a8a3b14460be4378411580aa2a7c4c38af1160218845d241138a9204544c6899d02265a7c19b80eb0e25044e08989d28e27377471181c7171514beb4587670d9a0c2403486550d02062cb2b87270bf217c43a796cb2de246041878433068a14bc38982a7047a0a44149805509be1644bd189ac8a5f1d9c32a874f2d9650b4366968b0612062c39385f10bf25bc4b2b830f0d0210cc034877f047e08f4144829105260a7402a898d01660a9c26f82bf0b225e8c29789b28eff1d9c32a874f2d1601a41a286cd06121c4e190838a8ddb11642b6c4df0b2114be3768c41028e352a0c5c7670caa1a04b458069068a1b3418487130ada062c1c584758f0e0c843a741658a960ddc46891a70fc22044437877f0f1e1e0c0b7811d02ca0c8c29797f508ea2b0a3c1c79713e229dc3c18a6c8f1f1e5c56d8a1b0f062b9a060c2870f6502761bb814f11b228b4504895713d6288c3d7809d04fa12b40604217868a0c241c583510d661f8c3c78a6f16062c0456e8a3302de1e5c3b2828505e20cec10b47e38fc60bc443c877f14722b2c5858b0906765fd44098171104d21e647188e511a6204cbfa8a070ec62b223f1cae314c22aec5e68ad48f1f0d14184838b06a21acca0a80ef059a092403380810f1e284c0a78ae08f1f0474178896113d229cc538828710f117863c78a9f1506293408e85e08f1f1e143bf88e311d2234c3f1837715562a1c528978b15360474c104785955a2ad454e8ab313fe152c3cb878389424db22f0caa5149a29ec5e68a94824f0be4093976d022729bc0898adc8adb)) (q (ReplayFast.packedGroup 6 0xa429a427d804a53ea13cc7110d9a0d24aaf42458e06176437f423f8ac614ec1f996672e3a138a11ed32908c20914aa6922f0c7246740c5421784c250120e5d4bb2cd9062e9fa8021076244f43cf86390d1105ce8e881a082df0e3493e416d8d5e4ab20b3d3332b7105964358391001a013c02e9208829f086c3f68807030a06240fe941d05ea09f415483531045052e307951482730eb430698352a7e1c442f996b4824f62b4b74411d8abe17fa08ac65f2799044e138828d281609d207dc1f303da0bfc59c40dd897a11ac232807d23690316b5a863c8183311c0728c76817b12d424a409d898619b204cc55d098217fa04bc3d90386194c9ab4037806e2dda043c1c51f7d020e1c3826e80d315341bd403ba9ce169c90a4039a65e138a01bc1c11aad00d640d9070800b01a401a968b068a1d9c3668309052a0e2c00286550c1618b435285fd08ea1c9a01ac7670d9a195401b96af0e36618c01a845d0a8a1d9c32a86cd006e5abc34085910e3600d422e85ff089615b43a940358ece5a2c32a86cd061200dcb5780050c161844c25863130c61a0438d8591064601a41ba81150c360d1433186b30e561da406e808301de021c0a580970f3a0dac3a48793071616f413c941500aa027401a8885007622bc01c811d128d00ee46c887508fe276c11f8999134e275c2cd84c70272160201cc7af115e030c08e8039139100d604e8173007602f401a84a108fe2364457811d0d222bf201acbe3006a04740a7819d018900d645988ab0f9a234c061803508fe026452c40bd866e047445588d308fe13bc250409d8bd617a42f3809d022614bc01d80bd12a9027625684af09462bb204bc14b2d161d9c366830900d2020c07784a50caa1a040438345006e1c6c00296af0b220c8c3b480dd0c16612c3188375022a186c33186b30e565b2ca0a8055013a126c2f385ff02ce16340598467072a025c0608885022634cc2518636818317ac077803b017a5bfc09386f0817b17ac07d818b0956127c348403b930e00ec07d818a813b1cac33183090ed203bc04380c1050a02f404a8165110a12940b685f30b1a119c04e8395131a0484093416d8bfe112c8e240c181820a0c13e8337127505962ea836902d903060a780c1018b031450540c185e206740608a3b14860b744cb40c18182235c3fe81cb130e03ec4ea89dd139e170c23e414f937e2b7c07d8a1682971d9c3668655006e1c6cb57986306a205ba062cac701f626d2060c30f0eca277205ec79b042e04740b888b31156234c3b284a1047e152419e80fb0b4a603c4ef409d81de02cc05e8171013a03ec2d2814f0942173411e88850f360de409988a9116622d401988110f9a059406082f102e20b640ce928f12da052c062416595a62ba42a9980e829f05c43cb833b0ec6234446c88dd234e22bc08e814f251e0bc4573816515ad053e0608ae706c6298a060c35906b60d7452d409d847e1d8c46888d90fc222bc08e809c817b02f40a78a2712b6290450680c114310d462ec965c810700dc3b396af0caa020c1a896cb0bb2597a1a8c0830ece1b3432a80370e365abcc31942e867b155c2a989ca847f2bd45838ae1130a0304564423d94ea2be44c58acf161e0d7c04c85530f2a1f2a04ecafd14e22b7c04e8982842f1a5445488b31156469c3e688d3047a0ddc10b84a0847b25544c380c2842f291c50c835d02cb17243c0414f8ebe0ddc2f18a371456281c8b889e8817b234446c87e1115e02f408ec2850d2902f65178a1713da256404ec0993041020e3b386550d0200dc00296af0b22020c22585f3238a597a041c7670d9a5a2c1848069068a195434080370e360014b57859106461da406e811d0c16612c3188375022a198c359872b0bfe16f40b380830ba616348c080bd25ea015423380670472091c11f8351029e085c0b2809c829f053c3cb833c817b01a43b386550d02020c8c08005006e5abc2c886cd0e3617fc2c685d302ce16f4b458309068a0c8c3b480dd023a1e5c305984b0c620dd408a86630d661cac05e81ef08ce019c123814f06a208f4614833dadfe0ddc2d1809d11b2234c31088af24720cf44ac423d8d66053c0599807131a261c699809d02ca221401d8620817b01a43b386550d02020c8c08005006e5abc2c886cd0e3617fc2c6932f06465a2c18483450ed203740b3811d0c161844c25863106ea045433186b3094a04cc40b83af09d6263471380ed112d020e3b386550d021b3401b871b000a5abc2c883232d160c2403483450ed203742ff8167023a182c308984b0c620dd408a86630d6602f411f823d0a7a119c8da92f503de020c288453dad961d9c32a86810d9a00dc38d80052d5e1644191968b061201a41a2876901ba04743058611309618c41ba81150cc61accb7091810006001c15f80510a2304cc275898d01d2225a275cda92fce369a23fc59d06ee1d9451a447d82e21e5c9b6853d0a9a2bca0b3c79d0baa5b2a06ec4bd0526144404080dd0bfe0e2c97a846702ce0094ba6411dad161d9c366830900d21da432a80372d5e0014305984b0c621a0438d859106460dd408a8663094204742ff85bd08f9047633187670caa1a0436680370e360014b57859106465a2c0348375022a182c31883090c22612c3b484a130c6186c24d85f30896597c2758749016611fc5868acf15ca) (q (ReplayFast.packedGroup 6 0x262e30797c493135594aec812e930f183c34b92e0930b0384ba2941907124c1a4c1c53b06a1260632b835f08a25edcb7495250852000c1e0977e92ff173c2eb842892f30184bd5497787520ec425997b891fb116c1ff801507591f7e3ef814c90bf53042d593f6810b0c9415282a310be0b4404240c1818223f24bac433094925c611988d492df141400240c1afaa03024b6d5092f321e261a4984a8b831394a2c435590b21e22195c53b2f3e55120b1c65304b65fc4975977123060cac3fc835510ae56042e0816288cb185c26f846509c50fde30791e107ee0f3a4b5c6152a8a14ec23284de8a4f149c93a4969a2c25e12183cbd914fe0c1c0e38fe492cf1314358967292cb03ac0768e56826303a47554109821e04c4084496381d6395a4a3c445128d257e222895e92c3089c10d8cb292bf4f541cd495d89c217362c485cc88ab115422585fe92b703a479a4959977603945c5433981c60ce24abc2d722b9255607397e092a717fc23785cf08512546981839a929f38444a6c0e51e75252e073987701d636924a4c0e71ba5251e8b49562928b03ac81049439d3e03a47984307838229fa098c307026125060f0838a87ef0fdc2ff493f81d23d7249ec36d06ca0e0c1bf9703041524ee0e681cf071524de10c87ef252524d630b838f273924ce0748ed29263031c542492f80c21144c6095250762463cbd8851a909f0e3423a8517066e0afc88c9807109d24b69ab95df098d24a610d864b0876570c49282a7114a0a8c3d597e2924f557cb0796ae924b10ec33b471d857a5d649d682a32abe1c74b9a4667873e478c41a82a7221a199a491c2bf05452486323891f054e0a8c1889352923f06248f187ed09ca215c83084e08b03001c2c045eb8bfa17cc2f5491da36a5d9c1d6491b8a4a229a1adc35b2d06192486049178d4e06a2489d5890ac617fa135c26304d62c7cc0096bc81b7176cb144047808e036a487c0ed25a5242e18c83450419241e1c5950f120d24260e186ad11b5241e012805f019a5882482c571119918ee3c1863a92071924927456b8ad61fc2480c1c3249d23fe0748c6691fb31740758ca091f71aa467e48f981d2318246cc8d918e1060e10d818291ef193410d929891eb0984479c319071523c690382a288cb00bc23248ed8fde458447648ef906620ec87e87ef11db070c475d5f3093123a60758c7091cb21f48a283e5038e1aeca6148e398c203a463d48dd8c9e236e4448893228a4584bbb48d981c6315246bd40911a312c423348b98d5a193c44948a185460a9445c82fd06fe0b3a44bc5890b065fe426f48798386096c3f94155856e140c0aa48778a5e21d6940929c90df13b4abe4869838e0f8ca1f929c90cb009cc694111822200fa42ec4db10ce5c1a421c31900be50141c5482780c650c2410c795108d1dee3548651111102163bd808490370b449b148178ac25672409c1c310171e54bbc87fd908e202a3f1cc6b01d232023f0c1c305ae477a3ebd8c90d290a360758c6a814b001c0018053009a029414692288fa7192c597843b25291d4610d849921fe07f237dc2a50df61d423e8c37f0636468c3a847738ee60d2495f4475857e11d23e7c6ad0f9b19443af47cb8a3e4b02266d31d2a82147c2b89274883720ec43293890d56133420d88928f670954c2647af84324a923cec7ed0ff2040a3cdc43d2c6e54c204fc00f0e2501ae10c80bb25f2096c3f487ed0f8a1f04035809e8f2f06ec12a966c8f2b45843f797768f2700acc46478f89be0a8436883030dee509a3c4c83b0c4d1e1e1b39814810302049d34785808e1304070478385fe0c14150454d85fe15323c0c55d0a7d1dfe36a868709ca511a319c3830c651d9689980b28ec70764961475fa2964baa389c39124090de61bc82a08117022404582152ee91bc618f972b0715021638486a701091bb6017974b2aae56c2373c02f0c2e0f34c2383ce8d2b4afc15082e107151a46a91842f08aa17fa336c48b0bfd18ee0f3838a89bb13ec29984dc8c6f0fb429883ce8c670a5cb10462d8a52131a310c30b29c117b60718e9a8bd7118c34445e98fde5aaa13ec267071508d613e80c70469179ea4a87908bc7190cb59863c8bc3575c08745cd8b0617fa2e5c2b72a6513de21d8b2f073613941e9919286e31c44b33870306e213da2e3d47307a64b322e2c6cf0daa159492d45bd8e121b9c931459d8d5256aa2cdc6130b3300bc2c8d5910b030bacc4a456d8382477a2a9cc39043235422a6c28b034e07aa2a4c289051a5792232c5a9299a119229ec1d327b9103e388860d2a7a190c25f840a858b0b14207453587b2499c5a783bc8a5f071c0c3451189da210a277d72d000913ae28796e684fb098c13e44c78d4e48fa256c64b225112ae2ab87d283e30bfc0f844a58c9e54ea251c795301d128617590fa8317062c46a403b867600ea24dc01d264511fe3269644835b0e040d6447d8c9a616a23ac51730a1119601797d288bb5d94a37437b86ce5c821bcc3050dd9010e1c8804286ef1544c3441918d5606421bac02b30c10da6009973086c716ac8dd42cd859a59d21afc6572f690d7601097b286b71054bcb433d80564a9a19bc2bf2eb90c8e00d9432861f1744b8742f5863254720bdc01302f50bc601393fa85bb0bfcc0b42d9868662ca154c5ad2b590a16308945c8507) (ReplayFast.packedGroup 6 0x5e6a490c9211547038c7274a9195222a66bcc8f2694e35f147ab441d871e10745388a991e0a3c647b281c32f320a94795831111ee2a868c88f6c95330e3c7a88a990d5e5e647849567153f46447894a999ea22a7c357979905420a9c54c8f26953f0e3c35797991dea559c8c88efe94e310747a88a711e0a3c647b281c32f320a841528f2b054e0c4472a865322921e9c3f487eb190e43f488680e32f06375453b8d4a94e310745388f331dee3c2c15082a70fc2391a538c41d1ea22a2c7808a711e263c3c54ec43b2f320a8478482a70436247a538ca711ea12a6e10d92bd06a929c6bcc8a9b14e20a8415282a70622180410d8f5f0fc2393a538c6532ace22247af914514e20a8254dd3af152d2a663298889228a45247b04a979e461f847224a95a75e1f820a7c64b029d2a46ab38f68951f5e645404a8d805a590a332c2a12f320a9c7928f2909da1992545c38f23212a1e3578a839ed2559c793441d871e182c32e91911ea22a0ca6d84711e6e3c047b48f2725b21072542c0e312412a0e1c7860b0cba464478a8f011ed23c9c5e081c1043635549b14a819e6a559c78e49c58382493a490d4671b9d1e0610d89208e075d941209708848b185437f8703048a56640dc98ad0f02271253fd19f0fad29f6449888926ce1fbc43e84e52c0e061a53dc5252b6529de00b913494eb458c3124a738382224c92787ef05a24ebc29747398c1a0e34388921b3136190c1c082ff060a091437f94ed0e721e422ddd4fd0c1a16ec3888a728b7709142dd421384d6084a421d553063e210a509c01f066e0afc28b8a1294e71c5c1674a71854e4522039c01303ca536c039939f2f86029cb7e4a6f80220afca338923021a04a4b9a4a6d8382222c44490fd228a29ae0d18a69a7625e42532c2bd275a0a8c2e2836505b21d0c3b794d3064d0dee0e99765057a2c74b7d9709054600641bd821c94c7138c152886731a115ce0e0958b2ae620cc153857294c30a84b9a82a294bf194446d486990d24b3c43b47798a3e0f4c99691ed0a8a13943bc4a5da24a54640c341f1acb2138400281f08ed307440138b3d0ed206c20d9c1b30ed251da52dc2a52dee1414a6898d32efa296a3a5c4e10bc21d2c2d7859494b71384b2c85cf0b5a46ba52cc3930e8e182a0bec83f02f9295e353985d111621140bed0fd077a05f40d14a51ab664a04bc84a4f80be632a3a3d4d7054a16ee37f836b0e8e16ecbb44a4dad5e13842d6873f0b291ba644788db118606ecb5b86e894970afc0089260948f14ec29b85310a0a267425885fe8d6b1ad43154a43941e0f32520c3f30d3a191251fd5a922ad28f62829541263a1b542e78eb103e316b42ca41ad857a4eb42e281ad03e20d0c1514a3b85420a8c1b282ed05fe0c0496e4a39a65e621251bc38f24bd28d61c896b094670f64a9691ed3126193c32584e51e063c1c0028efe946316149b24a2f87b21e32516c64b145710ec19549938c96223a201c403132528a632692d6944f147c98e4a25a6323bea511c0e71b812176271885d09bd28860718dc0943f37040718e408cd310bca91965a8b73068c1ec86688acf557402745638ace158c02740778b7201dc0ae4a1b8716075c1764a1989b6579a50bc3e307ca32fa08ec5cf023928562e798189427601c0864a118bae17f42428544941f14c424649138966244a223c3b5088e136209ec441043e192c0c287ed25321f0442b813c941b0fd42ff4a0b81da3b4a504c23303151c1637e962b0e09281e2488686939327249a64a05869e527a501c3eb090227b41d649ff93a2122403084db085527f61a18365064d27eec29858909c1020e1b38083064d27e61a1955893ef12d425f97ac93eb141498e923107510eae32b97a32a4a0eac342408d80ba141c4fa89d3011a13041d649f589fe138ca839231075927ce1fe83a893e3195cb77466d890619b24f7c6850d020eae1a6954e8213007c28393cb07560fc400f83ed0a0e14dc1d583eb07820f0cc4285ff0b5e04224f6c001000610b430283cc93d7545cbd686a093d3530424489d10c0a26b24f2c5832641278e27f85cd0bfe25fc27149e1a7be00e4af183c887db13e41f683a893a32744a6049df9d8a3af43848ec293bb273c3938385061252724e7c6d3139e1b324edc5ff0abe22f24ecd70502d5275e01683ca93ab00a41e549d389f217324e8c6052519273e1a48776939b184c9e2946c93974ba44ca80012fd5272600092e8938f005492149c5800251ea4e0c55b278126868cc965892bb2684298848127be25724d0c5370a62113c4e08605138a0fac4d092fe938b14dc298844f27be1734c0d49c1af6e173421449bf937e339c10c8fb6937f087c4b08c9293770a6431c931327361a824dcc3f3136f01842e685ff136b502421549b380321c4a4d5c9ab2d1d26be2ff958930a526b6030802d06e602641e649ab8f060c6418f94512919269eb8c838a934b16b4366499f933e3b0a4d1c0150aba156c8da43ff802a00941ff80cf009d268600083ac933f3afc3ac8ec6933b59642d6954093370e1c14893ea8a3717ec2fe851b09630fac8da83a9000212c24ccc30925bd12c625892fe932f4dcc1a89326932b183c1f780c493270ffc2ff4991889e13fcc6197ed0759263e1f783a6931b201c3e0911c876f0dcc070873b07060eda227c44f3149)))) (q (q (ReplayFast.packedGroup 6 0x3c51b4ab39a42316488c8b9495633bec7a88f0715423bfc554c64f0d5a4d6a550c39327392a7e1539724953b222c87e8a9ba246392a54cc4991ecd2a563568e57152a3d9a54bce57264a3d9a494cf51012e24a478a8f5705a22a2c7808f2713ab29ec1c9875f0a2229b453849299e2a3d4449489d495233be477f8d3708764464a348bb093ab3d5c5468f011516224c3f7839305420a9415383110a22182cbc889d51e4e1d7c547cd471782446c6414a8d8d4e1ab47bc4a8b8c9e194c7964a7b8d5a3dd2538cbc1190644646a34a4385420a94153831113aa22e47ba49d5ad4e1fbc3d58187033a07fc793492985420afc0b646658d5a0cd672b82dd81c6375a0b6cdd101c6394204bc16d05a20b7404b8f3b1e663bdc78583351e621abc4ea8ef71e66070c1688f510cca3c7219ac0971e160b740b696d71dee3ccc0e18f3b05a23d4478e8653066a24a479c43359e3a3bdc79982d1066a29c479a409785ba05b404b8a431e0a3c647b28a571eca070c1688f511e56194c53d8f770d56493a53dcf2b1eca0b4419a8f6d14e3086cb634a43812e0b740b68f010742290a52bc2d113a9290e7a8868f05a24adc0e186af2c2a1996329924e812f0b740b682d11ea2025c7828f191eb63d943328f2b13ab628c153948a8ccb3c640e1839315362a8204bcf5102da0b7478086650742025a288c43d26b1025e78082d1012e14447898f1730be3c22288ca490a221a9c7b48f59083a3ca204bc2d1012e3c3c78b8f091e221a9c32988890c06131c47288570a3e2ecc27184df0ae21394ac0957726ce11c478683d313a9025e32a8096946734fc5dc911918f9025e04b860a92531a9c927491b8386236a04bc38f07263d4c7908f41012e3d62332c3a10cc91c2ec2585c48ccb3d4419a8a490cca3c3c789841d1e1119961688a491ed21994558821b083a5b1c7a9466585a2199410d9773043610ec49487570b8a0a9c48f81891a822a343f64665871e182c54b82a705461d042e245119492222c87e84ef2ace126479144ef89323d7a19ac767232217141c9829d09dd0b760b68f51066a144479d86af05ba0e8454042dd9e163cec1688f510caa0b7479c870b0ca6199478e470b8d5e222c45f98631e5e14943858a568a231444364c0eb1ca914467a886c90a211e0600396428d931abcab383a11e4d14467a887810d92246c3328f6b1e8a14942888d4500be56fa48dc38f1ea2465c364c91b0d1e1abc16896150ca6222c45f86c9124303ac724491b951603ac727482380b247ba3c0c2dd1ed11b26292870b02f9106e32a9862866b0cd47b9414fb056053a19acf371e2a05b420d82d11ea23c0453883350d923d047aa8f590c9610ec353985d1116559c42b90fd1e420f740d28d4104aa017c8bf46c99ea205b420d8f0114e20cd4b6b8a4915223da420ec43b08390cd630d82d10d923d047aa83351e420e861d09196866b2c9c592872b2ace086c9b197f1037e06f412c89290eae0cd427286d5054e18041978822866b086c21d864b2752478cb188473066a20a2364d6d72c663c9c7b4843b043624a448f86670eae5a42332d1910743002cadf42dd8caa5f14002876709de0d94b6f831b07161a644e1868105ba091c1d0864088373d4420d8f00883b086c96c866707be107a20dc38f23223da47ab843b071e465cc3187811e4d0f3e0168a43079d05b67b9841d1ea205b47798f0b1e1a106c78883d90cca3c3c43780e71e2e519c6e1466587263c2c54e8a9e8837106c78786af1de65e6415082a51e120a9c19086532ace222c4498f13107e1fbc8c88a7b1236061c0c486c9176634e40dd82191e2e31dc54c886e88373bccbe28a9d1e2505b67a8892102da106c33286af2f320a8452482a711261fbc8a487e79e46559c7af46659ea224840b6841b0d5e19947998f2f03861494bcc82a1054a3c7415383110ca6443c43c927f10ee222c12a8d3d18f62edc41f9137227d1996357979905420a9c33285250fce2aa4329952d256d1f9e15082a7000a519c272957501ce3732332cf431e3e452432987e688371abc77b8efd1df21494519416d92423c0420d816c851f3d147a484ed2af105b678086af1ea22a3c3578f512f320a8415282a7064229244458893111243f43f787ab224e5e440c381890376602c0b686652fba559cbc19269177e2a646a2416d9ea22924153946731920a3c0b64a498c96194c792428f8a4a29443578f51087e222c44988db07a620fc3f781bb0c82246c1df8189051e11c4524980a82db3d140b68dc888373cdc32a86af1ea25e6415082a523222d041538311064200243648f470a4a294420d86531116443c8f2883f04aa096c10c83bf190611c4524cbc1227e351a20dc5251e522ed4437841b07a61fbc0c381bb0c86292402946c98caa001415998c90d921a644e1940f048e466a558cf251e463c7c556c43b1557070cbbc805695533c8c78f8f2903860f6452e49219ea2248479897c51e6a3bdcbcc8f1d15522a02490cf5112423c0254cc3d32da52486538892107265e6415082a51eaa3c8415383112c1a559a490ca712f32248454c8aab0d4e5f745524aab8ca6222c449956721fa1fbc3d582a1054a0a9c188978323ca5e446a2980b22322efa54ccf2115233c94794864b30566172490ca7115222a644908aa984362a9615082a5054e) (q (ReplayFast.packedGroup 6 0x14dc2ca467980d202147808153071a182c323872f2c96246c7a9467183765ada1d3c505074e4c741d485cf2e15054e7a887e70ce224a47ab86ad0c9e0e34bea86791172222c447860314da1fbc3d5883f112a215c4ed86c5002a101497a91ff119613942198153222e178c6858d490e0e0aac36141538c9e223c44a8a2302a63dac6e78d45239e446463c4a239e4a3ca46e2875929dd1b165e18b7f177e586c155875916b21b1400d85c093b73d146e48bb91e921d6415591a925e919e692089db1782005420291ff2a0619e499b49298ce21f9c4948f5682a7193c301885702a649e24edc6ad131f193c53649298d5a3d4432785052a824c7497a85cf0a3e1654a0483a907a629b49888bb88ce31f9c3568f510c9e58b4494830d0ce22eec0e08a9c8ce31a2cb1686ad1ea2193cbea83ed1172222453687ef111a2efc5e18b7f0eb2586c3388b5908664caa1f6d24107de19e434b83ed13c20ea2494d62d109629b45dd484b87de5bdc282898f25fa0c3c1d447e79eba5f5419a430da9f2453418693348eff6154511472f8a0a4c74aa0899d21c102160428f728d1f5b1c223c2d1154902160348f51088e021221ac01500524e0c1f897c90799021621a8f0100d23d4434781a10e5e3d4c7aa8f590c961a9c04295671e411cbe0d0872f0d4e3d8c0e1877f0f03295cbcc477fafba3ca439ac81b15491cbe0d096d714921f9c44581c321fa448c39795671c891cbe0e18a49111643f48918e4e8873292421c469985ae5b1a347c43500d249047ab85050a47138426f873f2cb110d621a8f728a431b247ad443580d23c047a88435088f06841c69197150d10e65368bbf2ace2ed221acf571ea210d43538f711ea25f14b6b92411ed23c9c28284e1146215c42c5873f25b249e4366843313e6276a21ad7c52dae2a0a147cdd301c6394a118c4b12721021632e80848413291c98e41a1871a4642034c0691e6d054e10d872f104901a60348f72812f1314b258f7b02a6025c7b641538af2495a04bc4c52c963c647bd864f3132449c5368bc50af2180c42b96e5190e223c4678861111643f40738dd50cc6025c32c922b26f608e4a05831104aa1cd40d0875703761a0c11a8698812f3dec32785792dca2ccc59884c52c963cac554958124f23ddc23b8473088e49a2034c2090d1e1e0404b8209098a592c7a88a6900d2054c1cb88b922c23d0c0e191231c91054e7b38f4d03860f64292886f244e039c7bc82d128ce375a034cf511eea15e4262964b0c9e223c07383971b92180c42b96e5119e6264893806902a60a3c7a28923057e55e418884e504621cd20a9cc7d00b637242bc864f0cb210d411c922b1e92054c18c97bb0eea5a921cbc64f111e21842bc8525087e13641cb84a4886b19646e48c7d12460afc11c83112cd61dfa034c4c52c96193c3018857111e2184c4c91270af2186c537892900d214949c48f7080d32c8c5908f1f1e9249e4ac0938924d210d421c85230a42212c0344a6f898a592c55485790c9e223c43080e70c06215c6e28a6f1b912aa6a338923154f0d94193838505d929be292843f27b249e2534c781012e0824262964b1ea229a44b18aa70c9e15e40739899224e29b4554802915320f4c93493670736139421d8dcf14de3daa553c64f117245841c78a6d154e4e7445c87ab22c22ad254cca9907992ad632785790c06215cb72891b155b3c8c63f9783318e350a553cbbd0386448c5ca46dd854e0a7c18887370dba1b8c55794b5154d2a5e44590fd152d29a67a88a6912c52aa692b8bbe9253193cc4c9145125129a6262964b14d12a66238960294d3193cc4c91452c0611c4a6d8bc1125329a44e24781a63208261048f728dd323b41aa456b9baa24949118227190d13be0718dd4841308247878929012e2a847898f1b15523d42104c92904123d5c16880971ea23c043748aa1156213bc2b586ad155915ae7b38f6f15323d340e1856a89df0b4455884ef0d5a3d9c7b78a9703861fe43f88839228a4edca7b878089df222c444860321fa449c42b862709dd2ace0e18c7e8dd3025c7a896a7012e29ec04b8f010dd22a84556c60310ae2224893888b107e0e4c7a8851115662ad45568ab79902393c88c852b114e351255ac6271e892ace16889c51ea22efc556d57909ca2a6e2708a37b19e137a374c2d11542271451b88370a3e0fec3744a3795663d423c0cf6f178e1e0464442099252025c7a88209146e3bec54acf531eba070c45c9161153528de7a88f01154228dc54a86ad1e9a3d9c5568f6e952b28dc558860310ae224c3f7839305420a9c28891492f2231fc7a18f5f177a446421d83dd1a8528de5588a95146d2ac6327864b1edd28de44987ef05420a9c28891492f2231fc5de8a3380b628da104c929012e08247ab46998d3209d2104cf5114f65a9c558820914652ace30188571112449c3138bbe94673d44550860310ae222489388930fde222c41f82a1054e5e4451986271e8a4ac47274a338a22222c41f839314662acc29582d72aa20f4c3744907842a0832104cf5104125a9c55a420987261ab45468e5705420a94a6b860b28ce0acc16b82a7063e0824ba991df0ada06ec5e383fb2756241c32096fd00a92ad6550860310ae222489388930fde3d4415082a70a225e443138e4f19022efc071805b26fa373a3c0c781146f) (ReplayFast.packedGroup 6 0x139442a9368931f01a478a4975a4920ec2293c5790a4d258e262894b0a2f145c15f89232fae4cc436a4475898a252c230c51708ea118490549278a2e0afc9d0892291df192c7b448edadee1ef44e344dd8bf217c42ca84dc8ba7082429d954509be13e48ab85d30e09227e3548a6c910711e4bc3842088ef11dc6e547d3a636229a3a3c7ab2c2501a69858068876b1ac43558f7880d30ed403443719a9a0dc45e3474581c61ba672b86a91ca519ae6e280e31c8916eec4782a488ef038c72543b59eae08febea816c83d75f5415082a529ae16ea0cfc0e31ba101a6985806882fb1aac301883910c649a489d83b5271101a60348f36810b34f488c8c7a80d302147a8819f156205f40348efb1ea63d5421d81eb15563d020f5c43b03d62eec01488ed11de21644d841eb91de4eda034c17d010a067c0348f0103d60f4411f42d590c22ef211fcf51047e10ec5558f60847f1ba47a141eb9ebe070c7b78f5115620f4416a8f451c9e1aa41ec8f6b2ef20e7427284df0a3e5aec1688a8482fb3d5c0cf808500d207ac780823f1ea22ac43358f6908763d1c0be84770e8a1aa47298bc308760e4c071912d1ba6147c0089131222e35223a2cbc71cae10ec1c980e3225a375c28f80112262445c6a6447783825de4a344371a23232220bec3930e22486c23b83710a3e14e40be82d10e8d19ae7a88ab126b60b561c98f450c0629b4288884510ae2efc64091191a8a11e499c88a6847f14ec41b8a6309be578c16884e531aa0f4c11f839d106620e487e81a303822efc5e390f9178507ae16a81ea833b06740c342d59ea22ac43358883083a39143e9874501c60b52441cab10cd63dbc72786a91ed61d140718dce90db0f6ca71466b872629b444588892212144487e9127221a21543138f25177e3204bc191191a8914967a2841d1e3d07ae7a88eff1dea28b47838393156239040f586a91e061d1451041eb9df23bfc97292571112442423c9127111a4434548866b18e9067e0cf8aa11ead067e04280691e02067c0f585251ead218688c8d4283d70f447ab419f810a3c040cf8f571ea22a2c1c9860b03d6202e7ba86a91ee11fce7a686a91e9107ae445910914da144487e910d1e4e5e0c547419f80d20214780819f010a01a47ab87110726182c1b885390a66296452682e305d214040f585ff080e1a5ca9f437186e2138a3f3cf5d0d523d623e9cf2d0d523ca23a2c923057e519ca7682e92661067e7ab853b106e298c26f95e305a2139443698d507a60e744198f271782351c87e81c1033d0f4629d84e309be578c8ab83d131aa221c2f9802908251b8e267839c8dbb194c7934085a6160212351c0eb1ca510fe10d843e810b02147ab45b9838616e4c5186b9249d19e600297792511190e0718dca810b021479b414f81c6371a042c0851e02053c292cf610386202c7a344e99ed210ec7b081c31e4e086c8f983d91e8d053e7a880690726182c323865509d102167ab80851ea23c0439596d70a4a3cdc7938f7116522cb40a74525af8a3da2274cf6914563cda042c0851ead129632184bf0d4511de3258833113e13da21fc43b0c96249c27287d323c61d5c15394ec87430e84bcc440f8726486c284922d0e7e5aba042cf5100d20e4cbe296d7010a3c0490d9501146255ac0f58a4b04f63cdc52483e1883a3c9a16acdc7083a371213dcaa31b9d07ae1c9989b265a103c20581eb0be612cc25c84c105162934284816b133602cc0118065230902161c9921b0a76599c3a284e280d33c54042827b00d10b4e08487e684f71484bea81539baa038c72a4085810a054c78080691ea209ec16982d507c210fc357864f1aaa493a21fc1c3256d0f867bc8f4d1ece14941f042d59e0209ec7a88069010a054c262859705a60b5421f8a4711721fbc2498928887f0b4c00f843f117215e43f7847709270fc40148a9888ef07b45e18bbd0e12070c0c38aaf054e41ca21fcbc71ef23d9c9c1851f07c3561c72b42d59e0209ec7a88069010a054c169803303da070426285970d5e3d444b1864f117215e44e287ef05a21b740c342d3ad4e0b5451183e10af20b1433c80150d5e223c43082d312363d0a162c01f0a2e284c19b82bf09d60b1439343e18d5e2a5a16ad6a7086a284c511867884f7054c3578f01010a01a47a88a57131e09ec4b1864f0af2223c43083e117720b54073801f16fd0f864ba91fe85ab1abc169c52526224b6c26c427b931e1abc0e089630c9e22e444789c50fe61fbc43082d305aa4be40c3833104f60a9c25280e70af2193c3578dd3162a2c4c6e4837d0926149421f847308ee13641f084e91105129616886af0c9e223c4308579053e0c4439b86e309b2139425284332415263eb16898f01d62e524c7c6af131e258a52bc06902a63c040428f512d4e1b145118a4701ce12945bf843323fd291e0738dd694471abc53649db870646e2362c1ef080a284a33cc0e716fd054e7808069010a054c33c8f51152a2a347a896a71116224c53690fd0fde1b143f3892913b612645114a379b924ef47a44a23802a224c3f7838d1e8637347b18a230f52350a511d119222e31fc9dd8f2293b70b5c3614929977a2f0cafc8b7e8fcf141c51b91768d8b2a347a896a711261fbc44590fd02121b0c16b849901c63732361ce4d1ca657e46d241098212141c8bb940909be))) (q (ReplayFast.packedGroup 6 0x61540a592fd0a36006c2eb85410bf25334978449395163cb47928f290eb2039c6e298551e461c244458893111222043f7887f09262a6435f8bb507a61aea23ac077029e258c147c4611ea201dc545814f131e11d432184d90b8e10d4017884b0a2e287c14745c788ea00bc18692fd16a226ecb3645179ea2007c08498551eba3d547ac8f5304361d6438488251326224c21988950fde1afc95a84e525462eea26cc14f1e420424335447588d6145c23b4461829e01dc425898f005e3d44545843508c211d42e3877f09b2252444987ef0dce2a6407383d31b9a1b245bf46e7978e375c5178f6689b3053c2e38f51086a263c545801f0dce0f4c35188610af2180c431960312ea11c427294730a3e1362430cbc70d923d9a3bfc02f30aa4b4a2e3c98f005e3d44545814f1e0e3c0c3bf8efd01ce580c4458dc108e2171c3734475829e01dc425847508c1212eb25846b1519118603b814f086a190c7a88a8b131e1184147884b10c2287e44987ef143e2eec6e58f53145f071c9de4a1f805e1194c4b851f05a2261e3c288e781c62102430c02f260a0fbc97e89870bae125443083a908be283c7ab4861805e0fbc98294cd27be5d82425c02f2faa61543738bbb1ea60f4c364c1c726ad0a3e7ac8109051d190e0a78efb0212287a230c46108ee11ae425820880e317e42fe921900e211aa03bc14f00ee3d4436481a1150d01de0a78f5100ee06844308f211eb63d5472595670d4e190c7ac486190c228b4473487590ea4aaa516d7d502a61a9c147486190c24902473c1a115052186282931d2a82162c39f874b8a8a157c3664077931e053c0d0802f00ee3c847258f4f0c874904493864280ef3d44524802f08ca625c28f82d10e9608243c280e31082007c283934702de622c21a80770bc121066ea8dcd098e374a3c2ce551c9a131c729474b805e0fbcbd492fd0fae0c3438bd88911cd1c1e32c802b04d2017c939937b28be24f4a0146ff80560994984414fa616053a311c02f071e4f94134805f2a5249cc8db800d03ae26ec1738a1b222a588418c9761041601ec3c2414f829e3d5a277c2eb31a6094415280270dfe0c9a0a7cf37029e13bc31187068e1b49c442083ba8e0f0e4c4c78f5105d656441e898d304a2298c15282a7004e00ac28f870d0dfe0c9c2dd8707061223d49ce95cf03761c5c0c387e9107e22041de862b1e851c5e77f8efd1df228bc69b46ff87020e0c1b381f32b9d188e277814f0c46263c372c2eb04a20a942dd831f0e2e0e2c47a81d72b9d188e277898f029e25ac3118f471ea20bacac898d304a2298c15295a5054e00ac28f832706ce573c0dd81870fd220fc45386e50779199621d821b2315188e77c898f07263d44175959131a6094453182a52b4a000401597690a3e14e41938bb11a6e1bfc1c083db08f21c44167860b23d613943a544ef829e3cdc4c78f01145a0b761759798829f3d5c7b98f37029e188c27782dd1ea22ac454d84e50cca218435695792aee3d1216ec4ef029e188c4c7802f1ea22ac4c4b846505a2147c7b084c705ba1ab430196431ed10b7672b8f79148e0b72547d44904d2017ca9482972d9e0032311c6231e6d2a0629b81f08c4713bc0a783930c462a6c272939d15012a1602d91f88ccb3d9c327866495033d44545866510c21ab4abb8f4690c3395c7a6852b2ead19961c98e4d1e863d9c29591ed0d5a4fb43868511108a31fc45388608c470e4c9ce898f005e625c17382d109de053c7808f611ea22a2c232851f11763d4454584650a6214dc52381f109ca14042ff866508ca147c449923524a64d9c3f7843307a6188ca1e8185030e12d410a82a70d120a8c52bc76f064d053e0a78f72949b321c88c8d4a8d6b071c3f688990d6a14ba511c2e108ca467cc45838b01a2148e2c2934a829f5b5cbe284ef1ea23c040a783e1150209863538f38829f3c045118e470726182c2918509029d034629b85310bfe00bc507826501a25082102c65531960c94a459799233e001ca6f8205036a20bc106420584c208143b5838a94831a9c7b849c581960dca492c6332bf922ee7b084c71ee113be7ab8f3709de29047b988bb1ea22a847ba86ad15620e4c54d84e51e8e4fb4abc851126ce211455b92c891773d447ba8a8b0d5a0e4c7a38e5127da14ac28888452b66229c53844ef89de3d5a2b5c02f2c7513be4c78a411e023d444928f3b1ef6193c27789c509de3db47a88f7b0c9e00bc1c79643114622ec5268f770eb253c42b544ef9ea23dec3278a4d1eee1aa4acd802f071e11949ce98970a6e50a4795857514b217fc64384ef03ba5b12277ce55220a13ba526ce55148e13ba492cf37131e29047808f5114ae288c5268ab11ee239447b48f750eb200bc1c7964301c6228c6e889252446089c6414a6f80f60c641054a6981c6371252bc38f273a3c044c78a41149a2a347a88a8b2b3600bc23298970a6e50a42ba85ff1e4e394452c8c8314ae1254a6d9105033d296621e8219220e07f445b891e94af0e3c02c91ef033d2936728819f148f48b48b285ad299529067808f571e6e5b5c516d7c514473d441f0ca4907c23da2510c65d0ee6522cc259798938f286c1c58a410bfd27160178f3b1eda4a5c79547d7ab36467c2329351146214dca1e85ff096a52e40eb87d6936317fc1f983ce93370c44ae248419082) (q (ReplayFast.packedGroup 6 0x16e41688a6305422a9428f82a70432294453841b99ea23c541ec83b3038619e4274414b80e23d82042c1b71e0201c40228f5102960e5c0428411145a06e2208c3e10ca610444448603221221fc4228857221a3cdc21c8219118110e6bea860708720054a2c88cb09ca29342669119188a592464244cd9a1659246a44439afaa2f0c5e28b7f16b20aac00d85c125890f867958f1d1e52075cbea8dc505561b7444492c5228a13942979459002a2ed2042c3970c0e0f8432985170a4a10e453f8389284e3cdc4b785052f8e133436986cd002a006c04282a70eae2efc63c84412b85149679b8505263a147c4344085810a5f1c00a801b16b102160428bb68a43194c23c888304b615c49a0915e8a2f0ecc0cd861888733c2c4768bb28823194c3018845111221f48a287b5038e0f8c95a803d24fe6164aee43e19e3a1414be3931d002a147c4348bb4872f3cccbea8dcd03d7038c726414b836e01c40228f5102963d84793865303d60b561ec86070c061444abb884509ca616426f851f253a29c20a5cf01036e01c402286051ea2052c1ec83e102c728c43b3800509ca628427d86cf054e480c10a8aeb138612ec99785ff315600e20a5c72b1eca3c8c329841d1ebe052c3b3800522ca1394c5084fb1b9a1b3c15382b305ca31fc0b18f11233e468c12396cb15d6162c23141638c0e55cc0b182d485cb194c10c843d0ccd058e329847912d2038c42381630dc20efa0dbc045036e184c7a341b79e8e011430b8f151ea23c0403881b705ca07ac7b08f271e6e25bcbe3868f003631e2172cf5100e23c040db82e50d4e3dca172cf51008a01c47808f711ec2070c1f086050ece001427298a10d9e0a9cc2591fd054a10cc1908aeb2e7a0a54c6441b78dba06dc1728a6d1112222c8a290fd1ee65f541cb89292602300436187e505ae5a221cbc96f0a0a4c0421c41b78dba06da172cf1d1e66070c536887924fe2edc69e98c718f506de2888a6d2212222c88690fd12362ab45de414b911245143b3800509ca628492986cf08660a9ca728aea812f10f429a4071affa01143088f151e0201140db80710c1a3dcc7a8860f0296025c7a396a70c0e2a343018a6d108a215c5e08015222e232c6a3414b8c1a3dcc7a8814b2d4e181c79b8f750d5a4fb45368511108a2f0464191191a8e4ac47284245a2ca48b449182450686528a109c05f1086084c1514245a2ca48b4c08876d21c106de02286111e2a01140db860d1ee5053ebea814e840f0f6cafb94e3107906de7a8804500e23c043078f470c0a0c94c6597992916017c16882a71a8e06dc2958e50836f11e4926981304aa241c0c4414fb196522c3de896c80e35ff411f8070812f14141d39541263a0ff431889a5142901c67a880450c1e18343088071029e592c7808f371e8e3d5c04b83971ee9053e7808f370c1a3dcc3088f150dba3c9c4ea82d1148501c6bfe8f51008a1b74307860d0c220914038816d14963c546aa8f271ee6351c7b886a70ebd052e3078f4680e33c0479b86dd0c1e1834038814b05ca053c1038479036d0b966a586a71a9109160228f51048a3cdc30782e5149605b2172c60722321b743068f731ee2320c14fc6a70a21098664286a7190d09167a880450c1a3c04038814b03d5081e7a586a71e91052e3078f01040e052c00284e50a1261f43088f150ae62f02103c6dd1e5e392429280050a1261ca0f5ca411ee5075e79586a71e5106e61308f3a836f0f6c386414f978a1a9c5e1414b9e020f8479b40718dba184478a8a6d178101164c7814f00e20114025814b09de0a3c1c682eb03ae009c0dc81b7296e091413382e5040e505c14f9593094217c43c841d785d6164415085bb0002549c8da83b1097215a4208414b931e1664022404b931e011414786e500e101160f581d7051e01c40a7898f1ea2052c28b802b2a521c1c939826900be0b9c31996212bfa011402580c7019e0eb42fa91b482970a3c0f5814b029d11de29584c683d7075c147814f08ee592c425872f03d511de4c7814f00e2148423b83f1270650f42eb846d243111de4c7814f051e149c5128f731ea211dc01796a71eae4adc351888b0dda220445f82d10b7a131c0e38529172911de509894b08ed149e4c7814f051e3d4439782d308ca1bb428f82d12d4e261a290c02f2a5209a402f84351249146e54681eb9eee1aa47bd41d7931e053c038828f03d6075c1478f5109de145e28b96a71eea3d5c72885271a8d145e4908f4089df08fc0a744d98e4a4dac18482a083af263c038952924e6076c0eb805f04d20b9c249c38b06325d041054475aa5249cc2429745283e51220f5c02f25fa4c142eb847503d61254235930e88eb00bc97e93050bae24d434f862308d60c32230c84510ae232a147c14f00e2197492041eb805e0c3498292fd096a5b62038d30b03d601c40a7898f051e3d5a0f5d30b1eae053c038898f05d6634cac8950104a2298c0f582a514b600ac250874922ee0b3c1c4878304e6573a147c2eb03d613ba03bc2d1246901c6985807100ee053c7ab814b9536141c0b6407180ee053c03885210212054a038c28f098a252c4c7814f08c20a3c262847502963d4403b802f10964c642498a8b02de1bb416884d907e24e0c038976089b34adc44987ef09b22f0c3168b9489b34ad40e3892d1ed5052e017930507de) (ReplayFast.packedGroup 6 0x514a34fc4c50d3d1a8e1ed94008d3f01ac07693608cf31fe440397828c47486c768406b81da01ac074981d1d9901ae03580ed310e149a23fc3db28020eee3f687f914d501aec2b806a823f163caa0406b80d6047c1dd847f0c4630dc0768c390b1e45dc0728c328c47086407693750c46070c07280e90d1e49fc32686792faa34b233ccd150ae63462311cd7f0b1e45dc0728d1688ff35640768d5d0b1e45dc31143bb80d60eec33c869f01da11fa335c21b0cd511fe072825b0d4611fc9df46a399ca60f4626469f8cf201ac1dd839701da03940748ec90b1e45dc6da4679877601ac08f88f9072e16c60748ea08b0f11242d884510b0d01ae08f865b01da01ac6b694fd1b0618ee32d858f0ae65504351462381ca3442035c0ed0c460eec12d863b00d62d840e0976b01ca11fe3fa910d08fe33a4bea8573189d01ae03580e501d2305cbea8b7c8c77047c0748c6100d62ffa311c0ed0cb60eec072863b002a47fc97a94fd08a216c42248587137e066c71386230d7518ee08f85988b0f163caa0946102f227021ddc0ed023e03940748e8720825f546ff41798bb254120b3c21b1451047ec2b811e82cb0f6ca00879c823f047c0b3816501da03a45b386791b05047e0b380ed01ca196c31d81c107b619e43ca884710760eec1ce839b08e21394219842d3152000c2c3869f311605640bc811f021e00fc15387b70fd25e4234fcc4b00d637ea33cd461281a147c272957a8c77059429ac0e9175107e60e095f707b6609a0b2d85702ce03b431d86c902ca14d42c7865b09c61384c0180e501d2147c29984e52eae36d46348d2f245a086412d81f90d96115434f416582ce03b431d86c90cf2163c0cd865b2862138c27080e501d2000c003851f09ca5d5c2ad83b31b6a1de42a28a3b0be60592365d24d077e0b4441e87a5054119e60748d2d04b63b240e1976f072e0f649df89bf19da1fc433c887d224a33aa364c63b01da059cc3c9461281a03a428f84e50d1b5d5c747463b8c760e4432d921a8cd71934223d773088e4b5a31dc0ed02ce196c07280e90cd634b42c794612566503400180070ab64ccc1d991a30eaa0c6c31d868d0766292c68d466b81ca19ac0b3865b0d86163ca3092b3281a000c003855b26660ecc8d1874d0eaa0c6c31d86c90d1b136434646c98766292cb6586cb1c621934a2946c381d203b476646bba1a6436c86c864d0d4e4b5a34fc471318519ae07480e501da059c32d869f0cd63a342c786a38ee64cccc3f466b833619aa34fc0e901ca0ecc0cd865b0cd661e42c7946125665034999855b0006001c8d184d90e9a1dac31d868d8ef2190a335cdab0022188a321c0512dfa19120b3c0ed02cd18c6089820e82cb04040b2462d84b611fa311d88b057e248ca3385b506420c0417645f7802e1c4a2fac01b08a64f34aa385f70759171e30690a08b830184286892e8b7b5ec40024521802a5fea1e3c64d11bd059eb2881670a42183c1e3806100ba018c29ac5bd26b90f1e30983c730ae17040e18ce921b64104a9887e921fa448c76643c7b0ae170432d9539072214d421683c723de1a3229ac43308b2410483890d3043614d4afa8c168b83183c86545bd99d241041cb8d828b73009490e452182ce1492243d4610a4214dc29884548863163c2dc865b0862548c1e284872c7d16e6298960882cf163cb28865b2862138c2708003000e13942ad85910c26183c1e283c312ba14dc214816708aa5d0c2198773097a14243658567054262e416881a30ff220e41cf859981d23a922c8c0e91d6915ce2c784e309c2156c32d9431000611444bf89908a6b00a404f4521a81a51842c7865b2a8a14dc290452985a25dca293c0e91d9914960748eae8a43265c2d9875313061d3228bc0e91d111336326984083f3096c3b98753062207e4401880121fa45149d992ea887303a474943e181d231b21cbc2192edd0cd60748ed685ab070c1f188772762489a11fc8572b0106be04297fc82a72894042c153010a202c7288245033d054e0a980851ea20114b53861502963c0448d8f1482a73dcc0428a7b1ea20214b538f7302a6052c780808500e201147a888892212222c8a2887f221a215441f81af1e6e5f54397823f146e0b54bea888b107e442442a888910fe451430383350872005493f945911960f84272911709990cd65bf93bd17850b561f193571ee108fe04280710e5e3c040a580451ea2071cbea860717820054a2c84e5047e10e446584cd222e1ebc1f0423f9b923d2415592c4835f0b547a3415382a60e5c0224153810a052c78081c3035e08fc7bd86a91eee09140a9423f810a3c040a581c3035e1ab45468245066906be7a896a711b5053e0148a84810b3d44022808500e23c04274823f0c0a0c94c65979929160bf40a786150df23c2c3a797d50f7a0d24167414faf32522c17e98cb00060c9430293790692053c8cf81af071608341168a212f8e3cda0a7c14f1e1508fe11f83970c32181419298cb2f32522c8cf805b035e0b8415391a3041a242c3aa8215071615c40c4822d0fda1fbc477885706aa5b9464044e9810a3c043c0814a882310f49aa96e4872f185c78a423f8c2a3c520dccf150c2e3d1a0dbc4712ca64d9a042c085047e3cda042cf51008a021436e8615036e3c04038814b03723c9c78a8f510c0e070c46d85211ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2492347c781027a3ad43478ed6926b3a944048c6c8d1f1a3c027806b035e31b453b98b4925f4cb4b4c853706e51a3e0e1804f0d1e293c749486390c63b32496c0e51b6924a63299048924f32d488c8bec8dc720cc371888a8d1f194c10c868f24fd24968848889221a45143d749218ca6409a0f4c01103d2561248dc60f0a6e26c238bd4db07f61c5a485c0eb1751241e48783398672389a3cdc6530f3523ae07380eb16f9134e445913b107e134c1df48df899e135c8954779a1fa4514081413d827a23acbea806b223e06ba3a9c0e51b55171e10c898d309904f609e852580d616640d7413d809e293c09e44bb827601ba09ec06b035e22fc475813d009e03a425d83bb175112ee074839322323a4c4658c6c8777067409fc845107204fcad9419d83820eea0a1c2d1054a0a8418882a7033a443a09ec04f149e013c292813d083600b4307986b0a76262c3a9806b035e22fc0a184bb217603a4753884b1d5112ee5f38bfd1805050e20d81430382262c30790bb01d21de420e8ede8837183c5189351079d050e307898b01d212ea09ec04f149e14943a9806b035e22fc431804f02862fe481081c1083641bc09e80e5198229dc7054143809e218c03581af182e03a40728e8d0286389c53b8ce88a4b1d4c03581af117e013c2928a4f0b8e4dba43ec0e91d65171e43e8c09205e427c329841d109642742e397c490fb035440f452590c601ac29281ae8287194c0e087a7028621f23a9c863009e237c48394db07f620dc8388717890a183c1e7853b272216149b285b306a21c5cbfb43518e9a0d443a9490791be01ac9b781ae91bf013c52788de91f3192c84e48df809e237c30794db07f620dc24288eb13160f3c298853b0b0a4d94477c4d9018923ae431806b0a4e06ba46fc06b035e22fc431804f01d2149474483932232318c465c2e507be21f2460ca6d174122fe035866b035d05260a491d8913700b49744899871a4562066c0cd0099220e0748ec490fb194cb72885110b245143d587ae90f32e6c88c8c5e90c701ac410c0ed035d04e6202801502711fd68a38d7e8f0301ac76046cbaa420d44b65404f80d6013c0d7462da5de43fc316469d81d63b0209fc51f1696562a027c04f23110356916981112460afc758404f809e1b0c88f80d50d3a14d40748479027e11e40e086cb2faa3a1c0e088212bed1a7603586c3009e447c06a853503821b2cbea81c120721c1cbb587f90fe245148348cdd07b65e4400b8a9e84971974c65948b064a5e64c25805b140a1fd206ac0e9223e013c361806b0d3a03543c0824a8fcb0f940e0912514ba226444d82a70bd2000cb9247819dae1e043f28e9290971a9c53646cba9161b2cbcc47e58ca61aea125cebd0f02092c3d040d58d3a03a43e28ba50f0203545cd47c581d22e8234ec0e92faa1a743354779adae3a1c74a969b1d2228ac74b86a711b507fe32981fe8d3b3ad44c5860f1dbe5b5c752864b083a3a4a25dd6d7174e2e745cd938f08390a0e32587c48463183c4c592f307de08c428284f9061a278434e84bb26264d3400092fc841b36bc6de82830a76184c9c1404f8fca1b0cc65805b041a148cc45815d064a05a402783b300d61de423c82770fe9200e07280e91b59083636187e529165e6417e82d1054e632c02d800700060c9432e91df03765d4c05294d904191fd642589e70276299a3f2c04f0ef211e409f84388f8b10ec898851f22591de6035866b81d23b02027c04f0cd6522cbcc82a705a2628c19a466b809e19aa141c0292a8a14ec14196db09bd19ae035866b01d20cd4b4d87951d2519ae0748ebd1d16092eb3d879481ab194c3ca404f81ca1b0c02787c50b21013e03586c30cd6066c2c8802913160feca6d883708e214c429d85370ef2148c9be85ff00ca1f9423680d503ce0044027988b1476092c07f80928ef304fc0748daa8cd719ac3bc87c58c1e5b5a19bc0e5066d19ae3bc898b0f4203a43358ebe8f4303a4745477981d23ab219bc0e91b6107be19b892728ce07bc3d09240847f08fc3bc44f78d5e559a0a0c64b09ed04fe12d87f50f8a028c09f814122cd1fd6329880310a61fd48b7486183861fb43fc88ea909704fc09a8a1c8f2b096c3ca47f5828656023f2c00f29b620dcbe185d72bb51e560e19453277e0a9c8b546bb84b61aea3bfd14f2c251de632986788eab03946fb46cb85a20a9c8ef46c98c964a7a2c3c44523e50c6e32a95210ece2bac18d83252fb101ae2c3806b1e011a7e0728de08b0f01ac223c0e91cd10e5e32d83912e3d01ae1cb988700d50e5e1cb981d00d71a7c0358f56872f1a7c03584470d923d5c6a3858f0cb6105412d839718f6138c27092b30b0e147c4ae855b00063cfcc6189e308e25f34559915e872f163c32d839709c61384959855b00063cdc2c398c313c65f347b046c9888e01ac34f87550d92163cc2b84e11e3a141c534444780d61a7c3bc84471eae351c64182190b1e138427284e30a3e096c3658471318610cc8f1839f054e20cc15090fd05a24baa223cf571a8e320c1cb82191ec2111c4c58f468ef301ac34f8755307e3c9a223c4470c9a3da23aad8571e411d3e0758e928adf0e6c1cf83d309ca15ba3a4c96911251c3632688928e0f08640e0931f2ed51be623785ef092d1b9ea59883c8d3f1a7c98546c9b0ae391235dd16d054e) (ReplayFast.packedGroup 6 0x3b624ead89705a227542638e6d18e2232c74b4a63945600bc30b989705a2119428f896b00960e3c535860b0936191c5314a6b945600bc30b989705a2119428f896b082a01940428a6b14f5278e35489e294d7193c4c14a6383ee29ac5318a66950b063417a838a95071ab4364843694f703a45354a719de21aa47764a6b9dd229a62638ee694cf038c71b4a63898e29760718e3494b703946de84c71b7529460728dbc9083038c074884081f703ec7af4a4d8d5a3682524cea9098e3a9a523c6ad1ddd290e3568e3c948339fc99e80e92faa3c2a51bc0d5267d28be73d80e91e211c1626f972b302213f439494a10e0928b622d83a8895b12b47414a1f8a1260442988a1e94574cfc24d841514530a4404246c78d8e3c6a512cf1901d23a0a50fd467057e59da2e9c4df2c8e0f220dbc1b722750f462e983d0943b3f7c3568fe09437286480c86ad2035286635486a72039284e7c786ad1f19280e0e3964093d73fbc3568fec93cf535417649e3887a222489391032bc20e6a4f0c21923c927567358e95126e31ba4e3c64b1b211f5e47288888aeb194c5fa41db9c8636a2025c04b03b614f659d849b1be1076e307838f03a6566c017853d036a529cc37837b2eca182c0ed85750c7e504c15a96f48697006458e4289887a4c5a0a5c43d069501ce1c78029002601cc006404b8c3601944c5828912d6052c02589d5138e39b43eb8e6b1442617c72d49d5931610541188ea90fae3a9c510985f1d0d271e025814b12d6262c2b587d714423a4a025c4150c1e012a0a5c4650a6e25ac4c5802f2b361054307861b13aa1f5c26c9897233e052c17080e51b6e622c29189c693ab1054025c0e90095272e10d87ed100e061492289a88513186c032898b082a08c430789cb01d239f472c96d705120b4a4e5c41500950fb630783ec835b074c0d6499189f226424dfc4f913c502f64ae80bc8ad7185c2b546e58c221b9220ec6530839267617f8a1a811b006c046499983ea26fa4bbc5fd139525d622889f08de314144ce43ab88a20eaa319c3190de10a2e14586328a930e1c2a448f593326012185c30b2f811f9e2f7897483b7076c39146c58cb2084a1dac3b50fcd0b1636282c4861b183c1864449889225da2bac60f0ae9099e13388f4808f130402349c389f24f7a4e0d47f13d51bb630b86ec8d23195c3484695a33e1a524ddd89f09c526c62e7921292cf259cb2649a58c1a2a824d0c5a91431265e228979c8b0318542c049178dae245a4cac3930019209e32f882689b719544e1412789b6049a29ec6110a790d2e327966280ff0d2c03f49938892280a48dc5af2b5d013e0bf804e82e305c4bef44b18a62246a05ed2f30c1e12c41868537017912c630796f7096102f64c98001017a4bf24c9c3ef2eb64d324c7c60f061a265498983890e4918d631a8e84931b193c80b49879cb6038c6ed44959a4a038c688406580ca1252431c0e91d1d125620a833502950b4e0748e7080cb019424a841505a51b1e0748e848c6b038c6fa44ad81c637ca24ac41512d6218c20a814b0c1e10541c980e9092a50f423894c9299613842728983221621448938ea5165e10d224ac60f01d20e4c1e989830afe3a9425684359d264e7476f434f81c638121a1c0e31bfd019620a806505a7052c148c0e91cfd0a26329841d169909ce0748e7c839703a473740fb81d23b52032c415029618d430b802f312e0b9c17084650a6e14c44b581f5039650f424a94c908da12dc25a94cb09c201944a5942500aa07540ec98c905460d0c2e24065a996138430b802f312e0b9c17084650a6203ec21a89350a3a1d8c9be868900ca1dd41a7809281f7185c017989705ce24d407d981f04e60a24ad040fbacda03ec1c382912b41072e23285310c2e00bcc4b896b082a052c31a925b0a6e072c4a583f50bfe25d428086cc8397072c30b802f312e0b9c17084650a6e14c40fa841505a60fd449a85ff0c731d8ca0489750d110b4e30b802f312e0b9c232853112d607d420a863905a607da31cc6c71269072e31c81ca8ec7508c123824905121d8a4bac5ad2e861382363c4130bf625d4b3680fb05220e1c3634975882617ecc0f827305121b1e3ba95348c6b185c017989705ce0b84232853712d607d420a83930c6a0f0424a94c908da12d4a6584e112ea182c2ba86410cc21b1c50d94230d1125d630b802f08ca14c44b584d90ae918d620a896b0c2e00bcc4b82e705c2119429b853103ea0e4c1e694db07e657242ff940912ea182c9b285010cc216b436a86cd134218d40da8b1f0d1125d626c8974930703a47754975b12e0b9c170911f02aa286c0da96f50c7d25b63538fcc92c739b40718de2929757248e181f69293038c71749358cc2476a43cc0e91cb1218e017861710c5076e392936b03b66122258d2e925fa141429b84b10929218e98292fd0a6e53242368495096a27d41864861898e3e822b1c563014e0f2a39ac48525fd1a3e65b911917dd0b56657911917cd04f662691191719013e027806b012f03a40d7404f90c61a3c09e804f00d606bc76b809701ca1cd440988611b72141c26f851f05aa2ea4012893490c3204c7524735838659ec39a4097949e0e4c74580e51b56025c43c82d510c2147c41c84df09ca141cac58e86812f21844228839012e5f54743478181ca383239ac2190e6a)) (q (ReplayFast.packedGroup 6 0x1f345588ab51d2604861388169024219443ca80e91eca1aecc3680291779048655b86130a7661b4aa284df0052160c2c489cd0e0a63544438c011bfe104c260888502425ffa55bc0e91e552ad63e6802f090e012c51286130a7655142c48705267d2ac62438ab3156a3a623f2c0e91ecd1f369c3802f00961b5c3e6865f2d1e018c18f84e715623b5c72880e51b72287c9be8ee70fca2ea2558c4e70dae03a416b8f6131465b1c153821505425c34ae382ec8f9b2ac455b86ad0ca21d24243802f0f9a39fa55bc487005e1f345588ab5a1d62ad424396a10f292ad601784871d092ac6243802f1d261f365588ab30f9a04923c5d6a32dba1e2a559c0e91ee92ac636b8fdb05ae4124c518aa7854e0a8455382a2917703a478e402f890e012c01798d311762a467b98a3781d23ba245dca37005e185cc4b82e705a2119429b85310a3e22ec7758ed70d5a3a4c72896a1062a29a44448893221e45143d5893704aa48449238c6d2cda085476f84570cae610a51bc02f0c2e625c170968f04ce516a45dc61701d200bcc4b82d108ca147cc698f751e4e194445d80e3143e3742243c04b28c2013c5489651078a630c51b848695572aac7624aaf9cee038c6f647cd8d5a0b5c3e64aad81d239da555c0e31c3d2aa635390c4954703a4730404b809619ac0424aa181d23b1a545c0e915152a766e8801719052a661f985cc8793184c29d95452caa137c2c494710792221c91e4a97b0ca18fa54ac65120712a4632d91da951739840278e76950f185c01798972cc20b9c49d4a838bf6569c9f44a7b85da475a538caa714d70a84a6b82cf07020c9a122c0d5048928fe2718a3f09bd0406094810114c1298e6d3804f1b511c2e3b3870a92d74eb415e82a306ca0bb41c297472dbd10d64b58da30d52367a025c4350096394424d98b494b703a47b944358096126c21a4a5181d23a42526c0e51ca5290e77392c51dad174e0718e35258a38aa21ac0e301d237421e8d0890d524232034c6a720b501963538a428097012c032804f1cd21054025806501d213a2032c065149a34ca032c0690c26105403283d08657194c327902a80e3193c827406580d24bcc02580651d4a0e3c30987630a761054195843b00e2578c2e98835221a10d4b388eea949b01a420a861309dd291e20a84ee80d301a4ac749778c1e13ba4b5c6a7149925266f0878581c639a2186ce971cda1e5476d4069861a01a44b58a1f082a02f4042430d80d225ac50f804b061a25243af8e690f0a28824a4c75f0f0a252474c87951db925263af834f0f2a25223c2c78512ed0c364b58069082a1cbc4b5804b082a02140748e69082a59f41868a338d5a3baa186c8db061a070c7504a2b94ce3ba24b5c96b00d128860718de492ef22e44b48e928f0b0b5c356878489df03a4277496b882a019403882453169019620a806491bb03a473640bd81d22942034c0bd00d22374736804b07db0fb477641098c9e43da05ec1090179111e22380848213105446e8085021262d205ec0bd11ba39a205ec04b00d225ac3af80bd05ae1d7c23688db1126070c4b48e8e8ebf194c3279056817b02f4353875f249e070c82440bda0a602f43ca86ad21d925ae0258069082a2374b3e8ea508da0c3246ec4150ea50fb676d8ef103861aa446e430d94da236c28881c318d228cc5d240bd8ebe493c0e1904a80d31054034830d07da02f2034c38f0c1e1d8c03447898d5238fa3c2c75f06851d8e323860a80d3012c0348ea51dd2183c1c7846d1126180c4b4883910ae189c21a406980961054307819b01d201a23a0ca7108db1a9c52343f783e2416c353905c83e31ab4354905881f7193c7e440bd817a0c344bb9173096a263a06bc5f90be214c41fb406581d201c2025c04b1456185c017896b08ca625c29882e705c2496c07d806522a20af4c4882c905461b3c0d687410e0627e2032ca2b12d6012c07d841500ca07c42328531143e26243c284650a6e14c453f8a3103aa17fc1fa80d700a907c623285310c2e25ac50f8989005e625c17082e70a6e0e3c9ce876303e214042ff83f5287a11b425b84b50d1201543b781d88ea703a404240659456185c02580fb041225ac50f8753289601948ed86470f123ba45d484371dd639a41f286ad038e29f23c4c0fb14561d4ca2580650c2e012c104896b143e476c323896b0f12299a496c0e317251e2621b878901c637823c4c78911cf038c5c8478987ca038c0e38a7d0d5a38e23a9ca2b0c2e012c07d820912d6287c20a87852dae06bc4318789086e1d4c20e80e51b4d1e260728db68f0b10540428a2b0c2e012c07d820912d6287c01780e91dd23b7c541833581ca36fa07dc0fb145600bc30b989705ce298c20a838f23220b8454290bb05a2119428f896b0096126c19a878914b61e123c4ca2b01f600bc24d8617312e0b9c531838f23220b8454282d108ca147c4b5804b01d2105485d88e6866b28ac07d802f0936185cc4b82e714c610541c7919105c22a1485d82d108ca147c4b5804b108224b43c2420585c20b9c34a8789071503ee5158a6301f6185c4b58205005e625c16884650a3e0cd44318ee92d3629a2431c415012d0cd620a81af00960cd207dca631456185c20a81af005e625c16884650a3e25ac51090bb14f628ac531896b144210540d7804b01f6218c0748edb30be) (q (ReplayFast.packedGroup 6 0xbcc638033071e0d5403883f30a4b5a5c74543f3809e066c55387e086ab224c8b083550a223a2c992903486370c6c017435598be4c9449342d5820200bcc6382d5204e3e7c1f984cd0d5a0d52266ceab20fa332416b978c87e71944843435591261fbc8b083552c3a41ea1aacc61264a330a16ac1010856054e02787531cb901de0808033005e02540a982d506aa0fcc87885251f8a01dc35686a71cde3f3450f8a2080ef087c22284cd2212180c27287bf221a224441c84df2746584c33a839b0a3e0c4490f82a50c3a01da292d0f1005e00b410c8525088a107445886670d5a139426f84e10a6214dc2b380610912221c2e64567a1721a647634525843243c429286ad21ce1a647724525a4fe070c87243f39f2e4144113848507e61ab482786991d311216324905687e7089c22293d70a22209482790350eb20fe48254355833610ac02780852f7a631410f83f30d4e2a2c222804f03360d543e180e9223a39ac06a8a6287e7066cab38a8a85ab054c080852505aa3e7c10c84850d5a194445883f2890b3aac34c907c87e741e484081c30d5a49fa16ad02320563a1c7c8902503861ab41f94153820200bcc638033071e0b540a98485192e18b467d86510acd18b620e862d0d5a1a9c67183f91a0918b61e381c319e5159e678890919f512164938cbd0d1e32340e186ad0c92236a0a9c42b009e054c0748c5a85ab31846628cc305aa323c16b81c30c9a013c92786ad1991040601798c70202183c3cb883729b610c438b8471090a1f9c29d8ca71fd23ff4307838f0c16191c2b38f89087a0b9410c8a5909ca247cb278a1a8acf28749f0453b87f6536c41b860f005e631c016989708bf07741429497235a14ea080c02f0e9a040418dc0610cae18b2080c74d0c723ff43a68639005e0e3c08085b90ace0c6c22f88cb010a03946ec445f9bce0fd6072808486373f3c7bf865304321bd44f588c682031d3431c8003010a159c38588050ca6040418d8a130a210c6e32982e514b2139450d8a8109bd0406329843d005e631c465810107ea14443538f8b000a0c6c27285712ea904067c2802f318e287c0808f8b054e1a9c22f92c4900b1d3431c8fda8e173f3c7bf865304321bd44f597811fdd1bd610c89250caa1a9c552870b1fd5159e017874d0c72631c65343f5805e631c01686f528125ce423383f50acd18e6017802d0c2e1194c4b9749297e10c429b82e105ce17ec31c474d805e631c1c7874d0e6a225c03098870b721f348058ca7131a3f6c1fc88a11436201244bc02f318e00b47e98c9f1ff63e0c7f18ff92e2a087c326866709ca4f5c26f84e10d5a1a9c29890031ffe1614552932f01aa507c50780cf07ea46b4ad180ae8e6b00bc30b88970862018424487348e9b00bcc63838f082a225c3a685b912051d3620a8897005e631c3a68415120702147f48903087a25741aa87c3131a44746f8498d843e089c7be495d9fb2232c7c34897805e00b41c7861708ca625cba4843105c20b9c2fd87e7071623142c287d08f1f6324280878e8e9b105450f8897005e631cb198fe9120610f44ae874d143614423a6c02f0006631c2918773020210c4302984b054a0c4419091a30e9a15c4a8d8ad11fb90406c45852302ba043c08085b492bb3f647c3900d0d4e2962481cc99194a107464548978c2e476c21885230cc119c6449916105ae448c338923488d700bc02f846b005a122432f94c127ee217c2c4846f110f033c1b9445f87be45020ccc019033108c6118845e81f703ec7d9462d805e00b4244862c8f9f26347fe47cda016192480b446b913200ba22fc60f08d600bc01680d70c1e1aec1f792e925fa270c1d4845f079d1e5e017802d01ae183c244928d273614dc4dc407180e240d2316c42d27ee4b2c22585890b9a0edc298968c885700bc03084890b1e0b1a1fcc3f9085516de9e186ca886300bc016862c87f31814017802d00c212249fb885f085a10c42c48373097a173429884fb07960fe42b483b72596273a215c02f00c212249468537135a160c280842b0b6e596239ac58313691c16329830c88bf117c4c7462d8c5a61aa0bbc65702ed1aee01687348c5b14dc298802f141a0f3a2e3c43d0f361e5c2e346219f623f0c0a58c948a7702ac02a402f8a76394429d802f0936067a29dc02f090f126c88f42438d0a1a04121954e890318848c3441381ca3d421f9c2d712050cde19b8f5087931ab455443978d4e3b0a0a7c38f1742053c63242c9aeca2a148a882c90cc206b4381430d952a4302104c0e91ea1012e1048505263a1bc42988537078617fc51689dc805f00bc02582719326257444b84e2805f563c0179394824339b40748f04805f012c1c7802f0c1e4ffc09041679ef63db44668f768243012c017839704e204840b38ee9061a3a4c87889691466224a0b3c30d07922adc87883f301d23db407181671baa1aa4a2b8f7687e703a47bd43c9861a0b5c092862d0f9e03a47b7430d8cae618a092c0e91e4d0486025802f024a39fc232959b024214dc2ff85cd269662da138c3970c1e14ecaa284df0b062734c6a88871531049609284652b3603a429b81210bfe17349a5819e824312041f9943c805f012c3e6802f07922a42017c04b090e00bc3e68ab1156a048413886510f2a0c34c3680290d762e92186c651061909c60258487005e) (ReplayFast.packedGroup 6 0x1f403880850f9e14dc02f86c70d5a15fcad585112276495c219847106e6159c5e883cd0c0a03a462e8e7d04721a1203ec07700e2021403b8ffd005e293c03b87cf318e01f435681018a22329a03ec02f149e0e3c02f85b901ca37d203bc02f005a017c4ca848928e2238418d968f0b12036c1b9974d00fa12f4235873a80e300bc016838f0c2e1bb4a0f8a8e80d30b940808069005e00b4307986b096201dc0cd8071021625243cb87050b5e212c53686ad09720cd472b44b9805e00b4307986b096217ec3f382d701c615b471e82a707e6483c15142e5820201a4017802d0c1e61ac258879700ee01c4017802d30d6066c085898717e240e40e0875f11b61ab470280e31d310406017802d00d2183cc3584b10bf61f9c06b80770336262c20d85230b0a228426c87d1064204020a9ceab010f1ab4536406980e201a403b819b09720fe427781530e0a171c17280871cde1ab42f0408785ae021c6f086ad22ba3f0a2e3c077033601a425c83f902a61c142e38a6d0d5a18822e3c07100d216be4738ba882a701c403b819b00d212e41fc84ef02a640e43af8bf114da1ab4702904f12ae3a621fcc3f90c3913be0348436899b1ab484544b980ee01a4027842b0d3e0212172cb971701054e6ed8bcb1f2a255c72d406980ee066c03880690bde17e42fd85232696058c2e6810b2bc501a6038802f14ee287c03b802d00d2138c26f89b109fa12342ff83cb097227442ca804f02a613341724069805e00b428f85310a6e283c2ff806900c227a41aac4bd06e501a6038802f14ee287c03b806906aa133438284ef0b5e171c2f0c0871cd1171e356896c810f0b5c043924e8b5f212c53686ad21e913be2668bd317520b5c2778c0b04322964b6386ad0d4e43b2266c04f010a171c3538c9701d23984b3d851086ab066c18385af009e13341aa86ad24fe331a2d7cf9d1cba1fdc7d04069a04e0b940278cb920721d7c28886ad00d1058e2fd802f005a29dc281934b076e16bc00185e080ef1a3c03b807102c600bc016860f30d612c499f810b8bf600bc0168a770a064d2c2d785e10006042ca6b82a501b6020c19380ad07060382085cd29283e042c15882ed07060db407080ac8d1f01c403b802f005a183cc3584b10f2e035cc4b848105ce03440aa8667a23e0212310ce3901c63baa2dfc0e906690fce28082b90da9058e017802d0c1e61ac25885fb0fce035c4c5841b0b0a148c26c86fb0fa20c84068810194f60e243c1947c81a3183c016989705c226741c582652cd901de038802f005a02541c780d102c601dc0808bc91f1e3dfc7c28a131cb219441f2860326ce20e4272948509be1384219853707e63e0c2c189e887e7144407480e3191616fc8f78dd8820301dc0b180d100e200bc016838f0c2e119416a98970a3e1c1416883f3118a0404017802d0c2e625c16884650a3e0b5404284470b8e1a9c263860310ae18821f9ca1f12910d3e6f080e31cdd01de0b1842b010a21e421580d1010a058c017802d0c2e119403b98970a3e0b4408085c70d4e0d3c1f945c781d239aa1f9c02f079e0164232851f00ee185c215802d312e0b440428893246a03a44ef89d51cc904067ce810110c1058e0688071005e00b40b180610912621cada83f906360b547f490f11436224c3d587c3111200bc016837301720fcc30e8a772016171c22293a28c3b29c445043f397ca2f845d9821b2421058e0688163072e0fcc51445c79952239465143f3805e00b430b8465312e147c38282d10ea60fcc5348ed687e71d4c017870508ca14c40168617312e01c41f985c71296071c1f28a7d0d5a31cc3cd8ec6888f00bc0168617312e0b9c17084650a6e14c41c7805923de18742318247088e2a0ca5f87e70d11171e017802d0c2e287c5c8808507e62d8449b85c711261ab460845c78c2e171a1f9c02f005a185cc4b82e708ca016430e84470bf61f9c3c743978ea63a920b1c0d100e20fcc04b83971cee39ec5cc8653083a0f940e38e7d26ae19540b18e80872f00bc016861708ca01dc1e798970a3e59ec02c82d10c5a232c1cb89248c5b31a42638c6e8c3b00bc02c802d0a6214dc50789c50bfd159e017802d125d13be5b184c716b90f3e017802d0c2e625c17084650a6e467c0b58531088e1a541c5829d06921bec2c2932f30e20f3a223c02d04ca0a2cb3643f3805e00b408080971d4239cc30b846500ee625c28f82d1149101de017802d0c2e625c03b84648203194c83440d19f2e01c4017902701a2621c1fc8bf102020b547eb8a1d0fae3f7216ac02f005a56d4244861708ca52f42fd89ac8203191c8d08fda81a31d4c74940779462034453f4071820201c43cb8447106e00bc38b851f07f61e5cc6380770e0a0b541f986ad12ee3baa1f9c7970c1e0fcc52c86711d810fce3388c6c85ab0b54356908685ab1e5c03b87050c1e19c475240778f2e183c1c79027197240e43b185110d5a13bc74c4071820201dc16a831b00e2111a1a7c6531f650b9604b8e5a80e30c6c01798c7009e01c41aa834f0d5a1a9c1f982190ace0b9421e84e5123e1384153857105460c44b3f43f398e6341450f80e318ad0d5602786510ca6338c10c8566869f0c6c44987ef069e31b4b0e85111d790d3e449916105ae12646798511216901c602780710d5a1a9c74c905b143e0d3a038c04f0636)))) (q (q (ReplayFast.packedGroup 6 0x3a47768c711de21aa4288412180d2013c090414b81d23a5a0a3c02f1f1a3f7c8048cab2032232c80098870636286487893d7201d04060349084819b01a450f8a2a80fb18e439a4069805e00b41c78069274a01f40cd80cd00be01dca8880fb0a6214dc19e838f005e00b403480cd00be456c17a93a500fa066c0ab807701f614dc298851f149e0bb41e18723150617fc3f3940929060d6c080829f06d2267c7a88db113be051c5224101805e0334527807701f614dc298838f005a01a402f915b00fa066c1e18a830bfe50243f3948306b6544416b81010792302c92781c52169040603e802f019a293c03b80fb0a6e14c41c7802d00d2017c8ad819b07862a0c2ff94090fce520c1ad851f0201033603e82ed00d203340cd802f005a183cc3584b10592126c1c7851f0f2e4e940f083370c16191c0db846d2212222442a9127029610440728c58829736fc6d2814b188506de305864701c6019433880e911120f4c1448c4482030bb4017802d071e01a49d2807d05ae040407180650a210336066807d03360bb4017802d071e01a49d281ed093606dc1f2851f05ca0cdc0cd81ed083506de06682ed00d2126c03e819b03da10ac0db8f5101d22e8475e8db103c63b0a0dbc069093601f40cd81ed05da00bc016838f274a0f34b4d802f005a0a7c28f84e309be15c427281b72eaa1a9c637429f86d210c4072829f1ca510c614f8dba879b00bc0168069019a0bb424d807d033607b416b84310a3e138c26f959d0ae2139499683cb08e211ac3298929079a51ac5f8446b884203a407188552286374a218c2d71082194c07183cd970a3804b978dfc8203038c08041ed83da0f32066c07d03360bb4017802d071e01a49d280730026033458e96d109360f9428f8337083700bc016838f274a126c3af81df08da14441b4cc69188631bc31684f327624b12080cc4d098e314a03ec2ed005e00b41c78069274a01f402f80772a2203ec8ad85310a6e054c080833d8c1e12c49ce85fb059209be13783b68203293c3e783c31506286c2ff87e70c065024a41883902023fe45ee97152909054e29b802f071e544401693a50c2e09a437684752e3649aa03ec06900fa00bc016838f0936183cc3580d70c1612c42fd8153267d0b26280871c80fb00bc016838f00d24e941b4807d09360cf416483cd07ca2abc172c5370a6200bc016806109125b444db82e506e612f44f642c988ca0b5428f830d05910cf6034807d093610543af833d0a3e4cfc164c069005e00b424d8617312e0b4417382c903ee131c52e8a6880fb00bc034807d0a7907b6017807d14ca07b4271436980d20da429e426f878223ba0f0c02f005a183cc3584b10bf61f9c29b807301ae0e3c9d283291316106c2c289850df623bc19080db07820edc059800304de2a240f043e5805e138c26f8a3f0b0627fcad3831b08dd0f3615e896b275a0a8c2e2836514ad0f0e15e94d312d50cf62718a65147d0bb6034849b086d07b6017802d149e2c7415e93ad1462000c1518365283e283c17680b7071209ba0efc2d710810336017802d0026265458e849b019a4ae4157975303be137cace932d0ac5077e00992b9055e1814194802f005a265429883c323ce568c1c580cf03974cbc99940cd805e004c016838f09360ca458e986b0862464429885850ee6262437d832113ce0a84157838b03be03320a9d76503a6087419e837b0e4a18fc136838b056a504a0a7d76505ce2a1203ec3292eca467c1c58617067901a6017838f00d2293c03b80fb00fa183c258939d0bf60d6c3f3808502a60f340e5814f1f662a843568a6d1815053e527835b00be0e3c2dc8aa300662a8435688930f8603a40a78ebf08d636c20e5c02f149e0e3c307939d03da072c356857f24ae63120f6c02f00be293c1c7860f273a01dc1ad81ed005a0f943568a470d9229b45d343e581d22ebc4258eef01ca45946df41ed8c1e00bc1c798c70b72536c23881ed03961ab497298c483db07b4017802d01d236fc772833518e50f360a9806900ee03ec03e802f09620214527838f0c1e4e742fd853700be0f9425c83cd155912e61ad802f071e631c2dc853b193e3e0c8018ded1ff6051c35688930f86587a1f2c077010a00bc527838f0c1e4e741ad805f07ca0f3414843e58c1e00bc016838f318e16e4a6d853b08e23e240f683e488d7051cb0f43e5995a37d48088335a2421f0c8bc415380d201dc07d807d005e0214527838f0c1e4e741ad833507ca4e4c074815317390f9619a806900ee03ec017807d096217ec29b8085169a0f36307802f005a017c4ca82690dda54a4b8d80ad05ce26745379744866b0e3c034807701f601f4307939d005e293ca6d8471010a0d6c834813103db1ab492840fb805e00b402f8995149e138c26f85a92bc616541e585db272e26c203ec06900ee0e5c017805f00fa066c042833503da0b941f28fb3005e293c03b80fb010a00b402f838f079a47bc34f43e580ee00bc52783e515421ab4074967d11810f961f286ad0c9e29b429a43e58f1603a4b3e8baf1dba070453683e515261b7c36c93b4866b01a403b8085066a0e5a1e6c1cb0d5a03a42888c5a866b01dc335802f318e0cd4356864f0a220f8219ac02f071e017c2dc8a4f0b7d01f6034807700e201f47fe42e58782159a03ec06900ee00bc0168a4f072e) (ReplayFast.packedGroup 6 0x1a5c34044478aca1bf2118c8270b12160c09082310d8910c635483cc882311344bc41b98372054e32f81528373055c208416f80c6007c283816f13ca45dc8df8589022a06e2215c15707d90786031865902ae5494a7f845103c2160c09084f908020ea220dc01b244110461d985052a824c744f285890a8a157c4e743ff8cbe08e422c937b0226023a1fdd55b11c2548c37c43f9896601521f8c25311c10fb694594ff07d70eac4fb849686ff197c031837f070e09d4a2f43e58ba2572c2c943cf92d208fc42387d2879b0f6c8fd43cb8c225f121e2c65509c6138436583510b66574a1e1c02b31a50f0628f84e523d90e961a0832686d3632415043558722531219ed1112bed00060018001313a276405b43358a7217fa18dc61123210bb60ab8451251654941d589f70b9a274c1d484012daa137a163c0610cda0b1a172c5fd08021c6c06242d58ef61d64b3442c98a0e482a14fc60d002a10148ff81390bc61c5448e429b8e22623a144c9c1052a0e1caa7899684e3001c959415788a21ef44f2815684df29ac152423185661c7c27d86d2841b158427e82b12ad907c622c82390d0d07b6228801511fa26fc1d841e39f9219447cb41e180c60eac4fb940683bf0c4448241c585521a1a0dcd47102b2158422741b789fa27ea0abc9f52515051e1ec81472a5905566ee80e31cc50236229808d22a9054e282844913f5052e30c860a828f2d3c9b341218cae018433684550859042e32e93e4821300bc660856b19cd03ee0178e0b0ad63892024c0491395035e21e9290817b10f430b8653017903360dc8044818308640fe40a7912649fc3d581bb014d01f61f8802f279250f42eb89a30a8100a603e80288093215c4644029871e445c01486172a5249cc5478049283e4f2205ec79b2c6a06ec40380a78f6659b204ec463126101f61fd81dd2da620dc1fd94db08be569203bc64f21b901ce90b900480e316dc00240698c9e421a025c7811e6500be017802d30da00bc016806904e201dc118807d00be293c4ca804b004201c40428073217e0f24074967d017901ce03b806904e208c403e802f005a017c4ca802100e2293c02580730212035c7418e6d175a3bc444f8eec80e701a4138802f005a01f402f8995004208c403b8071010a01cc527804b11420c6418f8a7b0712036c40480d708da59f430187c101f6181406684ff09f20e9424683cb24d602bc4e18201013a030407280a68183030472c8da9224239f207dc02f005a202431b86bb310a03842b893f3015d035e0348271005e00b403e805f132a00843a940cd80d209c403e8077005e00b402f8a4f1012137c2708537078a16542fd83b680e301c4232407d80d209c403980d7155601a4138823100fa0084a2c80d7019a0c3495c82a709ca5f1c1048ebd258a3b0a06bc073145601a4138823100fa03343af802128b24ae415384e52f8e035c52140cd80d20084a2c80cd0c0a13e495c97c7005e28e41f598a7227a4f0c22d87a306a1035e0348271046201f4010945925720ad454384f9005e0a9c27297c700e6035cc42932f0ebe174a06bc3eb314e44f428f845b2176077c99f40cd805e00b435d89c330d502f673088c11ced029e5be8a6d1b4d01f6053807d00e601a41388085017a013c34f40bd80e601a4025861c814f01cc99f807d80ee00bc01680691012185c23286370d7614dcc4289c3053600b41d883a900060f041db407780e600bc016806926020fc427f84f9180212341ff89c3079501cebea8069805e00b41c780770c1e035cc358537096217ec03e805f149e4e740398069274a054c4b5826e80d301dc3cb808500d2029c05e407380ee1e5c0348073010a033444140d18f7e587a066c0770f2e01cc03e802f318e02141c7860f273a01a4053802d0766253c0748e6d041a31c419a8ee2814f0e3c03b860f00fa4e74017805f005a61ac25885fb0fce14dc06b922322ca16e4137407d80d23ba40348a6700ee00bc016860f30d612c406b852300fa042cc4b82e709020554068407d80ee00bc016860f30d612c49a585710f2e126c0228069071e536c1fd853b0b72004423880a714765f0c15381bb217e052cac08851228a061c46e407780d228ac017802d00fa017c03b8069071e456c042888300d20334017807d149e01dc016805f071e456c07d8071010a405407483ed1cd901f6034807d093628aa080c0e51ca901f60668069020201f4090819b028e07840ab804f036e0fe460790b71d8a430c0e28e1e836f013c1f68653125a013c53680e302c71e2471d41579f8239b46f18bd529ba3f2a0a3c07d005e00b453b814700c2122418d95b502c627a41aa846e828f01a403e802f14ee048408080cd036e051c0ab8c0f1f6a42dc86190c7038e1aa452f4157805e29dc03480cd020204840db81570109051e81d8cbb20ba07c43278510824301f408080cd00d200bc090988705aa0fe453b8146824301f408080cd00d2048425681e103c6258c46c88cb1555078e01780cd00b20f3c223893483c341347018bf31d2e41647cc81c589e65292090c101019a01a40178a77028e0484042888320aa194c0748eed18e2278c7784121805e00b430b8a23312d01f6066802f071e01f40908061310e16e430e41b7809e23740d7412180d20334080802f318e01f40a380850242220c0abc14b0ca6)) (q (ReplayFast.packedGroup 6 0x1c2410c8a5482df0bac42e82a4824b025c28a816f2b2216049598267024905be52d851502de1d4c2c685150b8a124c092968f00c65c6418c80e91ed2085c1c582e105420ac40cf44938a562acc3568649079a54b40748f271ec22f04b478285092656922e2d8570b7a0a3c1e583d901d23c8a215c02f02ae195c215845100060ec44f889f7137d05be04b8515270a00bc0748f2701c605bc6e845bd805e163ca06981d0cb6518431d94812ea2156c2f785f312a5164601785908b1b163428a85b3805e3ad22c6c58d0a29166e0748f1e8b1b03a40178f46851711e4175828b27ce214412a91452b9e573415043a18c2e0e8216ec2dd1d25148615285210541161e3548ece8aeb03b4728426785d6185403197190cbe16ec15082a50612099ca2a95ce82ef1ac40bb456b8a3e1cf2290c2a70622496228ac7d90a1f03b4bfe44f789ee193c2ba44f7982219445f444bb81ce315a249c2e104cd12063248eea88834b1c82f43a5af4627dc1d2441b81da41021f7c83b0ff90f066b086511b390dd627f858f28c205e44c842798e221b3413c974685db0f6cb9142cb8ca230aa164c7c109750b1e22882c8851f50341e09460851b191c1e641b9b07e06e2145c479221507be1c6841a82bf2fdc60397d5171105560318520828b1924615410b8c224542084c2cb282103ee21e8144817b138c1e084e0814f0d0c749407d80c222641764049b10e0012014c42513e61732002c029000a512c0248029000a185cbdf810b071e00ac03e80a702aa40fc855906f017a042402c91ef1d96038c07d415580fa00a4002810b2082029c03e80490052001430b97bf215a15ac83840a79f7201f6002861700525efc2c24049800a166c05380050052042c8208005014e00a41ba86172f7e0a2c0aa810b217601240af8eca8093001403e8c170052001430b807d25a200ac10d929b0d7607bc95a87eb221a26a412a966d2e8a531c238804919d107be8678ec930be038c86681ef1c450a2e0538029000a185cbdf90ac82ab029c01480050216185cbdf8f931f5e3edc0aa859b109e3ef4c2f8fba814f00142cd92d100520014085828b00fa0dd405386af20aa00a400286172f7e042c1f790bb092623a401480050c2e5efc01582c7051d029e01480050c2e5efc085828b25a201f41ba83ef21761d3c9a280a705190fbe85d85d30d5e224c3f783ef268a249466d43efa06e32c481a97a717d10dd630b802b07dd0a2e002859b000a00a430b97bf1f8a3ecc7cb84f71f8d09a647c9090800b0014134805f22fe00a2002c00502be3b34002d2fb0e9e1104410802b31a600a400284810caa16341ba850f01d63b5c1458ea48a1f03ac773437580c21434487428b87b221ba002c0610caa00acc698a7f0ece00142de967930960a2c1ba4441a72a110401598d30a2a143c35580ed1eed14562c380eb0a2a03b4727458d8056634c30884bd040a625a2c3c0ed0745110622088208307086c3bf81828a2b1abc9a2450f8922124e0758ee2892319349a24441805229fc030865b0056634c25e8265233e0a2cb1081b10192243c0f782bf124617143a18668858f11044e588572b290016002850f0a2a04842c682c682b7056c5e8809288cb086467443a5932e1244bd143a39ed2193479342c5a2ea57120bbc6af211902c610d87470e19022e10a95ec805300ac483930d011629dc30b80b1269e05dc02f802924e60e8ca944177a082634c2d990dd215a33a405e80a70d5241c416290d88163022c30b890714ee4c3401591a12da25224030817709124a34323801f002250f423283d322fa12f407094f30162507c12a9849092606ec1d28cb3207e40844b0858681170de404543a3927a0e8a045d30d0b8e3d5c9a78907208224cc01596850b2e175c4118607312e0b8417390ad0056208c00b83150afe022c48c829d064e0d048c645d7862a634c2eb8ce901821eac45c90da8baf634c66c90af13c1171e9868907269e0de48fa8011003e00ac1c888232d0a171cc6985d71eae17848168beb20860f6c53c8e8c8bc300acc6985e101d2259a2f0c5b711fd175e7989021198241d418a80c10d5a441a2e3d1f50022007c01583911046426483b98d30b8d0e8e02f826900565884bf79745074648922e9c0eb1d89171e01590451da6307467790e307b6086429583bd10ea211c86886112d0a24da2dbc651124916ce03b90ac89273e4c7cd8c93128e3eda1d2c99925350c363af830c86f3017c134802b074a18143089113041e517c18f962105260e2c170946506f206c21d2c05f04d200ac93995292c020b9c14584928117446402c80c7001e246404591ab0749161607680448acf5c6c059456381c63aea2a0c0e701d636fa29dc0eb1d8d14e6063800f009914de076964a8a6303a4b2544efa092194487544db983a1ab460d44c78a565ae4aa841a9922e06a435490e2897b184437f4485a1e2121482844b9952e1902258c6af0d6243da256cced0d5a33ba246d0870ca2409a242d0f1090912060758ee888eb5a8474944078bda381a0ead7370492075402a40cf8bfa101c067956500a908a611484e088db0c140f9882f059e0a6426d43ef8d760fbc44d80c50abe5d82235c027013d0e8e2f9816a805b017c016865f09124fdca6092bb04a6275c4d883a32da11196a1e917d2979118e12a970c88bf) (q (ReplayFast.packedGroup 6 0x1bb21cbc771072e01841c987730eff142415f91c30b72620a3b9c77f086d1dc61cb877f0ee21d342438393223201ac3b94771872e1dfc2439395090e01ac3b8477f8a2a05b688f816c8ef7013c3a643978cce121c1cb47738e26421c2db8cc68ee31c4c5368bfe8ec7550498e85050ec609e23b3c0e317491d8e243819b0e725abc1fe876d14291d463548eea8ccf121c28a86668e9f23ec680473594da16dc61546f983865b1c96a92988c0309e428f874706220b6436a82a70e9a496437c860114e61cd2300d2590c025e24667886919e11d3624393948e8f0a9415186f705725d1c3664743a0c61aa4833473d81ce4322371c6491c7118a63248f7487635a0471c40a980b257fa021c043015108ee15794d50541006600c823a825f18a415240df8bfa04ba054c019015252acaa692cb226a037a1d2d0fd0dc5062e22883a507625bb40c5424f9c36038c75e41e5849e00940f2473b81ce347a230c4610cf11cd671480e31da91be65d380e3171d1b963728e3485171d6414544ff8d661be21aec0e31d5500e6a2c84f909fe54041c5824106ba467422d80388e471f0c3d5871f80de04ecb12471d8d521d6432495488e3713cc35492528e2f1a0c22594068e2b03940748dba890f121c24d816c886319442184713a10e1aa4841470b8c0a5ab4320451d8a3a41b2384c02f103d177600c92b9055e1772382c7050fe603a46d7470581c6039437446ff975e1aa45d54229aa6e08a237ec6fb005e633c51f46fb89c256a429c46f98d4e0f4228ec6a920d5111e4d084470a391bd6017974e8ddb30bc3568c2c8dcf1b6403246e581c63b9a36fc6a70d5230c236cc0e30e8119f635386a92151101e0178406849f19f412741e583ca47c4b5f840523fe4bd404098bc849f004c0f291f1080a51e412780508d935f1c1bac57306ea5032362c0212f8d1afe00192b28d77194471c422f845e180a352c831309d1a7e6b986a91add1a6602e844d2b751a3e989931528e117e675c864f1d59056672b864f1ea104ae09585f902b112062408ede8a0f3aac3288e8685833d343248f44851b5a9c7a8422f851a1a8a0ccc31f11e5007600e82bb033208bc160830b8a0e16d2160c01d05820c2c0cb468da88a1a94a1a85fb07ce520a283d6c12319100e3d08f50866b20e442b840280730cd401c40a98a0e26cc96580a92955100e21e93551cbd0e8e20180e9074508ee11d81948d0309040ca4507a59652aca57954288073a4c3268ede803f45dc2c585230a0e007c20191b48ce3194c7cb466b809e4e52334c0e92cf5197612089408cb703a475c4515afaa145232cccd70d52334a31cd0990d52425a31bc031241918c62f48e4c8b0f161c769462d8d621aac876460f8386183a30ec0bb0dce616230bc0eb175d183e0c393b1120117b61d2947f070e1dd22f0c58d0baf436435490dc8ba7136432245c78d621aac85345bd843623dc18885bc8b8b433435490d08b7b206c152458d8d561ac40758eee8b0336143548d88879329b45bb420d88b65f2a016c02f005906b61c2820c82c707440d6403780e200da058c3c90161019603281628af302147ab4539805e52020f6c65703d90fce3b883f28a571954b5444e9aeca2a12249c06b09d111be0178a4a835300bcba84191832206a2224c0250a7107c632b81f0879f17ec3f3407182fe01c2002c005033d0d9e326875082eb05d443d430d80b618c216ec8272d1e15c44cd428b8e122d1407c86be84cf558c44e847c84a30d7c4c0845112ea27244e083a5070e5baa11fc579047d092e23c913a842f055c2829541089227944e7811d2639056627e815883e7193c3d441df8ca611e41e7419f80e24e520c1cd5b16da21a46af41619af21ab46bd407182c201c4ac6416f8f76280a0b4c6ad0b6d05860388d32824b00bc6bb40b1a1861aa486340978be611ba038c0710b1a145404b959105d621940b782a70a3e02c47288ba910ee148476b8edf146a0f2c760828b1dd502c628a809702de147cac882a710ca01c42c682dd1d262ea437288771dad025e28a80710b1a025c058812503ea0c347758ec102c23ba2092c58d016206bc04b851500e259ec7608ee9024a3b9c06a98b4824b1a9c3d440b1812e1454038858d024a5a847758e511dd20c5435680b11dbe10ac75283cd0b6e2ea42358c6c824b00bca06865b28c218ec2ad851f0a8a16f44bf83cb086660dc75240978a2a05a4038858d005e025c13b81af024a3bac7608ee92cfa0582092ce93049611e476040978a2a01c42c68097024a3a9474983932d1e018cb8c865f1dd23bac728831903064fb43248edf042e0e2c07282e12e5236e20c1c6a301ca2ea4bd08db8824b3a4c21588272d1e06e47758ee703be3b7a04bd40d30ae518431d84e50a3e16f474383cb0d1901c628a8071024a025c17582a5062256442c082a710ca185412881f5256616ec193830907060d9cae781bb03e6060c51a80e91ed1058635687a880e3025c092858d0a2a01c40b0852b14b505860b080e91eea3dcc3288a790d5a038c1ed85b7153a2f0464180270e250586017858f0cb616f4ba88429079610ccc1680e91ec101c6092851502d201c40748f731e6e3dd421586ad0ca24d147b44071805e163ca06981d0cb6518431d85bd06a25d4421483cb00e219fc42d90851e6e41ec663908302c2) (ReplayFast.packedGroup 6 0x943588119096255a409c8d00804b028c0a09457004a09146c14025a8ce0b444918311006e09541b282bf009e07d412280fb002e01640fe84eb0272136c01280c7227e02b419385df013904e615f801709d6248ca338365027103ee4918311057e05f460b801119d2086406080fb100105f60e087a719d10506051946705a2248c188803704aa515c0778245028229b4061934502fa03ac26984711a6231ac89f8ba682fb013c11f8d810f1230520a0c0a3048a248c188946705a2515c027814106ba086c21d83672272135c1a341418146519c16882bf009e121c0a086b10d5e04640be81df002e07f412c91190c0e161212cc6b10f06309421f8c2083bf33ec67a843f1a0d05f61ec83a509310506051824528ce0b444918311006e095415f804f0282005c0be81fd03be44fc23884eb04b2199486b86ad21a9096689f8059004a031c05685df048a248ca3383650a7e432c3c8966683fb07041ed97252f1d077e26d8c15087e304a0bec24528ce0b44491831106ce434a0a0c04f090e26640fe96c726c6201c40081c1107222340a0801101f60bf414f414189b630540a08c1281af07041ed8a9f2f21028e05180d702e21d2497b4171890e077c3a98d3281af028c1cc80d68277070417640c391124514884910d0c06215c3e0821924fe4f8421e806d00de5b9406092f9031206f423980c30276167c19987db0299035e44590fd01de013c5368143034606940df81bd04b2035c3c48c1709a605f461340d782e2035c2698cfd02fb13b40be841724a505c644491452212443430188570f8233a410c843d0b6e01bcb7280c103122d1c09d859f066605c21ccc4870726232c1e6839922321d4c5d44399890e0f84042423fa1ae16dc67340a38146013c2c64119887a237a051c04f047e0e642c0825b08f225a433c88470f92229c05181190b0d0e6602781df072f36743548d98847f013c2eb804f11961d3c1c988232232013c243823f185607041ed9723107a1fc4ad981a302363baa11fc6a90ea63b9a0ffc0350e9a08fc1cb889312d2050c0ff8e2701d6346c536804f0e6a1e245be41ff9112451444989690c061f0411f80e701c607fc6c18c67028629b43c48958828722248a28142872f00d43a6823f009e0e5c71386b11c710e5e01a874d01ce08fc19c435d9b021ac46cb43479b121ab46c3843f1afd0bf6256843f19c90a7e67386b119f508fe1dd88cb03be0e4c11f8c511a3644645c8423f847e038c0ef8d32847f0a7c1c9823f2232038c5d4429f83820f6c4369779107a0e745a795b2847f232c2bb41ff843210f403780f5031104e6b9597e9064e461ca084037a20207fa01ac035006e4ddc3a48035047e00dc9bb829f027105de0bb90750d5a41da14fc487272a013c17e829f146a253c356835c85fb121c9ca804f28ae1c4a14fc795009504e62439395072e41fa01bc23f006a00dc09c874904b61454243939528a60a9c8b68347053e555425d86b108c90a7e28a804f090e0bf414f8b2b01ce30549fc8998868f121c1cb939485fb013c14f87950e790a7e71986b11c4904e624393950e92514c153825b009e45b409c8657011a101c595821916be23b467d86a919f104e6a2989e50a2a013c0fa8487042e0f9c13782d105fa5dccbb882cf042a086c10c8347132e04e48a98cfa827307d435483152fb900de09c846107320a7c24393950b6e29b401b83c72aaa11448ff8b52878f30f49fc8b74806f121c9ca83c7187e4fe401b439987320a7c2439395111216dc8a2860f1b16555461d4399890e4e6414fc515090e4e54027873b090e4e5435886ad1b0e5a5414f8d812aaa28d42a987f4853f5a5424393950a2a198c10d9147277235fc14f8b70827304e42438515272a013c69a4139890e4e54027813908560e642439395011a16dc61e4399890e4e6209cc487272a013c35486ad085614542439395009e04e46c98d95263a550447698810a0a180209cc487272a16f41cc8d9b1b3204e401b4399890e4e5410d85bd0df22dcc4768d8e847f00d41cc823f1ad2121c9ca804f1d3a038c70494570a3a1d22203c21b165508fe24393951ada08fc2208487272a35b411f804f080e515c3a18748880f101c11fc04f08f2077c11f907701ce384ca2b818f09a508fe0ef823f20e10e6601a83990f0214a43a48515090e4e540279453054e1964c4087048cb3096c8b6804f165608645ad88ed0cb114a628a8d12873300d4333839888c314542439395009e1cea1ccc4610e920e6211fc479047d0e6628a839888c314542439395009e14a425d801b0e761dfc073846121611dfe28a84611c4112ee2439395009e1ceca2982a71656086425d8cee8e771cec6c445298d621dfc00d85290f16038c2308eba8f1714542308e188eff1ac424393950a52514c153846588ca2caa294c5150d6256f222dc45b13e50e5e10d85290a4100d61cb877f00690a6e306829a8f13222c927883f21fa06ec0d296d304aa0f4c9fe47838d5e1ac46184289aa4a0eac51a82888eff0e5c3bf47818a2a61d23bfc77f0a2a243a3bfc51506710c1618286448d23018409085830d211dce1c9877e86bb0d7470946ed99ae1ab466a44ff9f561ab47d644cd94da1bb21e8c3d109fe13323b8c0e518a216dc71c4735988616dc6df467d8cfa429c35690a48ddb1cd45b046df8dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x3da47b082310d2228d47b8932d0ac23dcc27980551aaa3944131847101564994107808b1079098ea389571000108d604f81f10722017c2dc8906808f017c42f848927ee4aec2c989d70baa011ca7941f18596078c04f864703e20d6c11a8067076200441098385053908d60f1835b03e2027c131864f1c7208d468042639c3a337411ac01126f648ac11c80a904c608d4aa942cb83c60b2a199c3910b721434602431d85e2210c11b950f279d0bc6b86955327a10bb6075967c859703941464235846a0ac4b93429d85620bb211fc1e3013e3dd479b864902aa3da20f8c1e31816193c61541e3813e07c40f18a4f033d078e0f8809f03c65d940c681e72e2507c60f1809f00e707b4c1f807283db121c035415582aa07b411f41e7863a60320f1c487013e19ac527819f03ab0a440d74197ac7a402a04fc09f090e04b40278671013e121c45f812d825e04b47934195832a03ac49f41959416395a097c6511eea04b60748474813f027c24281e7032a027c0968647033e0744009976505e253d48cf8329025e065c14e8768832b027c19981e7025a621c002801323e904b65f8864d1845027e19981e7032a00140cf98870666079c0ca8005033e04b40158061005e0e4432382cb212612340f181f110ca027c090842d0866182c30884ef07b2015c4198835107e1efc0ea90552aa211d20eac6510d7634047ba821922390486002819f00c250c42c1858902421584996802b013e0e44211860b0c2207545e8862f00a90756b9e8685069a0752096c1ed310e0b2a06fc12d29b2037c91b419583ce5d940ca83350596004c147819705ce1da41524335832a079c0e882cb85962fc20cac3330722079cbb2831b2ca206548cf81cd839a090449d876b287506560f3833309365d9419a8241032a1afc4834335a33e079a199c1e704e242ec1998027066a074414782e70bca5c4219ac005098a144c2bc43338ca62fc2138c27108050a3ebb28241167909c63348f5083d30f0c0cf41e79fb62f8c03986531ffa0e44326900b0ca2405c323802f0ae609c42c786bf1fea3fa4aa1833309c6138428f84e52eae401c91983c50d960d44147876b140a0f4c47a81e90c86079c999838a8667194c7fe8651310e405a17ec379033d0bb609485b485ab2f9427b814317e90a7e0e181c1184109666df85151d55094632586ea847f00542e041798b1e00bc271940d0ab615142f7817883fb14242078278836f27ec0db850303fa17fa0ffc42f295a10b20fec5cd300507d6ae8842e83e30e4c2dc41e180c64a2ca7f857302ae07841f5408fa6f607c422c9543259616b404783ff018e567a0bec99304a253fc285835e82db14cc4d7415193f613ec4d7414382860094017850e8287009401787d88213243c084413b973a14545be413982623cf2086c487104104260178338820b121c7d18515069d0096012938c802f0d9400b810f02a20c9a048c3350c0501062e38638806b1f7c27a4025806a07d4243802500d61d340489109221a0414086945728ce248c536831106ca030409c8c3f00ba17dc00b8327070e0544084833f008104e61c880610b7204665d480e91781043608687492b1d043609c88890bee04ec1c880610b7204344858c16821b22248a2860f0bee04ec1c8801700ce01842dc80950c062114243806b23f6236c1e981bb02321044a1885cd0ac213f408684df054e147c0c483bf043611c4965813f974e03a45df41198722181432b813f01d2046209fc37117862ef45df864104361a2c16a413980c20e442dc848700d6133208cd345174d04160488139006a1d340488025020a0e445368119223223ac1c89119182d0466243806b023216dc2a090dc820b0e441e68105090e01ac3b88c830b6e3dd209cc74923ed041688c85ae81231d34243802500d600d40fa816d020a050ca33892306ca0c9c1c28341027101060208090827304fca3382d1057e0e4403085b90272005c8c64143820a121c03585e0827f515c243806b1b061ac46ce4139890e01ac09f80d7027104fe243806b027e20e4422848703821a8cad9958b26c6195c2648998827f050c60b4105890e01ac0fa810528ce248c4fe9164820b05f409f848700d6041433c8396820b121c035810503bf1d04074851a820b20e40be813f002e17dc02e848700d6066c018839728a60a9c59582150d3227ec272810527b504fe02e848700d60e442dc8773027e06740ef417d82fa07f407dd46701f6470cc0880111a5107f6243806b072e121c0359453054e2cac10c874e82fb121c03580610ee605f40308773072216e4243806b027f04fc0efc6ff01d2202a0bec0d70e9d05c6073895882871ac430b41418ece04f209ccd010d6233a208cc90f19d1035e40387ed0f5d030e3568cfe8147447c6e8403781c6039c7664025806a1d3401280a3006e22248a286030186005c06b87490286302c3c48d7c8187030c01bc04f006e1ac429d4037806e091485640fb92460afc8b28509304900de0278209006d030e0278cdd0b6e4302051c025066d027685f86ad218100de76186a91d8d009601a874d03fe03bc0519457004a030c01b80ed01d63484075946705a229b46368789175100de051802528ce0b440779457018629b401b81711b0500de1cc8ce90f12305a012c0a328ce0b444918311006e0954a2b804f03ea) (ReplayFast.packedGroup 6 0x4cec01b9005006e5f5499f401d817604b400e80330116027a05dc01d05fa027e01b84e6803b001c04f801d012a00dc99f409f813e02ec24d81e2813f001c01986470936027c24d80bb1b72126c0758e26817703bc05d8906825f00dc73f40d9aeca0c6c0e6868081770b0407780070066191c04fc5730b1e1afca06946126662c7411d95a72b52156cba1824108aa1a1a04ad76500e606340cc4033866e09c401b801d05fa082473b401d805a00cc00e408b81b20012039c18d2a9650e413e4037806e022c28a8073012a08246d84095806e022c1ca874d009e193c04f825881170254045809f81d21d3402796a6812b01cc3a6804f2cf9022e039874d009e022c04a85f9005e1a7475d408b811601cc04f82091d39027e039802d0e9a070402783db012a3b1c328852500b6017c6328d2b01760a7401e408b8262027c0458073005a1d34027812f20da013c1dd8172825f027c045874d009e00b4323812f0f3a211441c80e91e7a00b41ed8418825f027c04580730e9a013c016832b0776056204fc08b02621d34027812f013d05ce07590b082b303ac81941318c9e022c04ac0730411022e039874d009e022c04a85f9005e04bc3278ebb01da0562097c02f02471d340278194812b1d34027802d012a0eec0ca4095805a0f6c039874d038200dc323864f0ca23a2c58c879d108a1ee441c95f72b6600f401f958b0736170c2ab84a90faa048c1bb82f70ad9022e039874d009e00dc74e864f04b101ce016874d0c8e022c031879d012a1a8c0398ea5006e01cc28a8db880e7022c0cb800701d201cc28a81e1120d01ce045874d032e013c0394095832e02549c5851526e102561ca808b00c61d3401686470f3a065c75a80e90261022e3a6804f025e00dc6ff81970e9a013c849808b0e9a013c1e085150e9a013c2468061005a1d340e0864708fd022e0cb874d009e00dc0cd802d00660254018808b0afa080c59a8dab0bee00b43a6804f006e36ac28a850707b62c5c0e08c5f01765e540b9803d06b2095c3db87b50fd220cc41e92f92f22562c1cd95f72b66088c177854b0b42110c23d882c8407066c0168033032e0254018874d009e00dc32887071b7e17dc639408b833600b40198197012a00c43a6804f0406194412d80eb0c42022c2fb85150432098c67783bb0519080e053819b005a00cc0cb8095006217dc28a81970e9a013c16582f501d6080a17ac2f5128a00b405d874d03820f6cbc9803d02361ed441e95b285eb03ac65942cb832e166c28a88bb005a0eec3a64197805e065c07497fc832f00bc2ba8ecc806f121c3c28037032e0b0e24383f4832f00bc027802d0c8e0b0c031879d032e03940984197800e191c10b83ab13ee065a161c04f058303bc31080ef0ca2029a134cff10ca63f42131c02d0ca235cc3838cc8840740b4328909883c71aec6ff4197800e54942288647042e27944e985cd07560ea420085ec80e701cc031802d0c8e3c5409884870f3a4e52098c02d0c8e3d1c3518f3681174ee40164073800e191c13182fc80d73fdc7ea40078746001c04583a3000e01cc03583a3000e1f34045c2fd031a0bd4bb289a680d704c428a808b03c61924003848700d616fa098c08b03c6192401683a3000e018c32381970f3a09a4351848700d604c2045c007090e01ac04541e3800e121c035808b000e0e8c01680630c8e065c3ce82690d46078c0728515000e121c035820284d309a40178487000e01ac1608269005e21f4134802f090e001c03586490cb63d32134c007090e01acaf480ed0115080e3718e30832f121c003806b2bf50366c43819e81431afc364404982fe01240384007a176001c7a882c301ca126c70e400785860d6c0cb818d0596001c101805f00b6271c1d0802d0c9633dc05d90e50d4209a41f180d90142187430a924481b300b41f18033012a11e405d861d04ee03644bd89730376187c206897d2e2e0c24a4942cb8586065c32382cb2eca526a050c02d08f20f8c05087c730b10b2e192835a85870bf40cbc1970ef60d6a14ec7b903390a3666b802f19dd098e0c682332e1a4f44a4782630f0e073c0c982c30d19098e1199437290500b6243802c847f018c11ad4312e6607c60aa85cc83c7256c7514107a86217340b6871905c626ea03fc07f020e241a0aac9ab265a158402a414588a213e41d440ab802a540c22791fe813f03a47a6402d828a03a401681e3090100b60a28535028a027c0558235005a1644031909501ca4df4713402d828a08d4293814501ca00b484d8144805b027c055814502aa07c4016859883e3027c05582fd011e03ea016c647013e02ac03181f1005a4e54b058011028a0bf4047812b03c60dfc0aa806328625b2407485cd2a9e115422f8ed6846b03b40a241f1813e0bf41488145978205140f881e3011507c604f802d0c8e0bf4055837f00c64e540f1808f02aa5ff401794312d923d1c11f8e511026160c7b080e31ba2004407d812b0eea115422f85cc828b027c17e8f148157078cb3e80e90519022e3148f68805b027c02f864705fa078c0f8808b028a308c047831d005a2f040768c1703c250c4b6485830d2203940d68b90811707c41c8809f00be0bf42dc8235005e4e549c5809f00be0e442dc80a31676191c04f805f28620e4488c962f2d9226ac43581e301ca3dd479b86491026)) (q (ReplayFast.packedGroup 6 0xf32022c007043e58c41cf88350f7e44349d18fa903f6589405f882b06a64a12004d119090e0022005c00725cd002600383930012002c1c88607008a022c0a1804d00a601fc06380ad2c42106c304826b2aa60a8a03fc3910c0e011403f80e907260e3cbf2407f87220e4c3bd85970c0e0114074838f0ef60e4c1c880ed1a5a3b4c75d84790afe09dc4954053800e013404581430722181c022839308360a94a6b82a10012002c304800f063e0e2c069822b2bca022410780ff2e7d013602682b10726241a026c38507120e0404583910c0e01141c98009071e002c304800f05420a8c16882e306020bfc054804d00a64e543bd83d30b2e0c9c03f820f04aa05640b1857b0ff613440b04163922a24340c0891082c3001c9254159800e0e3c3bd8393072203a40ca8d2d12ce3abc75d857f049501fe1c9823900fd02a6054830105fe1122054c365001e471c1c5833f0151022e1c88607008a0e4c0458290815b0024005836d06de02b2098c2e30715022e303817b000901a615a82bd00d2128404582a481bf17f4392944c812b0af40e9821d03260d2c4784087a75a058c1738702810b001c3014073800e222a035c2e9048d016e1c9807700d6183402d8d99010e4e740fe91f680b7001c03b806b00e6355c0a18d6100b601ac03b89a51b21016e003807700d601cc6ab8143010a016c69d408580b601dc03584872ac2021202dc05b2faa47da02dc07700d6016c039c19f00d3074c034405b800e01dc30d8d5700e6121c0a182a305424e5418882d1012a1aa43ac805b11124424445924f111a45d487e81bd03021ccc0d294eb0ce60d8425392872395025601695c080d700b46ce806b082a01dc04a8147090e021406f81311b3216742bf8433119a47fc18880730545037e0038077012a051c6ab81431ac2001c035802d026210d403b8095028e355c44590fd01be14446cd8d91187e4dec12a92ed1a65037e0358415090e35b4bea80de80d7001c0988d9900ee02540a38d57005a10d48849175028601ac6be8d6105ba35f40ac8131012a01dc0a78d9082b335f4003806b0262366403b8095028e355c0a1802d086a3584b478827011e44241888571058a36420a7c3930cae182cb478827047e0aa434b844b2e79051ea54819e826f0e2cb6f8368826301dc04a846f23ed037e4388084812b037c04a8d56825f141498e954107fa1b341e78a1481bf01dc017819f2eca037c30881d3232a12e4092944d265a12fc20596f327ea0b9c1208b42824b4b7c45e8724812b001c0168095086a121c1e49394812b001c2439395079200bc0438487272a00b40b0809503820eec05d8d710d5a35ca05dd31d0372147c05d82a7030e1fa441f92c1074d02ee51e82a2812b2dec3568b7880ef01dc28a91f680ef00b405d8d57033e5d9406f8d99024a04bc15082a529ae1da415d80772b2e025421a8007079a4d9c2798b6480ef001c05d8d57025e0a940cf976505421da409280df08ba00b434f8d6b16de60a42b58076825f001c09280bb1aae037c6cc82d105d604bc6b58d2708ee35c2097cd8d000e02ec6ab80df005a0bac21a888b107e04940cf8889224e36641ec944f025e554424d8d1c825f02ec6ab819f0936342206fc19f010e053c9d640bb805e55bc9bb8487272a204c6c64087800e00b4017812d1aae121c0a193951ab6021c05d88ed0a0a4c7428f8182810f001c016812d1aae050c0178d5b090e4e5406f8007005a04b46ab8487272a050c6b288ed0ec62db40438d62825b067c1bd93ad057a117417382a30d9e1b4c193876f13f1037e6ac83bb16da11bc24a40bb800e121c9ca81431ab2204c6af409faeca074401391c1167a0aec06f40958942022e09b836b1276573a03bcd71000e00b46b98d6b07c629e46934073854e016c035c02d1b39016e003802f1aae009424393950d521d6487c871d1112224c8848a6d108a139443f916122ea138426f86c10ae2147c2aa88cd0e620c441ab82a505a2016c6b383bd0346069424c83bf093e0fa40de825d1091016e003871d09ca137c2708571119a0c4415282d10eb21aa488491750e620d5c444887f0d8215543cc851f112645848a290f9108a00bc0128487272a60ec2788189030e08541128221037e01ac16e805b1aea10ec2ce808480b70ef40d283bf093e09542e4820b105a016c588406b966a356c1be83bd09460efa016c02d033e126c8fb4069aeca634c17595912b9e5bec15281370366128201bc6bf06e900b63bd8d56803b051c003c007003a00b404f40339cea03a4786402d812a0bf200ec037006601a4074802d003a194c0178f1e80d300dc016801d0ca63a240178e8c806f00dc00e8653098a001424d8954806f00b400e8653082a00dc7388269005e03ac035402d803a01a4074802d0db901a600e802d2d3500ceb49801c805b00cc01682fd025d00ce0168863003900b600e8415006e00b404587ce805b001c9e38033003a00b4034843d255211e424d8a4f23ed01a61f08c828067007432980332d36248407596932faa0d0a019c0690066001c17e823300e6073c9fa938680e706340f3807280d300cc00e80070c8e02ec3af807700d20bf40c6948704661b145048971315e50d4a2240bb803a1054176408b803a001c04a875e806700cc01b9216806700dc0198e791ce65f540ed4033806e) (q (ReplayFast.packedGroup 6 0x20a208ac3192d1d02ae04680df090e4e540f680a301ca3da47b88f750cde3cda046c0a301ca02ac0f7890f0146037c243939500c6197c0f681672c5e045404685e92c0a05ec3dc812b0dd1045632f80df29fa0454130820b16b1059e055865f0bea320a046cc7f011a3d4a055c1ef121e028c06f8487272a018c32f81ed0426209c2c480e502ce02ac3a2817b01c618c20b3c1ef01be121c9ca80a3121e084c41385712d1e0c4407280630cbe07b410b8a8d02ce53f4374812b0f7258143ce8bbc8257070c3548f670256518c5e341c39ec62f0c0e19462842f05bc0f491451786586c5df421381be07b407283b51eaa3d64b11816e83df006c483411580c6197c1918453022a45540f797f30916244a09aca53026a2802108c233041e346c0048c5083fb05bc8a28227088a08840c486bd031907a610580de83cf219c1b5966f09c5037e06f84e709d20b9c18f82a481bf0bf42734025804a074c30884b92d86037c5a14025804a51d4b61944c806700bc01941e18db618aa0e7c1590d5a40520e2c6ad045d041611581050b9a209a0c5c02f286255fcc08418189f61b4c2af84de82635a3c18f8131054105f6225869713de548a0afc15f2ab50596031865f042249540af82a90e2d057e031865f038a0842012c1cf0c2200920abc0633196197c0be84512a4a07d42fd85a90eda07fca86821282a7126c6f44147887a216441d935503c5027e009809e826700840c5412f84ba51c203ec07d08550256b7d80948257013c14f411f805e0782008c0110255043e31685c4820b003c34c40f3890e124a06ec009028d03564919467059a00141c9802901f6208c0cf402d805a07f2069c65f02c9031e9f1816e817703542849165057e48ec087409780c6197c04b4099ab6e524204bc3fb07ca51c412985ab012d020e3cf954f09c100b60158070805300ac0cf4025a8ea18fa00dc0250036054c05d401b8052026415c850509be006c39596590de21ddc0ab872e804b00a4012850509c2026415c857109be173c00d872b2dee00bc01698d32cb21bc43bb81570a8a4cb41d484330106038c7568eb70d5a0602041c50509be00a436288ed272a147c04180e30049020e5d488691dad00b60168157017500b6014850501320ae426f801b0e560e34ba386cd2cb21bcc30586610a0a00a426f80990572006c39597472cb213843a3942d071a1b34379860b0dae1bdc377855f2faa23b409980252f8e173c21389fb089e020c1d48001098200b205dc0290a0a138426f85cf11da006c395802f0e5e0e9c2ca84dd2ec501de39586ad09fe1bb4bc49030805b01dc44280f312710096012802c8133141427084df0daa1b4c15182a1079e157c08e82d906061bdc22d8726805b0264014c02d0a0a138426f801b0e565bdc01798d30052633a04cc8ed31025f545aa86c51702006cb7b809931a60bf45c9816917090266bea86c511da2e041ca802f098a057c00d872b1706150c00380bb17090096bea802f1c2e141427084df0b9e1b1400d872b2dee00bc012802d31a6067c08584bd0c2215142fe932d0abe0e9cb56863c805b141427084df0b9e00bc04c802d0a89026636288ed0e721c44097402d8a0a138401484df0b9e006c39598cc8053006c3958157042e00a430282e4804b141426f851f0d8a5f549ca88691c55006e282802f00360094016954109be1b140f498ce805b006c10b89e5004a1ef428296f72a82137c36284250b12109c0cf8099075100a62828029042d009601297d50c6a006e01285052faa034c00d83d3075e067c99f401b81a6047c12880d3020a034c016801b08665f5401781e72685006e069802d023e25bc28297d5005e13149a4931d2a8245ec00d851f0ae215e40cf8ffd01ba11e41dc912f018d079e0f3847910a620fc51383b884a33ff4082c6c5033d034ec4085050f7a5bdcaa084df1462162c0699231013302641b940dd9fe632746f582511f01034e3de98870a0a0ea4518896f01ba5bdcaa083630b160dca012c4870cd600bc851810501a6009428292f518550416282821704d2211c2708425263a1f2c1d440d381a600940cd88ed053e02ec16a40d3804a121c4768bd6804b04140e0850509be138428f8269108e0ef41e983a9086600942128216804b09a442c850509c215c401780250176034c81e426991da04141348c2a820b0e540824269a2c21fbc0e0977684c71fbc0bd425d8eca5c3212dc4ed0d56060a12bc793033d06b62e588270cbe10442e681ad04970e2c11582f08483086c43a83e30db660e20a1c3db0179001e00381428123001c04840d7800e035a012c007004908fe00386a4845f001c1174239800e1c6a119c0070f51089600395d48183001c0604223800e5d52110c007308108760039366841f001c288420b800e29b2104c00711b5080e00392c483fb001c49b41fb800e257a0f3c00707b9078e00396e483b7001c9f641cd800e464a0dcc00730b9066600391e4832f001c39b4195800e58c20c9c0072c21063600388248307001c9294181800e45020bdc007112505ce003888e82df001c4444163800e44220acc00723a503fe003867481a7001c20f40c7800e108205fc0070ced02b600780630cbe5c349e8940b0a920c64b1c82748153001c19e408b858e4cfa044cdef01ca3c4203fc16f07dd014e356804d800e) (ReplayFast.packedGroup 6 0x5cf403d944306e50426132826d0715041e30a8354820b00bc1c98ccb10463852081c01d194503e62c4869081df03a40038e73083a39f2073c03105a502b67bf80071f21023e059805f8bb605aa018c0ad003600c40478ea48063017c0188415058502b6073808f1dcd017e06f80ad0e9a039c0478031072603bc105823300b6017c07c81051b7503be018841501de040c02d80e7011e36ec02f80e7015a023c3a680df07260eec082c5b91755040e06f80ad0e9a204c073808f009e00c414180f91dc21d044d28ed881f300c420a80ef848a028a073c031098a037c24384150af21d34056808f0726039c077820b0466016c02f80e5027622642dc8dac81cf00c426280df090e10542bc86b3015a023c3a6804f0726204c07c86a90e823b744d28ee501ce0a0c02d80e5033a017c6df85b9175d03e606f80ad0e9a00c42628487082a15e4047820b0466039402d8ba900be00c405683930b720842077c0df0e9a023c027875081cf215c41c8627006102b62d9808f806210540564031890e4e5408180e701be07b402080ef0a2a172c047974722ca00c4089810901f203a47728eef03fa31ca07ccc891ef207f47b740318082172c06f81ed2e8e4594b47831f0cbe018ca1885890b0626ac0cd802f072606b404092230062055407c8457020a51c434786330966174c08341138206037c07380410a2a023c2e581ed2e8e45940b988cf022603a477382dd1dbd044e79b8c831ee207f47b4410f8fca3b72047c1030126039c32f8063011a044c00e811d01d2010406f819b011e03ec03183931752043c76b411d8082037c0cd808f01f6018c1c98f61021e2f02089c0e7008214549c3410f8b72053a081c0df01ce07b4081810f0d52260c405410f81be039c0f681031016040c0748ee68213037c0f68f3d01d20962081c0e70cbe040c06f81ed0726486c08a804122ca03eca2097468207040c07380df03da077a081c0e700c6197c02091c30ac2062a073cec1015b131424380468133002402d4093805e4e32046c09301bd011e07485788083028c243878501be023405180ad008e01040f6839101ce241c11888272d1e036c36c8109042a080404c84710002040a084c0df03da1b64b86815f04aa10cc0874099813204245268085108a499484f410f82c2043c4de82d71299043e0c1807309e643f408492ed149904260728f768207445c09740e7811a037c051804103da047c22881570322057c10a809901ca039c7ac409984c6473a020c08d015a011c06f806303da0104a7f85e702060a22020c08d015a0104ab5831c808302340568a35008e0264020809902f61fbc031865f01be07b418e82e301a60a84a0382a703120854a22409981be018c32f81ed072250c42c485e70d2217f429989fb273a15940b28701045a08dc04c81308207018c945848308a2197c1c8939d146a5ec4a4c83a924f61a142ae8569045a1b4c04c8700808f037c0cd808f0cbe07b401780472da10346116867f026d02b60688109015a241a069c5fb089607d2056c08d01be066c0478487003602b406f819b011a023c031865f046a034c046404180c6197c06f81ed008206440c78a352c16043a07cc1f1104d034606880df0336023404780630cbe034cb9980f911c207c448340f981be066c0f6810900c6023406880d3011e0fb424b96c9120d034e2fe844b28e226ac4c484b707f1034606f81ed00c6023408483ed0336023c24380ad804618da055c2a109b20c12046c109011a4e2a049c16f0ef201ca046c0d1011a028c06f8487272a0ecc031865f03da066c07c810306fe02acb47831f012604ac0a881ff0bde17c4a0d851901a605c4056822b06d263241c583030da1034e06f806303da082c0698176812702ac068810301be066c1bf81ed2e8e209c2c4858301be066c1bf82292d1e0c7c1d980810226024c226845709f6137c08e86cc822708ac09b410381f2034404680df090e4e541d980630cbe07b405180090296044c0c8816f00e6451487e810302ce039c60c8c150cde30720b3cb8717f1044e06880df03da5a3c18f831902260e241598369060604dc4fc86d28297197c208839101be26ac413968f0b9a044c99683890d1e041c3908644820f066c0a540f981a20234031865f2d1e03e448388270b12059c20881070225059e48388270b12160cb4783190452037c0f681e7063e028c24393950766018c32f819b0102059c0b689fb020e26bc0ff98d1102e111c2b2838b02aa10cc168860d04565c3412a81a50ff21fc441c91450ade0c1c9de8ea701d23ce20b3d68f063217f4226959d28e2024c28f8471042a08ac1df81310f4a20f2040c0630cbe037c0cd830d010252c4a38411386320c7c12540f9ad1e0c6418f80d10cbe037c0cd956b071608acb8682f1022603e4483415181be07b424b83f0825717ec22681f481f35a3c18c831f2ad60e2c11580630cbe209c1148589012611340a840d1811a028c24393950cbe0e4448380d124360394c3d80df102607aa068c907104e15c4b4780df03da023403183110cbe447c64180d102563dd2068d11f011a121c9ca8c8301463db479d8445044e03e41cf91e3106a03d406840f9844e03e407b81892c4e587a095c487272a076c3568b291ed23cdca00816f003a08240cb8445044e0f5444681bd037e1df405f80ff0eb6)))) (q (q (ReplayFast.packedGroup 6 0x1c0018031202e022c78585b701ca054c0564131805a000c098807d020a001c21b8fe90936067a098c03300e620fc32b802d00c250c407c932d028a0ef428f84df09fa253c40195511c8d024600e80328113195c0188027033e0484c22402d80660074044813702821844019804d0262052c0018d0102f600cc0268105000602440168c11004e4e52098c089026e0e54082814f028e16dc0989394829f00cc02681370282052e06e8118828f01cc41f8173118600cc0268089026e05043088b6118da33fcad281dd05a2131a0a0c105000e00cc00190171ffa01340f9809100b6329c082800700122f8a09bc105000e00cc00183930cae182c3089017009a058c8868137021e16dc09dc53d272904de0018105000e0e4c32b860b0c22405c017805d2a8611640be8583019a07fc86f8009042a48445d9410f820a001c6534089826e02240878cf301b3010c06c410f811204dc08280070066404c8048ca303724b2c422847124ca39ea044c105000e000c08790170b6e4e5424d8088821f00cc0268003021e019c08285b7272a009c60f4137a16a041400380330006083c09b9017194601340f9809917bd04de1078033026e01346798029033e0e4c4118009028104de1ca81318936039a08ec031023a3f6a097c04d17e104ae0188fda804f0a3c04f81d1004e09b4b88411f8c22074c8ca96870cf612e208ec06920a9044e81586ad2051042682b86ad20a9041e5fa86ad17e5041601880c788723c9a041c031197101de01880a6806700cc003802f006240ba00bc0030062248c15f94670a12005a019c083006601dc0338393018e067c01480091046036403c82e105ce091c06d84130209036e32b845921be042c0ad868481b3067c014839310464b4403480030062039c13786fb05c20b9c2c1824721be033600183e705520a8a063c077006601a424d80870086031a041c03300ee01a420a80830936021c063c23d01cd020e0198077033e00bc014839310464e2a03cc029033e000c01882a129ae0a941598109064e276c0d84077806601a403c841500ee01ec066870901aa5f54018802f205e00bc001867d19a2020c7d688cb20cd020e2db939480f70a8c001803105420b9c193833f00d2126c04388d501cd01de0198079082a01a41c980770c22182c03d97650936021c0e980e7097219ec9fa407b80ee00cc308802f033e00a425e94df312e0b9c1c582b7271501de153803300f210540348003006200bc03b838705720ad415b8345069219f401480cd272a50ec0b1817b018e44343f781bb036a09543aa97d127e2335a03bc2a7006601e420a8069000600c4017807b0036021c0669395010606ec0c380c70fde1bb40a39067203e0c5403b40838106000c018812d0566042403480870052006c01780d92e22181454d838b0a021e7c34386830d36119a041c003006204b4159810900d2021c014802f23365cdc12480d92e220a5454d805f0f3e041a03dc069000600c404180db233601ec0cf9737049203641328383052a017c083d73d01660c3c0d4407b805e01ea06dc02f00f2105403d80da81cf000c37e40db81b600a40cf80030106625ca6f80d905ce042416798230716017cbea8689052e235c05940db8006020c302943b288a1a1c1c4869b2812119cbea82ce81b300a40cf81b529be0422064c5db285a14e2034d8d305d65644034802880f3000c018802f00f23c7c7a68f5118fa03240cf8ef9078605a47a540c98cae000c017849b020e021c009809f232a372403e867d1e922ee47a18f2f09e6089203cc02f0062145c03c802f272a01ee24d938a8027195c030943101f217f42c1858923ea0f0c0158003232a021c009951f076e108c503824280f3000c0178071078603a475b8eb90d5a16dc631400da5561fbc1f7400380065f5400684c5014200e688f8578801b0034001802104760ca4a2c84f90caa08340e5865c801b00e4001800d034200bc30c40398006008411d832900710036001802103420e4c8cf80d88007121c9ca807b001a000c073804f00f2036c06440798caa00bc2c79461281a156c27285450bb225fcb65843300f2404a073c07b001a013c0018655005e0e4c91981130b1e5184a0698030a3e14cc2728455085211c40738f0d2be23c42073c02f023a035c073411d908a03a41df8e74822713142bc80db9ffa00c446582d28193013c78a407b8006013c5b4400d801a4e5203cc1830d4e2892006c003009e0034028c4c50af2607463b400d809e0a44001c19f0786467c0cf988700520f2c1c997c5001a0e1c132805100065d7c0d5882f03b211b414c82a5233a208c29188d101b602ca028d88717a20a4c064919d28125ce2001d19f033e0034132805f2e020e241c384c5310e15e401483cb0caa00bcb10800300b201ec02880b308e206a4af785d1091e12d44688a110ae217f4295868509be1bd410a84e506160a9c03c811317fe088c3e24113805e044c08e82232bd63e9208ec02f272a4a0c0ac90650d4e418a089c5b1044657ac8474079805e044c08e8cc3192a01e4901411d805e285c08e9395250632fa08ed2032bd63242089c0e916ad01ee017932d081217cc259856680f3285c666400daf8a467c0cf988700520f2c32a8031005e0e4c53f8695040a535c152838b05620f142c582a92876092402c8079001a) (q (ReplayFast.packedGroup 6 0xc40158f0900d2075c0c98f23044208fc0fe84f3176a3bd459f8dc48057000c018848701e6602ca758f2c802f00c400b90530056005c284807680571114015839b106620fc26f851f077900ae00b8035005a0f6400b84450eae00ac05f82270e9900ae27085710022000c1c988a31122215c0f1802b006609e439f921a806700cc270402d87b2005c008802d1146224442b803509c215c40f1802b2d5e00ce0198162806b00440188f28806700c47958f510d5a163c796402d802e00c482983d90062412427083d309be173c222802f039a1d2a015c0311e45005e222821f002e00ac4a8806f07aa0f643df87c1100e228cab1962508fa03fc19785a305021a4c45588d30ec21cb40b1402b802e111400884c5005611f445188a510721eac1cd962507ae0cb4016402b805603dc01d402b8676087c2228035274600ac01981fa806b0cec22287bf106a00d2015c33b088a00ac01ac39b00670f5c016c0f70b4a00d2015c33b0b4a111441a910d2c4a1cb40c9882b11661f7407b814c802f087c2228011073e06544198835107620e441f87bf221a22443f793a32a5601bcab1962508fa0a1c257833b0b4e0d4c01580170e5a001c0c9882b008a20a445488b3116a22b490f88110fba1ffc3d6809b029a038c07a80f105be5f440e482fb0e1e153c2ac83b8802f0cec00b402b8676076c00bc81929cd00460158017043e1114008839f106a1efc886871e802300ac0168017088a004426284e509be147c0199277073500ce0198445043e0f5c02188a508fa01343e088072c4a0c4c07291d8809b44740a4806e8087087c3914033888a087c35381b90592066200bc02b000e000c1398043002e00ca021c02d0dae0044001803901d23b9201cc003310e1afc0bc8b1d033d00ce00180e91d7d005e01588cb01d2039400b402d805a0044019806901d23bc2019c02d00d200b40158067072a000c01880e901ca3b8c6de919f043e111406a85230936622c02f817902ba09342348134805b00ac0748032805700c421c4017800636dc24d8e6680270ab427a87b1101d004624380110026005c222803100565ef411394eb01d23a52015c0110026019c01880fb014d005e001803114a1004e18a800700ce004cb128801111a11f43ac901301f64cfa009c007000609ca008c0e9002201a43958741000600c4042883900263a4474a84450442585c0fe823909ca3a3c9ca80b51b55004e18a8003009a16dc0cc9395042a087c59e8ba6802301a40338003006203ec0728dab1b7a36dc18a86ad3065000e01680110026022c0348087272a006c08280030086005c01c80110026022c0348087272a0414001806501ae1f0401590c1013a16da015c1050022004c0458069010e4e5410c801b005a000c018812d0056195c03096c902420224219806d01720dca032c017005a004c04580690006340466e8cff0cae1ab4085809119e5010e842908702d2331a01cc0130022006c0458069010e00b40018031025a131401191f5007100b60098017066e004400180310026022c096800900d2021c03d80db00f20b9c12340178026022c0348011010e131420a80388027004400b80fa802304140038003006200440348013005a3ff4aa1804300f6160c066806504de0ba412390de80cb00440348105000e00b47fe80132a86160c0668031000601ec9658459146a06dc2fe84b50e525cf42f5806b0b7500b60828007002201a4016817f082a0752016c011020a001c034813a80270194009801100d20414003802d1ffa4e544658a4080cb0044034810e8067001c73f402d802201a40018105000e004c9ca901720261aa42db807d020a001c0088069146a000c80b90130d5200cc0818c9a802700440348105000e14f2008c0030026004424d86e68023000c009802d00221ab43538f7901d21d02016c003020a001c0098a1b0052067c1c988230dcd0046001801300220f44bea86e6802300cc9ca8003020a001c0098a1b033e00b468388cb01ae02c432b806100223dea016c033272a000c08280070026286c0cf86a91a06232c06b80b10cae01847bb8011a8621a8c07c86df01ca00440324027afa222dc0604013805a009c00984c501ce126c2cc857880f70e041c283272a15009e06c80ad2faa004c09884e5004e01ec15386e5020238dc1018e2a8203004cbea80ad02621394013807b054e1b9406c811f01c6040208fc20301c60be2013c027002604142629395023e0a8c1888579033208641f0411f8026009cbea8105098a0a9c2bc9395023e2cda098c02f0026000c54d40d9815a036401397d5272a004c08284c502620a9c15183110af204cc155819901d208646214133898a02b406c80130af25f5438a4131815a036401397d5272a04149c0811f84c65f4206cc0212eca047a013c027047a012c056d7d501170414003933e80974b440cf4027805a04140038fe9005a004c013805b072600ac4118436804f00cc11990688027004c03e802d11c601f4082800701b22da2009c02700fa00b4009804a80fb000c03e404b8116195c0cf91950936012a009c10500ce195c016800300c250c407c932d028a022c00993950b6e04e2013c033020a019c016800302620f8c01380610116004c9ca85b706661882013c03302620f8c30d8067005a000c045819f0266009c5ff408b820a) (ReplayFast.packedGroup 6 0xe4c330921b0012000c018801d0cc20004150801500360af49ca8017000e009400c8be6802f024c00082a1002a0af49ca801b0012000c80b812b0a42403c7f3805317c10056001801f202e404c010900a8013000c018801d0cc20004a6b82a1001a002400d97d529fa47fc20280152a06005c16798bf03c9005e1c49315015500260018031003a198400683932436007404980171ffa405c007901500121ab4119805a802f00740038031012640e48138109041e08cc00b401d800200c400e80070046519c0534025890e001c018801b001a0004152829b01264e541dd81130415008e00e81ed003f001c001803120a2415c0109052803b000c805801d2026007c010c00105420a9c15283110e3a0f7c466401f803a405cc0e8037001d00760188fdb0006402c00082a1054e0a94006801b057a003c9ca981d0436405c14d81ce800300040038104800300042734019809e001c049800d00620e4c00c83bb2436041a00cc093006204ba00bc0991971003e049800320163fa400b8ca6800300340018031005e01a417382e1001e067c01484bd0716006415186950192000400d810b01aa007c1f981810cc247d4030866d004602bcba680cb034e102c385401985ce0b840068069001e067c25e838b0572000600c806905c20494006800f033e12f401482e70c22000c01780750001006603482e1024a0034007819f097a00a41738611000600640ee801c803f00340ee828500ea037417382e1097a0e2c001803102160354c6483f314fe5d4c06781810cc20294b6485fe8003202400c854d0002038402f9621003e01842a381a88003003400185f307fa14e42f1863d075a4c4c000401f816602dc02c9744803b049400680030032153400e80c50c7a12d4261808e803b00bc996840b096613042f992e28033129425c400f801a1844001802f2952074c04a84b9024a0094a2693f5097e003a008c257055e06ca007d32d08150036049800f001a006c00c8011000e404a008c74d0006003c0068019003a00440b79145043614548e780071be10076003900a8033003400c8021003601a453a92b928b20a9c272801f01ca007200fce2b1c6a080c71b401d9ec23dcc1018f708033003400d8011001e000c9ca804b02de058c8a2910d004e33f467b821b239e5f54628400d8022003c006800320f641fc00c84912729006600e8069210a000c83f8173112a007c663834b0032126c84190870516383a00fc00320fe60cc1888625086d00760038fe880230044007800700d2139a008c4c5090e004400d801d21e61aa487b863b146e15e200ec0110036003c24393950006131435386ad21d243bc87a82410142309c2bc801f0e290046006800f210a1a9c84180071fd2035421b400f8062003cbea80a6801f00c4813800d806200348248007001a28bc007800d0056004400e93950052067c1c9882300b20024034802d303a00cc071813d1c5e071471640339dba3b6c0e28ba4805b1074127401d893600340fb4019aeca467c194893b0031003e006801119e50036008802b001a020c007801d083a4e54636849b26fd00760038ffd00d233847a8801d0d4e337c07d80e51891003e008800d0106001c0079887003a329c68080690185003e04180070062329c0cf800f025a340467e8431013e2d82007c069007100360168033069600349ca981d0062007400780690211003e409812a801b00b41a59395102600cc02e800307260034007925d01764cfa006c02b005a0d2c9ca821b001a204c5f1802d06964e54015821b006660741ec803100d201eca1380bd0b0616241a58029033e4e5402e803509be13ec2e6866d138900d6017812707de1fbc9578188806700b4015803300620d2c9ca88131fb60d2c9ca881300620f640cf8009006a10ecc188057106604745f8888123d2071c0f04035848a00c45f48df900fe3a2a019c02d005613141a58007272a086c20e800d1ffa067c0048047174100b6015802d090e4e54019819f001200740198069006200d40249053043610740068c0c806b00c41fb86df04360032019c813202500b60158487272a00cc01a8813005a3ff201ac031072600a40cf80691046002400e86a7006a071c00691dd0436380a01ac6df0092303a019c3d908761e34c1880570d4e20e435a8813006600245f18069185100ce0388d56805b607436386a9003900ae2438003002200b487293950066204c015403387b200a40cf8061006a17dc2358033038e00341f78143042a1eec3f78589007a14bc05c82a70546246ca748372806b000c3f14033800604fa016c4c50af203a40018ede8057000c8054011800600c40088017005600b40cf939500d200cc01a90b31196411a01ac017000600c41ec9051002e000c06b88cb108a42f4aa88ebe8067000c01898871ede3c940b48f6c805b005c0088003093609ea015c02b0006005c805402b802e000c0188487000e4e544099046802f00ac003821f002e111400894eb006600b41cf8195106a1efc8868891274601bcab1962508fa09fc19d8353062e207440688af04be12bc04d926f239500b610f84450d6e13c4279826708fa228c45287c10f5601bcb12832d005900ce015821f088a005ca7580110e1a0664110818d0f861eac27884f30eba01bcab1802d829a0d4c8d8402b802e1acc222801100ce))) (q (ReplayFast.packedGroup 4 0x519c0ff82d1034a03442314009818e121c9ca80010012037c3bd800b0a6e07a2004c00d001600249c684870c261612006c0df0ef6002c243865f00c64e5404686b112c9002e00087d88013121c9ca800f00160f6c06f81c10012081cafb80a9255220f442385a10f6a45148b0803f2f2206140d1855705e61ae419880128013037c007800b00121fa4bc882a7001a49b49e9400d87b600441cd85a100e61fa4bc8800d0382046c0d187f90f720442006c6b9038212ac01f87b90f6a1fe441e977b03460ef41ac82ef0dc2152c2e1800c801311c41ed80df0016003c008839b086651c42d0849d038220fc3db90fd077a07e401f803d2ef6068c2a585c3022e09fc00a8175095210f43ea800906ed00560008b1a802307041ed8833107620e441f87b721fa1fbc04283bd007e068cbc881850d72152c2e180fd022e0bcc37083310a5a2134156400f80160f6c06f874d2af6070410e958b24e220cc2e187b721fa00fcbbd81a30aa2045c17983590dc2003629682db102a21ca005c3db0016087400583db09aa47b2005c4cf07b6132c00540098002158a001c5b9008100060068001054a0a8400186110021000e056800300121dec00e8ffd00020a9419094d7001a04ac00780670bba01440779394801f00243bd800e8013007400680030062) (q (ReplayFast.packedGroup 3 0x6ba001c0010006250c0768f370007031c0048003021a121c2bc80010a4d000e06f84870232000c9ca800d271a0454031865f072a582c0078011002602140bd940122c20f4c00580172542005200bc0012d1e0c7c00680df0006197c1c8877b0336486c4838097057e519c0408a61133a04a402a401580024d7a009c0010d621ab49af80010cbe0e4406f877b243614c4000865f0722188a008c0010d86000408c80df00060034031865f0ef600440758e5304b610cc0fa85ef0bf60542008c0011ead003e000812301bd0036031937d0081000e03183910005002e000968f063e0c6432f806301be1dec069890726fa) (ReplayFast.packedGroup 0 0x400380028003139c24380010009000e06380030a2a0104051848701ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35747 : (runProg 6 (evenMask 217) (s35747,get4 s35747 0) p35747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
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
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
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
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h75 h77 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35747 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7610,(R u65 Z19 65)⟩,⟨Z1070,Z5093,Z1070,Z1070⟩,⟨Z1858,Z6845,Z1858,Z1858⟩,⟨(R u49 Z2499 49),Z7235,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z289,Z3761,Z7762,Z289⟩,⟨(R u32 Z1210 32),Z5353,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,(R Z6941 u77 77),Z2004,Z2004⟩,⟨(R Z2781 u114 114),(R Z7329 u75 75),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z501,Z4152,Z501,Z501⟩,⟨(R u96 Z1445 96),Z5839,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,(R (R Z7033 u55 55) u119 119),Z2168,Z2168⟩,⟨(R Z3048 u121 121),(R (R (R Z7407 u55 55) u77 77) u119 119),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z894,Z4883,Z894,Z894⟩,⟨(R u96 Z1644 96),Z6750,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2318,Z7153,Z2318,Z2318⟩,⟨(R Z3235 u55 55),Z7492,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7645,(R u65 Z71 65)⟩,⟨Z1108,Z5150,Z1108,Z1108⟩,⟨(R (R Z1897 u5 5) u33 33),Z6873,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2647,Z7271,Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3813,(R (R Z7792 u55 55) u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5399,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z6964,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2888 u119 119),(R Z7356 u75 75),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z567,Z4572,Z567,Z567⟩,⟨(R u89 Z1505 89),(R Z6313 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2192,(R (R Z7053 u75 75) u77 77),Z2192,Z2192⟩,⟨Z3098,(R Z7427 u77 77),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4927,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1749,(R Z6771 u75 75),Z1749,Z1749⟩,⟨(R u48 Z2359 48),Z7171,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7528,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z172,Z3645,(R (R Z7669 u55 55) u119 119),Z172⟩,⟨Z1138,Z5188,Z1138,Z1138⟩,⟨Z1934,Z6899,Z1934,Z1934⟩,⟨(R Z2677 u114 114),(R (R Z7293 u75 75) u77 77),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z377,Z3854,(R (R Z7814 u55 55) u119 119),Z377⟩,⟨Z1347,Z5564,Z1347,Z1347⟩,⟨(R u112 Z2074 112),Z6994,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2968 u50 50),(R (R (R Z7373 u55 55) u75 75) u119 119),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z631 9),Z4743,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1548 96),(R (R Z6638 u55 55) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2238 u75 75),(R Z7075 u77 77),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3140,(R Z7454 u77 77),Z3140,Z3140⟩⟩,⟨⟨Z992,Z5000,Z992,Z992⟩,⟨Z1796,(R (R (R Z6789 u55 55) u77 77) u119 119),Z1796,Z1796⟩,⟨(R u48 Z2405 48),(R Z7188 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,Z7555,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3703,(R (R Z7737 u55 55) u119 119),(R u65 Z233 65)⟩,⟨Z1175,Z5251,Z1175,Z1175⟩,⟨Z1969,(R Z6922 u75 75),Z1969,Z1969⟩,⟨(R Z2731 u119 119),(R Z7312 u75 75),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z405,Z3881,Z7831,Z405⟩,⟨(R u89 Z1388 89),Z5691,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7014,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3015,(R Z7389 u75 75),Z3015,Z3015⟩⟩,⟨⟨Z735,Z4777,Z735,Z735⟩,⟨(R u32 Z1581 32),(R (R Z6727 u55 55) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),(R (R Z7114 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,(R (R (R Z7475 u55 55) u77 77) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z1028,Z5057,Z1028,Z1028⟩,⟨Z1827,Z6813,Z1827,Z1827⟩,⟨(R u112 Z2437 112),(R (R Z7211 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3460,Z7577,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,Z7621,(R u65 Z27 65)⟩,⟨Z1088,Z5109,Z1088,Z1088⟩,⟨Z1865,(R (R Z6852 u55 55) u119 119),Z1865,Z1865⟩,⟨(R u113 Z2516 113),Z7249,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z294,Z3765,Z7766,Z294⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,(R Z6945 u77 77),Z2016,Z2016⟩,⟨(R Z2786 u114 114),(R Z7334 u75 75),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z507 u73 73),Z4232,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1452 96),Z5849,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2172,(R Z7037 u75 75),Z2172,Z2172⟩,⟨Z3054,(R Z7411 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4892,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6755,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2332,Z7157,Z2332,Z2332⟩,⟨Z3253,(R (R Z7497 u55 55) u119 119),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,Z7650,(R u65 Z118 65)⟩,⟨Z1122,Z5156,Z1122,Z1122⟩,⟨Z1918,(R (R Z6879 u55 55) u119 119),Z1918,Z1918⟩,⟨(R (R Z2651 u50 50) u51 51),Z7278,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3826,Z7796,Z333⟩,⟨Z1325,Z5404,Z1325,Z1325⟩,⟨(R u48 Z2045 48),Z6968,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2898 49),(R Z7360 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨Z1519,(R (R (R Z6333 u55 55) u77 77) u119 119),Z1519,Z1519⟩,⟨Z2205,(R Z7059 u75 75),Z2205,Z2205⟩,⟨Z3104,(R Z7431 u77 77),Z3104,Z3104⟩⟩,⟨⟨Z969,Z4936,Z969,Z969⟩,⟨(R Z1759 u114 114),(R (R (R Z6775 u55 55) u75 75) u119 119),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2375 112),(R Z7175 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R (R Z7535 u55 55) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z183,Z3652,(R (R Z7674 u55 55) u119 119),Z183⟩,⟨Z1142,Z5196,Z1142,Z1142⟩,⟨Z1951,Z6909,Z1951,Z1951⟩,⟨(R u49 Z2686 49),(R (R Z7298 u75 75) u77 77),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z382,Z3866,Z7818,Z382⟩,⟨Z1351,Z5570,Z1351,Z1351⟩,⟨Z2086,Z7000,Z2086,Z2086⟩,⟨Z2988,(R Z7377 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z679,Z4749,Z679,Z679⟩,⟨(R u96 Z1558 96),(R (R Z6658 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,(R Z7079 u77 77),Z2242,Z2242⟩,⟨Z3147,(R Z7458 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z1012,Z5017,Z1012,Z1012⟩,⟨Z1812,Z6793,Z1812,Z1812⟩,⟨(R u48 Z2409 48),(R Z7193 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R (R Z7563 u55 55) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z261,Z3710,(R (R Z7744 u55 55) u119 119),Z261⟩,⟨Z1186,Z5271,Z1186,Z1186⟩,⟨Z1973,(R Z6926 u75 75),Z1973,Z1973⟩,⟨Z2744,(R (R (R Z7316 u55 55) u75 75) u119 119),Z2744,Z2744⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3885,(R (R Z7837 u55 55) u119 119),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u89 Z1399 89),Z5707,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2142,(R (R Z7018 u55 55) u119 119),Z2142,Z2142⟩,⟨(R Z3023 u51 51),(R (R (R Z7393 u55 55) u75 75) u119 119),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4797,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1601 96),(R Z6733 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z7129,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R (R (R Z7479 u55 55) u77 77) u119 119),Z3190,Z3190⟩⟩,⟨⟨Z1035,Z5066,Z1035,Z1035⟩,⟨Z1844,Z6821,Z1844,Z1844⟩,⟨(R u48 Z2468 48),Z7217,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3489,(R (R Z7593 u55 55) u119 119),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3572,Z7626,(R u65 Z63 65)⟩,⟨(R Z1093 u81 81),Z5128,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1869,Z6862,Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z7255,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3773,(R (R Z7772 u55 55) u119 119),Z298⟩,⟨(R u96 Z1238 96),Z5380,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6950,Z2025,Z2025⟩,⟨(R Z2864 u55 55),(R Z7338 u75 75),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u9 Z516 9),Z4352,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1466,(R (R Z6085 u55 55) u119 119),Z1466,Z1466⟩,⟨Z2179,Z7041,Z2179,Z2179⟩,⟨Z3080,(R Z7417 u77 77),Z3080,Z3080⟩⟩,⟨⟨(R Z930 u81 81),Z4907,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6760 u55 55) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2343 u77 77),(R (R Z7163 u55 55) u119 119),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3261 u119 119),Z7502,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3632,Z7658,(R Z139 u75 75)⟩,⟨Z1127,Z5170,Z1127,Z1127⟩,⟨Z1923,Z6883,Z1923,Z1923⟩,⟨Z2662,(R (R Z7283 u55 55) u119 119),Z2662,Z2662⟩⟩,⟨⟨Z349,Z3830,Z7802,Z349⟩,⟨(R u89 Z1336 89),Z5413,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2058 112),Z6974,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2910 49),(R Z7364 u75 75),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R Z616 u75 75),Z4688,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1530 32),(R Z6341 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2217,(R Z7063 u75 75),Z2217,Z2217⟩,⟨Z3126,(R Z7446 u77 77),Z3126,Z3126⟩⟩,⟨⟨(R Z983 u81 81),Z4971,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1763 u114 114),(R Z6779 u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2385 112),(R Z7180 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,Z7540,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z190,Z3661,(R (R Z7678 u55 55) u119 119),Z190⟩,⟨Z1146,Z5206,Z1146,Z1146⟩,⟨Z1956,(R (R Z6913 u55 55) u119 119),Z1956,Z1956⟩,⟨(R u49 Z2699 49),(R (R (R (R Z7303 u55 55) u75 75) u77 77) u119 119),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z389,Z3873,Z7822,Z389⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨Z2095,(R (R Z7005 u55 55) u119 119),Z2095,Z2095⟩,⟨(R Z2995 u121 121),(R Z7381 u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z714,Z4758,Z714,Z714⟩,⟨Z1572,(R (R Z6692 u55 55) u119 119),Z1572,Z1572⟩,⟨(R u48 Z2249 48),Z7088,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3154 u121 121),(R (R (R Z7464 u55 55) u77 77) u119 119),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1817,Z6800,Z1817,Z1817⟩,⟨(R u112 Z2429 112),(R (R (R Z7198 u55 55) u77 77) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7569,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z275,Z3722,(R (R Z7750 u55 55) u119 119),Z275⟩,⟨(R Z1197 u119 119),Z5294,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1977,(R Z6930 u75 75),Z1977,Z1977⟩,⟨(R Z2755 u50 50),(R Z7320 u75 75),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u9 Z460 9),Z4044,(R (R Z7845 u55 55) u119 119),(R u9 Z460 9)⟩,⟨(R u32 Z1418 32),Z5768,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2153,Z7022,Z2153,Z2153⟩,⟨Z3032,(R Z7397 u75 75),Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4847,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z6741,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z7135,Z2295,Z2295⟩,⟨Z3203,(R (R (R Z7483 u55 55) u77 77) u119 119),Z3203,Z3203⟩⟩,⟨⟨Z1040,Z5072,Z1040,Z1040⟩,⟨Z1848,(R (R Z6825 u55 55) u119 119),Z1848,Z1848⟩,⟨(R u112 Z2473 112),(R (R Z7223 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,Z7597,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3589,Z7630,(R u65 Z67 65)⟩,⟨Z1101,Z5136,Z1101,Z1101⟩,⟨Z1874,Z6866,Z1874,Z1874⟩,⟨(R Z2626 u119 119),Z7265,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z309,Z3799,Z7781,Z309⟩,⟨(R u96 Z1245 96),Z5393,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2029 u119 119),Z6959,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2879,(R Z7342 u75 75),Z2879,Z2879⟩⟩,⟨⟨(R u9 Z525 9),Z4536,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u89 Z1497 89),(R Z6263 u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2184,Z7048,Z2184,Z2184⟩,⟨Z3088,(R Z7421 u77 77),Z3088,Z3088⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4919,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6766 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2347 u77 77),(R (R Z7167 u55 55) u119 119),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7510,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3639,(R (R Z7663 u55 55) u119 119),Z160⟩,⟨Z1131,Z5177,Z1131,Z1131⟩,⟨Z1929,Z6894,Z1929,Z1929⟩,⟨Z2673,(R (R Z7289 u55 55) u119 119),Z2673,Z2673⟩⟩,⟨⟨Z353,Z3847,Z7807,Z353⟩,⟨(R u89 Z1340 89),Z5497,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2067 112),(R (R Z6978 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2956,(R Z7369 u75 75),Z2956,Z2956⟩⟩,⟨⟨Z622,Z4734,Z622,Z622⟩,⟨(R u32 Z1534 32),(R (R Z6556 u55 55) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2227,(R Z7069 u77 77),Z2227,Z2227⟩,⟨Z3133,(R Z7450 u77 77),Z3133,Z3133⟩⟩,⟨⟨(R Z988 u81 81),Z4994,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6784 u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2389 112),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,(R (R Z7548 u55 55) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3670,Z7685,(R u65 Z221 65)⟩,⟨Z1159,Z5233,Z1159,Z1159⟩,⟨Z1960,(R (R Z6917 u75 75) u77 77),Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R Z7307 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z400,Z3877,(R (R Z7827 u55 55) u119 119),Z400⟩,⟨(R Z1381 u25 25),Z5685,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2104 u33 33),Z7009,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3000,(R Z7385 u75 75),Z3000,Z3000⟩⟩,⟨⟨(R Z719 u77 77),Z4764,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1577 32),(R Z6716 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),Z7108,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R Z7471 u77 77),Z3163,Z3163⟩⟩,⟨⟨Z1023,Z5046,Z1023,Z1023⟩,⟨Z1821,Z6808,Z1821,Z1821⟩,⟨(R u112 Z2433 112),Z7202,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3452,Z7573,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z283,Z3756,Z7754,Z283⟩,⟨Z1201,Z5328,Z1201,Z1201⟩,⟨Z1990,(R Z6934 u77 77),Z1990,Z1990⟩,⟨Z2763,(R Z7325 u75 75),Z2763,Z2763⟩⟩,⟨⟨(R u9 Z469 9),Z4104,Z7852,(R u9 Z469 9)⟩,⟨(R u32 Z1430 32),Z5784,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,Z7028,Z2164,Z2164⟩,⟨Z3043,(R Z7402 u77 77),Z3043,Z3043⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4876,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z6746,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2312,Z7143,Z2312,Z2312⟩,⟨Z3210,(R Z7487 u77 77),Z3210,Z3210⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5081,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1853,Z6841,Z1853,Z1853⟩,⟨(R u112 Z2477 112),Z7230,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3505,Z7606,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7611,(R u65 Z20 65)⟩,⟨Z1071,Z5096,Z1071,Z1071⟩,⟨Z1859,Z6846,Z1859,Z1859⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7236,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z291,Z3762,(R (R Z7763 u55 55) u119 119),Z291⟩,⟨(R u32 Z1218 32),Z5356,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,(R (R (R Z6942 u55 55) u77 77) u119 119),Z2007,Z2007⟩,⟨(R Z2782 u114 114),(R Z7330 u75 75),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z502,Z4160,Z502,Z502⟩,⟨(R u96 Z1446 96),Z5841,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2169,Z7034,Z2169,Z2169⟩,⟨(R Z3049 u121 121),(R Z7408 u77 77),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4885,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6751,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,(R (R Z7154 u55 55) u119 119),Z2326,Z2326⟩,⟨(R Z3236 u55 55),Z7493,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z7646,Z87⟩,⟨Z1112,Z5151,Z1112,Z1112⟩,⟨Z1899,(R (R Z6874 u55 55) u119 119),Z1899,Z1899⟩,⟨Z2648,Z7272,Z2648,Z2648⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3816,(R (R Z7793 u55 55) u119 119),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5401,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2039 48),Z6965,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2890 u119 119),(R Z7357 u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z588,Z4576,Z588,Z588⟩,⟨Z1507,(R Z6315 u77 77),Z1507,Z1507⟩,⟨Z2201,(R Z7054 u75 75),Z2201,Z2201⟩,⟨Z3099,(R Z7428 u77 77),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4929,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1751,(R Z6772 u75 75),Z1751,Z1751⟩,⟨(R u48 Z2360 48),Z7172,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7530,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3647,Z7671,Z173⟩,⟨Z1139,Z5189,Z1139,Z1139⟩,⟨Z1937,(R Z6901 u75 75),Z1937,Z1937⟩,⟨(R Z2678 u114 114),(R (R Z7294 u75 75) u77 77),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z378,Z3855,Z7815,Z378⟩,⟨Z1348,Z5565,Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z6995,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2970 u50 50),(R Z7374 u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4744,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1549 96),(R (R Z6639 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2239 u75 75),(R Z7076 u77 77),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3141,(R Z7455 u77 77),Z3141,Z3141⟩⟩,⟨⟨Z993,Z5001,Z993,Z993⟩,⟨Z1799,(R Z6790 u77 77),Z1799,Z1799⟩,⟨(R u48 Z2406 48),(R Z7189 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3380,Z7556,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3704,Z7738,(R u65 Z239 65)⟩,⟨Z1177,Z5254,Z1177,Z1177⟩,⟨Z1970,(R Z6923 u75 75),Z1970,Z1970⟩,⟨Z2734,(R Z7313 u75 75),Z2734,Z2734⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3882,Z7832,(R u9 (R u1 Z408 1) 9)⟩,⟨(R u89 Z1390 89),Z5692,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7015,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3018,(R Z7390 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z747,Z4789,Z747,Z747⟩,⟨(R u32 Z1582 32),Z6728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z7116,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,(R Z7476 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z1030,Z5059,Z1030,Z1030⟩,⟨Z1828,(R (R Z6814 u55 55) u119 119),Z1828,Z1828⟩,⟨(R u48 Z2456 48),Z7213,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,Z7589,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R (R Z7623 u55 55) u119 119),(R u65 Z30 65)⟩,⟨(R Z1089 u81 81),Z5111,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1866,(R (R Z6859 u55 55) u119 119),Z1866,Z1866⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z7250,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z295,Z3767,Z7767,Z295⟩,⟨(R u96 Z1232 96),Z5374,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z6946,Z2018,Z2018⟩,⟨Z2840,(R Z7335 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R Z508 u73 73),Z4292,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,(R Z7038 u77 77),Z2176,Z2176⟩,⟨Z3060,(R Z7413 u77 77),Z3060,Z3060⟩⟩,⟨⟨Z920,Z4899,Z920,Z920⟩,⟨(R u96 Z1658 96),Z6757,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2333,Z7158,Z2333,Z2333⟩,⟨(R Z3258 u119 119),Z7498,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7651,(R u65 Z126 65)⟩,⟨Z1124,Z5165,Z1124,Z1124⟩,⟨Z1919,(R (R Z6880 u55 55) u119 119),Z1919,Z1919⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7279 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3827,Z7798,Z336⟩,⟨Z1327,Z5406,Z1327,Z1327⟩,⟨(R u48 Z2047 48),Z6969,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2901 49),(R Z7361 u75 75),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z606,Z4632,Z606,Z606⟩,⟨(R u32 Z1521 32),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2209,(R Z7060 u75 75),Z2209,Z2209⟩,⟨Z3105,(R Z7432 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z971,Z4940,Z971,Z971⟩,⟨Z1760,(R Z6776 u75 75),Z1760,Z1760⟩,⟨(R u112 Z2376 112),(R Z7176 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,Z7537,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3656,Z7675,Z186⟩,⟨Z1143,Z5200,Z1143,Z1143⟩,⟨Z1953,Z6910,Z1953,Z1953⟩,⟨(R u49 Z2687 49),(R (R Z7300 u75 75) u77 77),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z383,Z3868,(R (R Z7819 u55 55) u119 119),Z383⟩,⟨Z1352,Z5571,Z1352,Z1352⟩,⟨(R u9 Z2087 9),Z7001,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2991,(R Z7378 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z688,Z4751,Z688,Z688⟩,⟨(R u96 Z1559 96),(R (R Z6660 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),(R Z7080 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3151,(R Z7459 u77 77),Z3151,Z3151⟩⟩,⟨⟨Z1014,Z5019,Z1014,Z1014⟩,⟨Z1813,Z6794,Z1813,Z1813⟩,⟨(R u48 Z2410 48),(R Z7195 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,Z7564,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3713,Z7745,(R (R Z268 u2 2) u5 5)⟩,⟨Z1188,Z5285,Z1188,Z1188⟩,⟨Z1974,(R Z6927 u75 75),Z1974,Z1974⟩,⟨Z2748,(R Z7317 u75 75),Z2748,Z2748⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3886,(R (R Z7839 u55 55) u119 119),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u89 Z1401 89),Z5732,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2143,Z7019,Z2143,Z2143⟩,⟨(R Z3025 u51 51),(R (R (R Z7394 u55 55) u75 75) u119 119),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4819,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1602 96),Z6734,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z7131,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3193,(R Z7480 u77 77),Z3193,Z3193⟩⟩,⟨⟨Z1036,Z5067,Z1036,Z1036⟩,⟨Z1845,Z6822,Z1845,Z1845⟩,⟨(R u48 Z2469 48),Z7218,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3491,Z7594,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3575,(R (R Z7627 u55 55) u119 119),(R u65 Z64 65)⟩,⟨(R Z1094 u81 81),Z5131,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1870,Z6863,Z1870,Z1870⟩,⟨(R u113 Z2615 113),Z7256,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z299,Z3774,Z7775,Z299⟩,⟨(R u96 Z1241 96),Z5381,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2026 u119 119),Z6952,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2865 u55 55),(R (R (R Z7339 u55 55) u75 75) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z518,Z4400,Z518,Z518⟩,⟨Z1474,(R Z6173 u77 77),Z1474,Z1474⟩,⟨Z2180,Z7044,Z2180,Z2180⟩,⟨Z3081,(R Z7418 u77 77),Z3081,Z3081⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4909,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6762,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2344 u77 77),Z7164,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3262 u119 119),Z7505,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7660,Z141⟩,⟨Z1128,Z5172,Z1128,Z1128⟩,⟨Z1924,Z6884,Z1924,Z1924⟩,⟨Z2663,Z7286,Z2663,Z2663⟩⟩,⟨⟨Z350,Z3831,Z7803,Z350⟩,⟨(R u89 Z1337 89),Z5414,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2061 112),Z6975,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7365 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z617,Z4692,Z617,Z617⟩,⟨(R u32 Z1531 32),(R Z6343 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2218,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2218,Z2218⟩,⟨Z3127,(R Z7447 u77 77),Z3127,Z3127⟩⟩,⟨⟨(R Z984 u81 81),Z4973,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1765,(R Z6780 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2386 112),(R Z7181 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R (R Z7542 u55 55) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z191,Z3663,(R (R Z7682 u55 55) u119 119),Z191⟩,⟨Z1147,Z5213,Z1147,Z1147⟩,⟨Z1957,Z6914,Z1957,Z1957⟩,⟨(R u49 Z2700 49),(R (R Z7304 u75 75) u77 77),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z391,Z3874,(R (R Z7823 u55 55) u119 119),Z391⟩,⟨Z1369,Z5670,Z1369,Z1369⟩,⟨(R u9 Z2096 9),Z7006,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7382 u75 75),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z715,Z4760,Z715,Z715⟩,⟨(R u32 Z1574 32),Z6713,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2253 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3156 u121 121),(R Z7468 u77 77),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1019,Z5041,Z1019,Z1019⟩,⟨Z1818,(R (R Z6802 u55 55) u119 119),Z1818,Z1818⟩,⟨(R u112 Z2430 112),(R Z7199 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,Z7570,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z276,Z3724,Z7751,Z276⟩,⟨(R Z1198 u119 119),Z5296,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1978,(R Z6931 u75 75),Z1978,Z1978⟩,⟨(R Z2756 u50 50),(R Z7322 u75 75),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u9 Z463 9),Z4056,(R (R Z7849 u55 55) u119 119),(R u9 Z463 9)⟩,⟨(R u32 Z1419 32),Z5770,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,(R (R Z7023 u55 55) u119 119),Z2156,Z2156⟩,⟨Z3033,(R Z7398 u77 77),Z3033,Z3033⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4860,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z6742,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2300,Z7136,Z2300,Z2300⟩,⟨Z3206,(R (R (R Z7484 u55 55) u77 77) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z1041,Z5076,Z1041,Z1041⟩,⟨Z1850,Z6827,Z1850,Z1850⟩,⟨(R u112 Z2474 112),Z7225,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,Z7600,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3591,Z7631,(R u65 Z68 65)⟩,⟨Z1102,Z5137,Z1102,Z1102⟩,⟨Z1879,Z6867,Z1879,Z1879⟩,⟨Z2628,Z7266,Z2628,Z2628⟩⟩,⟨⟨Z310,Z3800,(R (R Z7783 u55 55) u119 119),Z310⟩,⟨(R u96 Z1247 96),Z5395,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,Z6961,Z2030,Z2030⟩,⟨Z2882,(R Z7353 u75 75),Z2882,Z2882⟩⟩,⟨⟨(R u9 Z528 9),Z4560,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u89 Z1499 89),(R Z6267 u75 75),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2185,(R (R Z7049 u55 55) u119 119),Z2185,Z2185⟩,⟨Z3092,(R Z7422 u77 77),Z3092,Z3092⟩⟩,⟨⟨Z936,Z4920,Z936,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6767 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2349 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7524,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z7665,Z161⟩,⟨Z1133,Z5179,Z1133,Z1133⟩,⟨Z1930,Z6895,Z1930,Z1930⟩,⟨Z2674,Z7290,Z2674,Z2674⟩⟩,⟨⟨Z354,Z3848,(R (R Z7808 u55 55) u119 119),Z354⟩,⟨(R u89 Z1341 89),Z5525,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2070 112),Z6980,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R Z7370 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z624 9),Z4737,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1535 32),(R (R Z6586 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,(R Z7070 u77 77),Z2229,Z2229⟩,⟨Z3134,(R Z7451 u77 77),Z3134,Z3134⟩⟩,⟨⟨Z989,Z4995,Z989,Z989⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6786 u77 77),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2390 112),(R Z7185 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,Z7549,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3675,Z7686,(R u65 Z226 65)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨Z1962,(R Z6918 u75 75),Z1962,Z1962⟩,⟨(R u113 Z2724 113),(R Z7308 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z401,Z3878,(R (R Z7828 u55 55) u119 119),Z401⟩,⟨(R Z1383 u25 25),Z5686,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2110,Z7011,Z2110,Z2110⟩,⟨Z3002,(R Z7386 u75 75),Z3002,Z3002⟩⟩,⟨⟨(R Z720 u77 77),Z4766,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1578 32),Z6722,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z7109,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,(R Z7472 u77 77),Z3167,Z3167⟩⟩,⟨⟨Z1024,Z5049,Z1024,Z1024⟩,⟨Z1822,Z6809,Z1822,Z1822⟩,⟨(R u112 Z2434 112),Z7203,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R (R Z7574 u55 55) u119 119),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z285,Z3758,(R (R Z7755 u55 55) u119 119),Z285⟩,⟨(R u32 Z1203 32),Z5333,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1995,(R Z6936 u77 77),Z1995,Z1995⟩,⟨Z2764,(R Z7326 u75 75),Z2764,Z2764⟩⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨Z1437,Z5817,Z1437,Z1437⟩,⟨Z2165,Z7030,Z2165,Z2165⟩,⟨Z3044,(R Z7404 u77 77),Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4879,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1639 32),Z6747,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2313,Z7144,Z2313,Z2313⟩,⟨Z3211,(R Z7488 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5082,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1854,Z6842,Z1854,Z1854⟩,⟨(R u112 Z2478 112),Z7231,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3506,Z7607,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R (R Z7614 u55 55) u119 119),(R u65 Z23 65)⟩,⟨Z1082,Z5107,Z1082,Z1082⟩,⟨Z1860,Z6847,Z1860,Z1860⟩,⟨(R u113 Z2511 113),Z7237,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3763,(R (R Z7764 u55 55) u119 119),Z292⟩,⟨(R u32 Z1219 32),Z5357,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,(R Z6943 u77 77),Z2010,Z2010⟩,⟨(R Z2783 u114 114),(R Z7331 u75 75),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z504,Z4168,Z504,Z504⟩,⟨(R u96 Z1450 96),Z5842,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z7035,Z2170,Z2170⟩,⟨(R Z3051 u121 121),(R Z7409 u77 77),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4887,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6752,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2327,Z7155,Z2327,Z2327⟩,⟨Z3249,Z7495,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7647,(R u65 Z115 65)⟩,⟨Z1113,Z5153,Z1113,Z1113⟩,⟨Z1905,Z6877,Z1905,Z1905⟩,⟨(R (R Z2649 u50 50) u51 51),Z7273,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z3817,Z7794,Z329⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5402,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z6966,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2891 u119 119),(R (R (R Z7358 u55 55) u75 75) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z590,Z4584,Z590,Z590⟩,⟨(R u89 Z1510 89),(R Z6321 u77 77),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2203,(R Z7056 u75 75),Z2203,Z2203⟩,⟨Z3101,(R Z7429 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4930,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1753,(R Z6773 u75 75),Z1753,Z1753⟩,⟨(R u48 Z2361 48),(R (R Z7173 u75 75) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z179,Z3649,Z7672,Z179⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨Z1943,(R Z6902 u77 77),Z1943,Z1943⟩,⟨(R Z2680 u114 114),(R (R Z7295 u75 75) u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z379,Z3860,Z7816,Z379⟩,⟨Z1349,Z5566,Z1349,Z1349⟩,⟨Z2083,Z6996,Z2083,Z2083⟩,⟨(R Z2971 u50 50),(R Z7375 u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z671,Z4745,Z671,Z671⟩,⟨(R u96 Z1556 96),(R (R Z6640 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2240 u75 75),(R Z7077 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3145,(R Z7456 u77 77),Z3145,Z3145⟩⟩,⟨⟨Z999,Z5014,Z999,Z999⟩,⟨Z1808,(R Z6791 u77 77),Z1808,Z1808⟩,⟨(R u48 Z2407 48),(R Z7190 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R (R Z7557 u55 55) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3706,Z7739,(R Z244 u77 77)⟩,⟨Z1180,Z5256,Z1180,Z1180⟩,⟨Z1971,(R Z6924 u75 75),Z1971,Z1971⟩,⟨Z2742,(R Z7314 u75 75),Z2742,Z2742⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3883,(R (R Z7833 u55 55) u119 119),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1395,Z5703,Z1395,Z1395⟩,⟨Z2136,Z7016,Z2136,Z2136⟩,⟨(R Z3020 u51 51),(R Z7391 u75 75),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z749,Z4791,Z749,Z749⟩,⟨(R u96 Z1599 96),Z6731,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z7117,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,(R Z7477 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z1031,Z5061,Z1031,Z1031⟩,⟨Z1834,Z6817,Z1834,Z1834⟩,⟨(R u48 Z2460 48),Z7214,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3540,Z7624,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z1090 u81 81),Z5113,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1867,Z6860,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z7251,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z3769,Z7768,Z296⟩,⟨(R u96 Z1235 96),Z5376,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6947,Z2021,Z2021⟩,⟨Z2852,(R Z7336 u75 75),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u73 73),Z4296,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1457 96),Z5858,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2177,Z7039,Z2177,Z2177⟩,⟨Z3061,(R Z7414 u77 77),Z3061,Z3061⟩⟩,⟨⟨Z923,Z4904,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2335,(R (R Z7159 u55 55) u119 119),Z2335,Z2335⟩,⟨(R Z3259 u119 119),Z7499,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7653,(R u65 Z127 65)⟩,⟨Z1125,Z5166,Z1125,Z1125⟩,⟨Z1920,Z6881,Z1920,Z1920⟩,⟨Z2659,Z7281,Z2659,Z2659⟩⟩,⟨⟨Z347,Z3828,(R (R Z7799 u55 55) u119 119),Z347⟩,⟨(R Z1330 u25 25),Z5407,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2048 48),Z6970,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2904 49),(R Z7362 u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z612 u75 75),Z4652,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1522 32),(R (R (R Z6335 u55 55) u77 77) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2212,(R Z7061 u75 75),Z2212,Z2212⟩,⟨Z3112,(R Z7433 u77 77),Z3112,Z3112⟩⟩,⟨⟨Z979,Z4946,Z979,Z979⟩,⟨(R Z1761 u114 114),(R Z6777 u75 75),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2377 112),(R Z7178 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,Z7538,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z188,Z3658,Z7676,Z188⟩,⟨Z1144,Z5201,Z1144,Z1144⟩,⟨Z1954,Z6911,Z1954,Z1954⟩,⟨(R u49 Z2688 49),(R (R Z7301 u75 75) u77 77),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z3869,Z7820,Z385⟩,⟨Z1353,Z5575,Z1353,Z1353⟩,⟨(R u9 Z2090 9),Z7003,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R (R Z7379 u55 55) u75 75) u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z694,Z4752,Z694,Z694⟩,⟨(R u96 Z1560 96),(R (R Z6689 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),(R Z7081 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3152 u121 121),(R Z7460 u77 77),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1016,Z5030,Z1016,Z1016⟩,⟨Z1814,Z6796,Z1814,Z1814⟩,⟨(R u48 Z2411 48),(R Z7196 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,Z7565,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3715,Z7747,(R (R Z270 u2 2) u5 5)⟩,⟨Z1191,Z5291,Z1191,Z1191⟩,⟨Z1975,(R (R (R Z6928 u55 55) u75 75) u119 119),Z1975,Z1975⟩,⟨Z2750,(R Z7318 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3976,Z7841,(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1411 u75 75),Z5764,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2144,Z7020,Z2144,Z2144⟩,⟨Z3030,(R Z7395 u75 75),Z3030,Z3030⟩⟩,⟨⟨(R Z774 u77 77),Z4824,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1603 96),Z6736,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3201,(R Z7481 u77 77),Z3201,Z3201⟩⟩,⟨⟨Z1038,Z5069,Z1038,Z1038⟩,⟨Z1846,Z6823,Z1846,Z1846⟩,⟨(R u48 Z2471 48),Z7219,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,Z7595,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3579,(R (R Z7628 u55 55) u119 119),(R u65 Z65 65)⟩,⟨Z1095,Z5132,Z1095,Z1095⟩,⟨Z1871,Z6864,Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z7257,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3793,(R (R Z7778 u55 55) u119 119),Z300⟩,⟨(R u96 Z1242 96),Z5390,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2027 u119 119),Z6953,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2866,(R Z7340 u75 75),Z2866,Z2866⟩⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨Z1486,(R Z6175 u77 77),Z1486,Z1486⟩,⟨Z2181,Z7046,Z2181,Z2181⟩,⟨Z3086,(R (R (R Z7419 u55 55) u77 77) u119 119),Z3086,Z3086⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4915,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1712,(R (R Z6764 u75 75) u77 77),Z1712,Z1712⟩,⟨(R Z2345 u77 77),Z7165,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7506,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z7661,Z158⟩,⟨Z1129,Z5173,Z1129,Z1129⟩,⟨Z1925,Z6887,Z1925,Z1925⟩,⟨Z2671,(R (R Z7287 u55 55) u119 119),Z2671,Z2671⟩⟩,⟨⟨Z351,Z3832,(R (R Z7804 u55 55) u119 119),Z351⟩,⟨(R u89 Z1338 89),Z5417,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2064 112),Z6976,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2950,(R (R (R Z7366 u55 55) u75 75) u119 119),Z2950,Z2950⟩⟩,⟨⟨(R u9 Z619 9),Z4716,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1532 32),(R (R Z6477 u55 55) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2223,(R Z7067 u75 75),Z2223,Z2223⟩,⟨Z3130,(R Z7448 u77 77),Z3130,Z3130⟩⟩,⟨⟨(R Z985 u81 81),Z4975,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1770,(R Z6781 u77 77),Z1770,Z1770⟩,⟨(R u112 Z2387 112),(R Z7182 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,Z7544,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z192,Z3665,(R (R Z7683 u55 55) u119 119),Z192⟩,⟨Z1148,Z5219,Z1148,Z1148⟩,⟨Z1958,Z6915,Z1958,Z1958⟩,⟨(R u113 Z2712 113),(R (R Z7305 u75 75) u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z392,Z3875,Z7825,Z392⟩,⟨Z1378,Z5680,Z1378,Z1378⟩,⟨(R u9 Z2099 9),Z7007,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7383 u75 75),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z716,Z4761,Z716,Z716⟩,⟨(R u32 Z1575 32),Z6714,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2254 48),Z7100,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3157 u121 121),(R Z7469 u77 77),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1021,Z5043,Z1021,Z1021⟩,⟨Z1819,Z6804,Z1819,Z1819⟩,⟨(R u112 Z2431 112),(R Z7200 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,Z7571,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z277,Z3738,Z7752,Z277⟩,⟨(R Z1199 u119 119),Z5308,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1984,(R Z6932 u77 77),Z1984,Z1984⟩,⟨(R Z2757 u50 50),(R Z7323 u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u9 Z465 9),Z4084,(R (R Z7850 u55 55) u119 119),(R u9 Z465 9)⟩,⟨(R u32 Z1424 32),Z5772,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2159,Z7026,Z2159,Z2159⟩,⟨Z3034,(R Z7399 u77 77),Z3034,Z3034⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4861,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z6743,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2304,Z7137,Z2304,Z2304⟩,⟨Z3207,(R (R (R Z7485 u55 55) u77 77) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z1042,Z5078,Z1042,Z1042⟩,⟨Z1851,Z6828,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z7226,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3501,(R (R Z7601 u55 55) u119 119),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3594,Z7632,(R u65 Z69 65)⟩,⟨Z1104,Z5140,Z1104,Z1104⟩,⟨(R (R Z1894 u5 5) u33 33),Z6868,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2645,(R (R Z7268 u55 55) u119 119),Z2645,Z2645⟩⟩,⟨⟨Z320,Z3810,(R (R Z7787 u55 55) u119 119),Z320⟩,⟨(R u89 Z1281 89),Z5396,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2032 48),Z6962,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2885,(R Z7354 u75 75),Z2885,Z2885⟩⟩,⟨⟨Z531,Z4564,Z531,Z531⟩,⟨Z1501,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1501,Z1501⟩,⟨Z2188,Z7051,Z2188,Z2188⟩,⟨Z3093,(R Z7424 u77 77),Z3093,Z3093⟩⟩,⟨⟨Z941,Z4921,Z941,Z941⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6769 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2351 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7525,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3642,Z7666,(R (R Z164 u2 2) u3 3)⟩,⟨Z1134,Z5181,Z1134,Z1134⟩,⟨Z1931,Z6896,Z1931,Z1931⟩,⟨(R Z2675 u114 114),Z7291,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z360,Z3849,Z7810,Z360⟩,⟨(R u89 Z1342 89),Z5549,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2071 112),Z6981,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R Z7371 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z628,Z4739,Z628,Z628⟩,⟨(R u96 Z1546 96),(R (R Z6588 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,(R Z7072 u77 77),Z2236,Z2236⟩,⟨Z3135,(R Z7452 u77 77),Z3135,Z3135⟩⟩,⟨⟨Z990,Z4996,Z990,Z990⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6787 u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2401,(R Z7186 u75 75),Z2401,Z2401⟩,⟨Z3372,Z7550,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3680,Z7687,(R u65 Z227 65)⟩,⟨(R Z1172 u55 55),Z5248,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1966,(R Z6919 u75 75),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z7310 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z403,Z3879,(R (R Z7829 u55 55) u119 119),Z403⟩,⟨Z1385,Z5687,Z1385,Z1385⟩,⟨(R Z2130 u121 121),(R (R Z7012 u55 55) u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3006,(R Z7387 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R Z721 u77 77),Z4767,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1579 32),Z6725,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z7111,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3176,(R Z7473 u77 77),Z3176,Z3176⟩⟩,⟨⟨Z1025,Z5052,Z1025,Z1025⟩,⟨Z1824,Z6810,Z1824,Z1824⟩,⟨(R u112 Z2435 112),Z7208,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,Z7575,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z286,Z3759,Z7758,Z286⟩,⟨(R u32 Z1206 32),Z5338,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2001 u55 55),(R Z6937 u77 77),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2776,(R Z7327 u75 75),Z2776,Z2776⟩⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5819,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2166,(R (R Z7031 u55 55) u119 119),Z2166,Z2166⟩,⟨(R Z3046 u121 121),(R Z7405 u77 77),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4880,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),(R Z6748 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,(R (R Z7148 u55 55) u119 119),Z2314,Z2314⟩,⟨Z3224,Z7489,Z3224,Z3224⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5086,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1856,Z6843,Z1856,Z1856⟩,⟨(R u112 Z2481 112),Z7232,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3510,(R (R Z7608 u55 55) u119 119),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z7619 u55 55) u119 119),(R u65 Z24 65)⟩,⟨Z1083,Z5108,Z1083,Z1083⟩,⟨Z1863,Z6849,Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z7248,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3764,(R (R Z7765 u55 55) u119 119),Z293⟩,⟨(R u32 Z1221 32),Z5361,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,(R Z6944 u77 77),Z2014,Z2014⟩,⟨(R Z2785 u114 114),(R Z7333 u75 75),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z506 u73 73),Z4176,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1451 96),Z5848,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,Z7036,Z2171,Z2171⟩,⟨Z3052,(R Z7410 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4888,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z6754,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2329,Z7156,Z2329,Z2329⟩,⟨Z3250,Z7496,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R Z7648 u55 55) u119 119),(R u65 Z117 65)⟩,⟨Z1114,Z5155,Z1114,Z1114⟩,⟨Z1911,(R (R Z6878 u55 55) u119 119),Z1911,Z1911⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7274 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z330,Z3823,Z7795,Z330⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨(R u48 Z2044 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2895 49),(R Z7359 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z591,Z4600,Z591,Z591⟩,⟨(R Z1516 u77 77),(R Z6323 u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2204,(R Z7058 u75 75),Z2204,Z2204⟩,⟨Z3103,(R (R (R Z7430 u55 55) u77 77) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z967,Z4935,Z967,Z967⟩,⟨Z1756,(R Z6774 u75 75),Z1756,Z1756⟩,⟨(R u48 Z2364 48),(R Z7174 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,Z7533,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z180,Z3651,Z7673,Z180⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨Z1950,Z6904,Z1950,Z1950⟩,⟨Z2681,(R (R Z7297 u75 75) u77 77),Z2681,Z2681⟩⟩,⟨⟨Z380,Z3861,Z7817,Z380⟩,⟨Z1350,Z5568,Z1350,Z1350⟩,⟨Z2084,(R (R Z6997 u55 55) u119 119),Z2084,Z2084⟩,⟨Z2984,(R Z7376 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z676,Z4747,Z676,Z676⟩,⟨(R u96 Z1557 96),Z6651,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2241 u75 75),(R (R (R Z7078 u55 55) u77 77) u119 119),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3146,(R (R (R Z7457 u55 55) u77 77) u119 119),Z3146,Z3146⟩⟩,⟨⟨Z1005,Z5015,Z1005,Z1005⟩,⟨Z1810,(R Z6792 u77 77),Z1810,Z1810⟩,⟨(R u48 Z2408 48),(R Z7192 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3385,(R (R Z7562 u55 55) u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z7740,Z247⟩,⟨Z1185,Z5260,Z1185,Z1185⟩,⟨Z1972,(R Z6925 u75 75),Z1972,Z1972⟩,⟨Z2743,(R Z7315 u75 75),Z2743,Z2743⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3884,Z7836,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1397 89),Z5704,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2140,Z7017,Z2140,Z2140⟩,⟨(R Z3021 u51 51),(R (R (R Z7392 u55 55) u75 75) u119 119),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z770,Z4793,Z770,Z770⟩,⟨(R u96 Z1600 96),(R Z6732 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z7128,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3189,(R Z7478 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z1034,Z5065,Z1034,Z1034⟩,⟨Z1843,Z6819,Z1843,Z1843⟩,⟨(R u48 Z2465 48),Z7215,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3488,Z7592,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3569,Z7625,(R u65 Z62 65)⟩,⟨(R Z1091 u81 81),Z5114,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1868,Z6861,Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R (R Z7253 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z297,Z3771,Z7770,Z297⟩,⟨(R u96 Z1236 96),Z5378,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2024 u119 119),Z6949,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2853,(R Z7337 u75 75),Z2853,Z2853⟩⟩,⟨⟨(R Z510 u73 73),Z4308,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1458 96),Z5871,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2178,Z7040,Z2178,Z2178⟩,⟨Z3073,(R Z7416 u77 77),Z3073,Z3073⟩⟩,⟨⟨Z926,Z4905,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,Z7160,Z2338,Z2338⟩,⟨Z3260,Z7500,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7656 u55 55) u119 119),(R u65 Z130 65)⟩,⟨Z1126,Z5168,Z1126,Z1126⟩,⟨Z1922,Z6882,Z1922,Z1922⟩,⟨Z2661,Z7282,Z2661,Z2661⟩⟩,⟨⟨Z348,Z3829,Z7801,Z348⟩,⟨(R u89 Z1335 89),Z5409,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2050 48),Z6972,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2907 49),(R Z7363 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z614 u75 75),Z4668,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1523 32),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2214,(R Z7062 u75 75),Z2214,Z2214⟩,⟨Z3115,(R Z7444 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z980,Z4960,Z980,Z980⟩,⟨(R Z1762 u114 114),(R Z6778 u75 75),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2378 112),(R Z7179 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,Z7539,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z189,Z3660,Z7677,Z189⟩,⟨Z1145,Z5202,Z1145,Z1145⟩,⟨Z1955,Z6912,Z1955,Z1955⟩,⟨(R u49 Z2698 49),(R (R Z7302 u75 75) u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z386,Z3870,Z7821,Z386⟩,⟨Z1359,Z5582,Z1359,Z1359⟩,⟨(R u9 Z2093 9),Z7004,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7380 u75 75),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z697,Z4754,Z697,Z697⟩,⟨(R u96 Z1561 96),(R (R Z6690 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),Z7082,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3153 u121 121),(R Z7461 u77 77),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1017,Z5032,Z1017,Z1017⟩,⟨Z1815,Z6797,Z1815,Z1815⟩,⟨(R u112 Z2428 112),(R Z7197 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,Z7568,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3716,Z7749,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1196 u119 119),Z5292,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1976,(R Z6929 u75 75),Z1976,Z1976⟩,⟨Z2754,(R Z7319 u75 75),Z2754,Z2754⟩⟩,⟨⟨Z459,Z4012,(R (R Z7843 u55 55) u119 119),Z459⟩,⟨(R u32 Z1414 32),Z5766,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2145,Z7021,Z2145,Z2145⟩,⟨Z3031,(R Z7396 u75 75),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4842,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z6738,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,Z7134,Z2292,Z2292⟩,⟨Z3202,(R Z7482 u77 77),Z3202,Z3202⟩⟩,⟨⟨Z1039,Z5071,Z1039,Z1039⟩,⟨Z1847,Z6824,Z1847,Z1847⟩,⟨(R u112 Z2472 112),Z7221,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,Z7596,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3586,(R (R Z7629 u55 55) u119 119),(R u65 Z66 65)⟩,⟨Z1099,Z5134,Z1099,Z1099⟩,⟨Z1873,(R (R Z6865 u55 55) u119 119),Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R (R Z7261 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3794,Z7779,Z308⟩,⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2028 u119 119),(R (R Z6955 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2878,(R Z7341 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z522,Z4492,Z522,Z522⟩,⟨(R Z1489 u25 25),(R Z6247 u75 75),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2182,Z7047,Z2182,Z2182⟩,⟨Z3087,(R Z7420 u77 77),Z3087,Z3087⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4917,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1723,(R Z6765 u75 75),Z1723,Z1723⟩,⟨(R Z2346 u77 77),Z7166,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7508 u55 55) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z7662,Z159⟩,⟨Z1130,Z5174,Z1130,Z1130⟩,⟨Z1927,Z6891,Z1927,Z1927⟩,⟨Z2672,(R (R Z7288 u55 55) u119 119),Z2672,Z2672⟩⟩,⟨⟨Z352,Z3842,Z7806,Z352⟩,⟨(R u89 Z1339 89),Z5488,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2065 112),Z6977,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2952,(R Z7368 u75 75),Z2952,Z2952⟩⟩,⟨⟨Z621,Z4733,Z621,Z621⟩,⟨(R u32 Z1533 32),(R (R Z6554 u55 55) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,(R Z7068 u77 77),Z2226,Z2226⟩,⟨Z3131,(R (R (R Z7449 u55 55) u77 77) u119 119),Z3131,Z3131⟩⟩,⟨⟨(R Z986 u81 81),Z4992,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6783 u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2388 112),(R Z7183 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z193,Z3668,(R (R Z7684 u55 55) u119 119),Z193⟩,⟨Z1154,Z5228,Z1154,Z1154⟩,⟨Z1959,Z6916,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R (R Z7306 u75 75) u77 77),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,Z3876,Z7826,Z398⟩,⟨Z1380,Z5683,Z1380,Z1380⟩,⟨(R u9 Z2102 9),Z7008,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2999,(R (R (R Z7384 u55 55) u75 75) u119 119),Z2999,Z2999⟩⟩,⟨⟨(R Z718 u77 77),Z4762,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1576 32),(R Z6715 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2255 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R (R (R Z7470 u55 55) u77 77) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z1022,Z5045,Z1022,Z1022⟩,⟨Z1820,Z6805,Z1820,Z1820⟩,⟨(R u112 Z2432 112),(R Z7201 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,Z7572,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z282,Z3739,Z7753,Z282⟩,⟨(R Z1200 u119 119),Z5309,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1988,(R Z6933 u77 77),Z1988,Z1988⟩,⟨(R Z2759 u50 50),(R Z7324 u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u9 Z466 9),Z4100,(R (R Z7851 u55 55) u119 119),(R u9 Z466 9)⟩,⟨(R u32 Z1425 32),Z5777,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,(R (R Z7027 u55 55) u119 119),Z2162,Z2162⟩,⟨Z3035,(R Z7401 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4866,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),(R (R Z6744 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2306,(R (R Z7141 u55 55) u119 119),Z2306,Z2306⟩,⟨Z3208,(R Z7486 u77 77),Z3208,Z3208⟩⟩,⟨⟨Z1044,Z5080,Z1044,Z1044⟩,⟨Z1852,Z6839,Z1852,Z1852⟩,⟨(R u112 Z2476 112),Z7229,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3503,Z7605,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3595,Z7643,(R u65 Z70 65)⟩,⟨Z1105,Z5149,Z1105,Z1105⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6870 u55 55) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2646,Z7270,Z2646,Z2646⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3811,(R (R Z7791 u55 55) u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5397,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),Z6963,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2887 u119 119),(R Z7355 u75 75),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R u89 Z1503 89),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2189,Z7052,Z2189,Z2189⟩,⟨Z3094,(R Z7425 u77 77),Z3094,Z3094⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4923,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6770 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z7170,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7527 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3644,Z7668,(R (R Z165 u2 2) u3 3)⟩,⟨Z1137,Z5182,Z1137,Z1137⟩,⟨Z1932,(R (R Z6897 u55 55) u119 119),Z1932,Z1932⟩,⟨(R Z2676 u114 114),Z7292,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z365,Z3852,(R (R Z7813 u55 55) u119 119),Z365⟩,⟨(R u89 Z1343 89),Z5559,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u112 Z2073 112),Z6992,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2967 u50 50),(R Z7372 u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4741,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1547 96),(R (R Z6637 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2237 u75 75),(R Z7073 u77 77),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3139,(R Z7453 u77 77),Z3139,Z3139⟩⟩,⟨⟨Z991,Z4998,Z991,Z991⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6788 u77 77),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),(R Z7187 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3375,(R (R Z7553 u55 55) u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3684,Z7734,(R u65 Z232 65)⟩,⟨(R Z1173 u55 55),Z5250,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1967,(R Z6920 u75 75),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R Z7311 u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z404,Z3880,Z7830,Z404⟩,⟨(R Z1386 u25 25),Z5689,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7013,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3012,(R (R (R Z7388 u55 55) u75 75) u119 119),Z3012,Z3012⟩⟩,⟨⟨Z723,Z4768,Z723,Z723⟩,⟨(R u32 Z1580 32),Z6726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z7112,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3179,(R Z7474 u77 77),Z3179,Z3179⟩⟩,⟨⟨Z1027,Z5056,Z1027,Z1027⟩,⟨Z1826,Z6812,Z1826,Z1826⟩,⟨(R u112 Z2436 112),Z7209,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3458,Z7576,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z287,Z3760,(R (R Z7759 u55 55) u119 119),Z287⟩,⟨(R u32 Z1209 32),Z5339,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2002 u55 55),(R Z6940 u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2780,(R (R (R Z7328 u55 55) u75 75) u119 119),Z2780,Z2780⟩⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,⟨(R u96 Z1444 96),Z5833,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,(R (R Z7032 u55 55) u119 119),Z2167,Z2167⟩,⟨(R Z3047 u121 121),(R Z7406 u77 77),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z883,Z4881,Z883,Z883⟩,⟨(R u96 Z1643 96),(R Z6749 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2315,Z7152,Z2315,Z2315⟩,⟨Z3234,Z7491,Z3234,Z3234⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5087,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1857,(R (R Z6844 u55 55) u119 119),Z1857,Z1857⟩,⟨(R u112 Z2487 112),(R (R Z7234 u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3515,Z7609,Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35747 ok35747)
