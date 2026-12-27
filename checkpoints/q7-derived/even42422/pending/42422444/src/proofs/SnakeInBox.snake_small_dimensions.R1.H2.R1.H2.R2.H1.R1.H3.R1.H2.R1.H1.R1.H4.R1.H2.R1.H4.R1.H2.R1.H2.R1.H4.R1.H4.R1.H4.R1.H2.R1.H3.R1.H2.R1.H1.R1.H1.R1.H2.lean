import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954873085252239432) (lf 57349) (lf 57349)) (node (lf 131403519221931) (lf 9371720700947792756776) (lf 131403519221931) (lf 131403519221931)) (node (lf 65427317907539) (lf 666609713080860684) (lf 65427317907539) (lf 65427317907539)) (lf 69827243729007)) (node (node (lf 86321394720907) (lf 7822194185559232315408) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825639465) (lf 7896107278036934131756) (lf 3825639465) (lf 3825639465)) (node (lf 6376087583) (lf 81368424169492) (lf 6376087583) (lf 6376087583)) (lf 3473695)) (node (node (lf 47830836387863) (lf 7895963151853741735960) (lf 47830836387863) (lf 47830836387863)) (node (lf 466977) (lf 9371846809433940754486) (lf 466977) (lf 466977)) (node (lf 16846250155) (lf 945866977925742628) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 270365) (lf 6641611578635998052380) (lf 270365) (lf 270365)) (node (lf 100344827939109294114897932) (lf 8657895492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135043461982863572) (lf 1099009158747635816) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878297595049787416))) (node (node (node (lf 2483200005) (lf 6641512492847125954576) (lf 2483200005) (lf 2483200005)) (node (lf 3288702993) (lf 7379517376979811090472) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 76972793823244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099197104318)) (node (node (lf 43433863667727) (lf 8043591143241168617488) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845873339) (lf 7379508373079091216430) (lf 16845873339) (lf 16845873339)) (node (lf 778333) (lf 945838390623109142) (lf 778333) (lf 778333)) (lf 3375405)) (node (node (lf 1253401) (lf 7600842268271616311320) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 74775448027144) (lf 1630403) (lf 1630403)) (node (lf 1135039063399415980) (lf 1099008059235991588) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3211631)) (node (node (lf 22542605918217) (lf 8855274910680699322396) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 1098993765584617505) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204310192311) (lf 1080971123422527516))) (node (node (node (lf 40134926016521) (lf 7600761199080276983824) (lf 40134926016521) (lf 40134926016521)) (node (lf 16241868980) (lf 9371873823335123632168) (lf 16241868980) (lf 16241868980)) (node (lf 16711884953) (lf 909805195020763150) (lf 16711884953) (lf 16711884953)) (lf 3326211)) (node (node (lf 82209907429036952849055752) (lf 9371927853336512643088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107357) (lf 9371900848231422787630) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 4563714084) (lf 1925351) (lf 1925351)) (lf 3506491)) (node (node (lf 12550643851) (lf 7896107267041817853976) (lf 12550643851) (lf 12550643851)) (node (lf 1468220762757849094) (lf 945837291111456788) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507191861423) (lf 1098971775352242218) (lf 132507191861423) (lf 132507191861423)) (lf 3424633)) (node (node (lf 102815948431499) (lf 6641602572536254922782) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174948557) (lf 675614715459846152) (lf 16174948557) (lf 16174948557)) (lf 1153058410180837560) (lf 878301994170105896))) (node (node (node (lf 9597722763) (lf 9297870661063897497616) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 7600869300864496861228) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 1098956382189453326) (lf 6241820749) (lf 6241820749)) (lf 3211543)) (node (node (lf 46732801122323) (lf 7379409281792660979736) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325111) (lf 7822338320538517733428) (lf 12819325111) (lf 12819325111)) (node (lf 565285) (lf 1107978974740693028) (lf 565285) (lf 565285)) (lf 3424585)) (node (node (lf 10537312397) (lf 6641584557038233780252) (lf 10537312397) (lf 10537312397)) (node (lf 1486237360290627659) (lf 129749620129825) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443662547) (lf 1126030756914511940) (lf 16443662547) (lf 16443662547)) (lf 878285499884830736)) (node (node (lf 97318390292621) (lf 7527082316872943042590) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 765686708007419912) (lf 1744981) (lf 1744981)) (lf 9372076526007534436538) (lf 918841538044854318)))) (node (node (node (node (lf 155655) (lf 963882483530252364) (lf 155655) (lf 155655)) (node (lf 855780697969082510) (lf 7527055300772736909352) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 65426780905495) (lf 765688905285795852) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186097745982)) (node (node (lf 112711552966797) (lf 6641611572038928285712) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 7896125292435443646508) (lf 12416639157) (lf 12416639157)) (node (lf 8523604047) (lf 945837291111743508) (lf 8523604047) (lf 8523604047)) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 6715389545532692463640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96718788214909369626001440) (lf 7822338331533634011208) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7584194605) (lf 1098989367538040868) (lf 7584194605) (lf 7584194605)) (lf 3424597)) (node (node (lf 1319069) (lf 7895990175650529263644) (lf 1319069) (lf 1319069)) (node (lf 1062963875027697804) (lf 130850541649988) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1135043461982617780) (lf 927848735823216664))) (node (node (node (lf 2617319431) (lf 7526956208386795044880) (lf 2617319431) (lf 2617319431)) (node (lf 11879702697) (lf 7527172394363048755240) (lf 11879702697) (lf 11879702697)) (node (lf 5973401625) (lf 1125976880844406796) (lf 5973401625) (lf 5973401625)) (lf 1056889)) (node (node (lf 96216999387275) (lf 7822239221555506102288) (lf 96216999387275) (lf 96216999387275)) (node (lf 16845889723) (lf 9371756733043346669614) (lf 16845889723) (lf 16845889723)) (node (lf 761889) (lf 1098960780235407382) (lf 761889) (lf 761889)) (lf 3506477)) (node (node (lf 84628054252200188107194376) (lf 7379508360984463310872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5167980613) (lf 639588115115261964) (lf 5167980613) (lf 5167980613)) (node (lf 69826572574799) (lf 1108016358136594468) (lf 69826572574799) (lf 69826572574799)) (lf 3309935)) (node (node (lf 89462576903014139050622984) (lf 7896125283639350624284) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436465229) (lf 5460866824533992112136) (lf 5436465229) (lf 5436465229)) (lf 9372058511608756486326) (lf 878296495940796446))) (node (node (node (lf 110512261243017) (lf 8855139796094808195088) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538661720085) (lf 9371909852132142661672) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844770185298) (lf 1098956382188896270) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3482023)) (node (node (lf 114908697059465) (lf 6420169582758764707864) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 6979633188) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 14698143883) (lf 6346391615862070296604) (lf 14698143883) (lf 14698143883)) (node (lf 1646665) (lf 891795194289332246) (lf 1646665) (lf 1646665)) (node (lf 9372026984762365821102) (lf 115455700910148) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3244411)) (node (node (lf 1053944579064422538) (lf 7600833264370896437278) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948497) (lf 891787497707962376) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 954870334661230632))) (node (node (node (lf 1171595) (lf 7379454313390888255504) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407757334) (lf 9371756731943835041836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853197) (lf 81366410887188) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 46732801187861) (lf 8855148807692109463576) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 7822347327737772490804) (lf 12819292335) (lf 12819292335)) (node (lf 7047028777) (lf 115454224400420) (lf 7047028777) (lf 7047028777)) (lf 3195211)) (node (node (lf 14832607389) (lf 7895963154052764991516) (lf 14832607389) (lf 14832607389)) (node (lf 8634004080183119200394) (lf 108856349081633) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023667) (lf 909835983359918150) (lf 2023667) (lf 2023667)) (lf 878296495001272336)) (node (node (lf 130304812884109) (lf 7379535385880762466334) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327672045637) (lf 74773770567688) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792886373586534460) (lf 900827139937992756)))) (node (node (node (node (lf 1589386) (lf 1144030866671910996) (lf 1589386) (lf 1589386)) (node (lf 1071961176731410574) (lf 9371729708147047514152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804116164807) (lf 76972793561100) (lf 135804116164807) (lf 135804116164807)) (lf 140204578889919)) (node (node (lf 918828892453707914) (lf 7822203192758487072784) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 7822347323339725979692) (lf 12416622745) (lf 12416622745)) (node (lf 17114587355) (lf 1125981278890917908) (lf 17114587355) (lf 17114587355)) (lf 3424553)) (node (node (lf 84023517546408279781031942) (lf 7822194189957278826520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2105535) (lf 9371900862525073948744) (lf 2105535) (lf 2105535)) (node (lf 68726792233005) (lf 1071972167417741348) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)) (node (node (lf 3020234789) (lf 7527082315773431414812) (lf 3020234789) (lf 3020234789)) (node (lf 61028197556295) (lf 945864778902454305) (lf 61028197556295) (lf 61028197556295)) (lf 1684415537855774774) (lf 878294296783290396))) (node (node (node (lf 4764852231) (lf 5829873768000938803216) (lf 4764852231) (lf 4764852231)) (node (lf 11879686289) (lf 9371846801737359360040) (lf 11879686289) (lf 11879686289)) (node (lf 14564384981) (lf 666610812592488462) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 113811198713999) (lf 7600959357463881646096) (lf 113811198713999) (lf 113811198713999)) (node (lf 2056379) (lf 7527172397661583638574) (lf 2056379) (lf 2056379)) (node (lf 1827037) (lf 909809593067536406) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 101715094446217) (lf 9371756720948718764056) (lf 101715094446217) (lf 101715094446217)) (node (lf 5167947781) (lf 891789696731193356) (lf 5167947781) (lf 5167947781)) (node (lf 1648379043718479918) (lf 1126035154961088548) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3457393)) (node (node (lf 101166882300040) (lf 8043735265026314502172) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436448841) (lf 630578721601978376) (lf 5436448841) (lf 5436448841)) (lf 113643749955257345633878072) (lf 900827138461597726))) (node (node (node (lf 109962438312073) (lf 6420178585559972954128) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363716799950966136852) (lf 7379481350381815316524) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16846151899) (lf 765690008958222350) (lf 16846151899) (lf 16846151899)) (lf 3260687)) (node (node (lf 114910844559497) (lf 7600761203478323494936) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564735) (lf 7600896326860307644468) (lf 1564735) (lf 1564735)) (node (lf 958569) (lf 137447141064740) (lf 958569) (lf 958569)) (lf 3522881)) (node (node (lf 119857371906186) (lf 7526983236581629083676) (lf 119857371906186) (lf 119857371906186)) (node (lf 57729259970569) (lf 10805084196) (lf 57729259970569) (lf 57729259970569)) (node (lf 111225898279994892218925104) (lf 130849266532420) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3441021)) (node (node (lf 59926403964965) (lf 8855211861385427648542) (lf 59926403964965) (lf 59926403964965)) (node (lf 1522263958689046546) (lf 1071931485487136776) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 140204713140411) (lf 900827139401121836))) (node (node (node (lf 1663115) (lf 7895963147455695224848) (lf 1663115) (lf 1663115)) (node (lf 16577454263) (lf 7896026213243641315372) (lf 16577454263) (lf 16577454263)) (node (lf 16980353237) (lf 909808493555646484) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 117110136316053) (lf 6346436649659320827928) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325167) (lf 7896161325630509187124) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 134148203773988) (lf 16040960235) (lf 16040960235)) (lf 3391821)) (node (node (lf 10551960982613844549654) (lf 7379472334386467536924) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 44535388921925) (lf 93463052107809) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 1098987168515031110) (lf 2007157) (lf 2007157)) (lf 918841536031588368)) (node (node (lf 25841409253391) (lf 6420241649148895789096) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530389) (lf 1125974681821151240) (lf 119311307530389) (lf 119311307530389)) (lf 139105067180221) (lf 1144021519816441908)))) (node (node (node (node (lf 4630585349) (lf 5829855753602429288464) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 7600869298665473605672) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061571270) (lf 1125976880844144652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310388927)) (node (node (lf 43433863553039) (lf 7527082309176361648144) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 8043735273822407524396) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 82465922514966) (lf 14967038111) (lf 14967038111)) (lf 3195179)) (node (node (lf 100066162573463) (lf 6715398552731947221016) (lf 100066162573463) (lf 100066162573463)) (node (lf 1515697) (lf 9371900865823608832078) (lf 1515697) (lf 1515697)) (node (lf 139104396091565) (lf 134148204068900) (lf 139104396091565) (lf 139104396091565)) (lf 3473761)) (node (node (lf 1324083581899038726) (lf 9371756723147742019612) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 100949364644900102929465414) (lf 1126008766681628705) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905775440087) (lf 927848736091652124))) (node (node (node (lf 1122313) (lf 6641530507245635469328) (lf 1122313) (lf 1122313)) (node (lf 12550856885) (lf 8043699242826365239336) (lf 12550856885) (lf 12550856885)) (node (lf 16711885013) (lf 78067876003854) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 927837191354318991) (lf 8043699229632225706000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 7822338317239982850094) (lf 4094074909) (lf 4094074909)) (node (lf 1810641) (lf 1107967979624628246) (lf 1810641) (lf 1810641)) (lf 3506487)) (node (node (lf 7969822190145161560200) (lf 9371765728147973521432) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 47833655336967) (lf 891790796242821134) (lf 47833655336967) (lf 47833655336967)) (node (lf 140203907735783) (lf 1062942977796112426) (lf 140203907735783) (lf 140203907735783)) (lf 3211639)) (node (node (lf 1342097980676988938) (lf 7527028273677414498334) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027448525) (lf 666607516205088776) (lf 14027448525) (lf 14027448525)) (lf 136905641107641) (lf 1144021518340046878))) (node (node (node (lf 5033271307) (lf 7822131135164449013776) (lf 5033271307) (lf 5033271307)) (node (lf 12685058197) (lf 9371729710346070769708) (lf 12685058197) (lf 12685058197)) (node (lf 9224371956933029675210) (lf 909805197034340366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440913)) (node (node (lf 1543675923) (lf 6346391613663047041048) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 7822320306140008218676) (lf 4228309039) (lf 4228309039)) (node (lf 892997) (lf 93465468026916) (lf 892997) (lf 892997)) (lf 3260743)) (node (node (lf 33537050976269) (lf 8855148809891132719132) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912455614601) (lf 115454224138273) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731607728) (lf 1099008059235991620) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3441023)) (node (node (lf 59926403915789) (lf 7527055295275178770462) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380739748034) (lf 74771354402824) (lf 981902380739748034) (lf 981902380739748034)) (lf 9372081034555501134010) (lf 981891932693938220))) (node (node (node (lf 42333143965709) (lf 6715389541134645952528) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 7822257251347178405932) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1071938082556903444) (lf 16980353181) (lf 16980353181)) (lf 3473693)) (node (node (lf 116560313385109) (lf 7379454317788934766616) (lf 116560313385109) (lf 116560313385109)) (node (lf 516145) (lf 9371909858729212428340) (lf 516145) (lf 516145)) (node (lf 16846282987) (lf 108858631045156) (lf 16846282987) (lf 16846282987)) (lf 3457359)) (node (node (lf 14966579343) (lf 7895981168451274506268) (lf 14966579343) (lf 14966579343)) (node (lf 59928551710733) (lf 111055641018401) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028053) (lf 1107996566927245386) (lf 139104933028053) (lf 139104933028053)) (lf 878287699444989976)) (node (node (lf 91276186993368266130636814) (lf 7527046293573482151976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990910679573217428) (lf 1125974681821446152) (lf 990910679573217428) (lf 990910679573217428)) (lf 9445872513900345000124) (lf 927848738104918074))))) (node (node (node (node (node (lf 90117) (lf 963880284506996808) (lf 90117) (lf 90117)) (node (lf 131403519221903) (lf 6641611585233067819048) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426781003847) (lf 666609715228344332) (lf 65426781003847) (lf 65426781003847)) (lf 69827243663423)) (node (node (lf 95117487743115) (lf 7895981161854204739600) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825639449) (lf 9371846803936382615596) (lf 3825639449) (lf 3825639449)) (node (lf 6376054863) (lf 765693305077186580) (lf 6376054863) (lf 6376054863)) (lf 3490079)) (node (node (lf 47832447000599) (lf 9371702677753190219800) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056825) (lf 7822338321638029361206) (lf 1056825) (lf 1056825)) (node (lf 15772246187) (lf 111057654333476) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 270361) (lf 7379481341585722294300) (lf 270361) (lf 270361)) (node (lf 130305886871693) (lf 17247830084) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135043461982863540) (lf 1108019656671527016) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 878304192119652376))) (node (node (node (lf 4630683653) (lf 6715299469142098378768) (lf 4630683653) (lf 4630683653)) (node (lf 3288670225) (lf 7527091329569755938856) (lf 3288670225) (lf 3288670225)) (node (lf 1777753) (lf 1071933684510654476) (lf 1777753) (lf 1777753)) (lf 9445881518900173848766)) (node (node (lf 81604190059559036492267526) (lf 9371756716550672252944) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 138001394393259) (lf 7527082325669036064814) (lf 138001394393259) (lf 138001394393259)) (node (lf 778321) (lf 82470351699990) (lf 778321) (lf 778321)) (lf 3391789)) (node (node (lf 13745439023113) (lf 7822203197156533583896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 74769341095944) (lf 1663171) (lf 1663171)) (node (lf 1135037413930401964) (lf 1108015258624950308) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3244399)) (node (node (lf 57727112241189) (lf 7822320292945868685340) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 1126015363751493665) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372063017957968363734) (lf 1135014318951071772))) (node (node (node (lf 40134926082057) (lf 7822122127965194256400) (lf 40134926082057) (lf 40134926082057)) (node (lf 16241868982) (lf 7896161319033439420456) (lf 16241868982) (lf 16241868982)) (node (lf 1794139) (lf 945833992576598030) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 79724190736521) (lf 5829873772398985314328) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091067) (lf 7379517383576880857140) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 108856349081636) (lf 1990887) (lf 1990887)) (lf 3522875)) (node (node (lf 14698127499) (lf 9371846792941266337816) (lf 14698127499) (lf 14698127499)) (node (lf 963883583378350274) (lf 1098959680723755028) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 140203773485263) (lf 1107978974741200938) (lf 140203773485263) (lf 140203773485263)) (lf 3449251)) (node (node (lf 837765199746654346) (lf 6862963501421172195358) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432081) (lf 74769341120520) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 900827139132686376))) (node (node (node (lf 1155211) (lf 6346436645261274316816) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 1107963581578412046) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 29139004497941) (lf 7526983234382605828120) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325103) (lf 7896125296833490157620) (lf 12819325103) (lf 12819325103)) (node (lf 16577847527) (lf 1125993373518610468) (lf 16577847527) (lf 16577847527)) (lf 3457353)) (node (node (lf 12684861589) (lf 7527028272577902870556) (lf 12684861589) (lf 12684861589)) (node (lf 1486230763086635018) (lf 137447141048353) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2007283) (lf 1108019656671526980) (lf 2007283) (lf 2007283)) (lf 878287698908119056)) (node (node (lf 103915460059277) (lf 7600869293167915466782) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158341) (lf 765686710423339016) (lf 64327135158341) (lf 64327135158341)) (lf 2072701) (lf 927848737299611694)))) (node (node (node (node (lf 155659) (lf 981896882039767116) (lf 155659) (lf 155659)) (node (lf 1071961176731410602) (lf 7600842277067709333544) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 119311441748167) (lf 76970377641996) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711701987074490430)) (node (node (lf 774704907479523466) (lf 6715398548333900709904) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639145) (lf 8043699245025388494892) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 81370840334356) (lf 8523603999) (lf 8523603999)) (lf 3260711)) (node (node (lf 84023517438318590189256710) (lf 7379472332187444281368) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 9371864833728054919240) (lf 1564861) (lf 1564861)) (node (lf 68727060930637) (lf 1107996566926999588) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)) (node (node (lf 1319065) (lf 8855220867485170778140) (lf 1319065) (lf 1319065)) (node (lf 1062970472097464460) (lf 134148203773985) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023543) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 7822104113566684741648) (lf 4764803079) (lf 4764803079)) (node (lf 11879702673) (lf 7600959370658021179432) (lf 11879702673) (lf 11879702673)) (node (lf 5973385289) (lf 7748542315054057996300) (lf 5973385289) (lf 5973385289)) (lf 1056881)) (node (node (lf 113809185431691) (lf 9371765723749927010320) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845889723) (lf 7379517380278345973806) (lf 16845889723) (lf 16845889723)) (node (lf 729121) (lf 1107967979624366102) (lf 729121) (lf 729121)) (lf 3359023)) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 84122774184073) (lf 84122774184073)) (node (lf 5704851525) (lf 76968230133772) (lf 5704851525) (lf 5704851525)) (node (lf 69826572574767) (lf 1126030756914511908) (lf 69826572574767) (lf 69826572574767)) (lf 3342703)) (node (node (lf 89464347826477860678582280) (lf 8043699236229295472668) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436465225) (lf 630578717038575624) (lf 5436465225) (lf 5436465225)) (lf 66528440393833) (lf 878297595452440606))) (node (node (node (lf 92369178460297) (lf 9371648630159615164432) (lf 92369178460297) (lf 92369178460297)) (node (lf 64325524299813) (lf 9371927866530652176424) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 1107963581577854990) (lf 138003542139091) (lf 138003542139091)) (lf 3514795)) (node (node (lf 114910844559503) (lf 6862891440528599253016) (lf 114910844559503) (lf 114910844559503)) (node (lf 12684992669) (lf 9371765743541136310324) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 130849265991716) (lf 1990851) (lf 1990851)) (lf 3440961)) (node (node (lf 14698373279) (lf 6420178592157042720796) (lf 14698373279) (lf 14698373279)) (node (lf 57729259987013) (lf 2550431777) (lf 57729259987013) (lf 57729259987013)) (node (lf 9372026984762097385646) (lf 1098993765584617540) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3375485)) (node (node (lf 1417261) (lf 7822194193255813709854) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 909801896485879816) (lf 1728595) (lf 1728595)) (lf 69827243499579) (lf 1144021519011135528))) (node (node (node (lf 11476787339) (lf 7527028265980833103888) (lf 11476787339) (lf 11476787339)) (node (lf 12416639127) (lf 7379517379178834346028) (lf 12416639127) (lf 12416639127)) (node (lf 16980353243) (lf 765693303332306964) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 46732801122309) (lf 9150296712871999160344) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292319) (lf 7896134304032744914996) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642281) (lf 6979878948) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 8117414157133615890572) (lf 8043537106642709839900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634058123378647646346) (lf 6979633185) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315731) (lf 945864780378947654) (lf 16846315731) (lf 16846315731)) (lf 878297594512916496)) (node (node (lf 846773498580123788) (lf 7527109338470707314718) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 64327135043605) (lf 1071931485487398920) (lf 64327135043605) (lf 64327135043605)) (lf 139105067245805) (lf 918841538447507508)))) (node (node (node (node (lf 872488965) (lf 981902379597906006) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 6715425583125804515368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 1062926485121433612) (lf 118211661586583) (lf 118211661586583)) (lf 140204578824415)) (node (node (lf 918828892453732493) (lf 9371729694952907980816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 8043708252224643252268) (lf 16711622837) (lf 16711622837)) (node (lf 14967070879) (lf 891794097059708948) (lf 14967070879) (lf 14967070879)) (lf 3457321)) (node (node (lf 100615985504407) (lf 7895981166252251250712) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548473) (lf 9371909869724328706120) (lf 1548473) (lf 1548473)) (node (lf 139104396091627) (lf 1098993765584617508) (lf 139104396091627) (lf 139104396091627)) (lf 3375457)) (node (node (lf 2751766533) (lf 7600869292068403839004) (lf 2751766533) (lf 2751766533)) (node (lf 43435743043599) (lf 108858631045153) (lf 43435743043599) (lf 43435743043599)) (lf 136905775538359) (lf 878296495806578716))) (node (node (node (lf 2617434119) (lf 6198808649475800924176) (lf 2617434119) (lf 2617434119)) (node (lf 16174686381) (lf 7600977385056530694184) (lf 16174686381) (lf 16174686381)) (node (lf 16711885015) (lf 666610817155891214) (lf 16711885015) (lf 16711885015)) (lf 2105585)) (node (node (lf 783713206245908618) (lf 7822320286348798918672) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094124085) (lf 7600959373956556062766) (lf 4094124085) (lf 4094124085)) (node (lf 1827033) (lf 82470351962134) (lf 1827033) (lf 1827033)) (lf 3506485)) (node (node (lf 6789122479188201341064) (lf 7379517368183718068248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5704818693) (lf 945832893064945676) (lf 5704818693) (lf 5704818693)) (node (lf 1648386740299874350) (lf 6979878950) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3482023)) (node (node (lf 1400875) (lf 9371927859933582409756) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 639585916293333000) (lf 5436448785) (lf 5436448785)) (lf 136905775554777) (lf 918841536971112478))) (node (node (node (lf 900812294652559497) (lf 6641539514444890226704) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 7527055302971760164908) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698569931) (lf 78072305451022) (lf 14698569931) (lf 14698569931)) (lf 3293455)) (node (node (lf 7674638256168252850316) (lf 7895909108658213191704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341807) (lf 7822257255745224917044) (lf 4228341807) (lf 4228341807)) (node (lf 860229) (lf 93463052107812) (lf 860229) (lf 860229)) (lf 3547567)) (node (node (lf 119859250970780) (lf 7600770212876601507868) (lf 119859250970780) (lf 119859250970780)) (node (lf 99135164195684672269221896) (lf 8657600548) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507192107185) (lf 134148204068932) (lf 132507192107185) (lf 132507192107185)) (lf 3539325)) (node (node (lf 33538124898317) (lf 9297933719155262193694) (lf 33538124898317) (lf 33538124898317)) (node (lf 1522266157712302098) (lf 1098953083654012936) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 139105067032763) (lf 918841537910636588))) (node (node (node (lf 13624500363) (lf 9371702673355143708688) (lf 13624500363) (lf 13624500363)) (node (lf 16577388695) (lf 9371765739143089799212) (lf 16577388695) (lf 16577388695)) (node (lf 14832803997) (lf 945837291111481364) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 117110136348821) (lf 6420223625954293252120) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 8043735278220454035508) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 135247849619492) (lf 16846266603) (lf 16846266603)) (lf 3457357)) (node (node (lf 10551960982613844549646) (lf 7527046286976412385308) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 51132458688581) (lf 93465468026913) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867061) (lf 945866979402203210) (lf 68727597867061) (lf 68727597867061)) (lf 927848735286345744)) (node (node (lf 61026049810471) (lf 6641602578033813061672) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 8707754990291166740488) (lf 121510330785941) (lf 121510330785941)) (lf 139104664527069) (lf 963877534855512118)))) (node (node (node (node (lf 1409392645) (lf 6198790635077291409424) (lf 1409392645) (lf 1409392645)) (node (lf 3288719377) (lf 7822230227550390878248) (lf 3288719377) (lf 3288719377)) (node (lf 8191327264458147414166) (lf 7453250294686092181516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881521099734106334)) (node (node (lf 25840603750411) (lf 7600869285471334072336) (lf 25840603750411) (lf 25840603750411)) (node (lf 1414197357364871227) (lf 9371900847131911159852) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 17114587343) (lf 765694402843934742) (lf 17114587343) (lf 17114587343)) (lf 3244331)) (node (node (lf 117658348617879) (lf 6862972505321892069400) (lf 117658348617879) (lf 117658348617879)) (node (lf 2105529) (lf 9371927887421373104206) (lf 2105529) (lf 2105529)) (node (lf 132507057627309) (lf 135247849914404) (lf 132507057627309) (lf 132507057627309)) (lf 3490145)) (node (node (lf 1324087979945549830) (lf 7379535384781250838556) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 100949364644900102929432590) (lf 945866977925742625) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775440055) (lf 954870333855924252))) (node (node (node (lf 40134925950981) (lf 6862891436130552741904) (lf 40134925950981) (lf 40134925950981)) (node (lf 16308953269) (lf 9371864816135868874792) (lf 16308953269) (lf 16308953269)) (node (lf 14564368537) (lf 765690004797423630) (lf 14564368537) (lf 14564368537)) (lf 3260675)) (node (node (lf 927837191354310794) (lf 9371864802941729341456) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107765) (lf 9371864819434403758126) (lf 8389107765) (lf 8389107765)) (node (lf 1777873) (lf 1125982378402545686) (lf 1777873) (lf 1777873)) (lf 3359035)) (node (node (lf 10671595659) (lf 7527172385566955733016) (lf 10671595659) (lf 10671595659)) (node (lf 1468220762757857351) (lf 78072305164302) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132507192058063) (lf 909820590197129258) (lf 132507192058063) (lf 132507192058063)) (lf 3252619)) (node (node (lf 1342104577746755594) (lf 8043537107742221467678) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027448521) (lf 7305577260705321746440) (lf 14027448521) (lf 14027448521)) (lf 1153058410315284696) (lf 878296496611885096))) (node (node (node (lf 2885804043) (lf 7895918111459421437968) (lf 2885804043) (lf 2885804043)) (node (lf 16443220149) (lf 6715425585324827770924) (lf 16443220149) (lf 16443220149)) (node (lf 6241869909) (lf 945833994053369870) (lf 6241869909) (lf 6241869909)) (lf 3457297)) (node (node (lf 5570207763) (lf 6420178589958019465240) (lf 5570207763) (lf 5570207763)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 892965) (lf 1062942977795899428) (lf 892965) (lf 892965)) (lf 3293511)) (node (node (lf 10478164998020239958036) (lf 9150296715071022415900) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 118761216090310) (lf 6979616801) (lf 118761216090310) (lf 118761216090310)) (node (lf 1153054011597390000) (lf 1108015258624950340) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3473791)) (node (node (lf 90673421238059478307651620) (lf 7822203200455068467230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1089988771796639938) (lf 891787497707978760) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9372081034555501002938) (lf 1144021519279570988))) (node (node (node (lf 42334217707533) (lf 7379472327789397770256) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655861) (lf 7527172396562072010796) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1098959680723779604) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 116560313417877) (lf 7527028270378879615000) (lf 116560313417877) (lf 116560313417877)) (node (lf 516129) (lf 9371927873127721943092) (lf 516129) (lf 516129)) (node (lf 16040943819) (lf 1062958370958917668) (lf 16040943819) (lf 16040943819)) (lf 3539279)) (node (node (lf 8191210140627843072142) (lf 8043555121041219354652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535388872717) (lf 115454224400417) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 1062964968028962898) (lf 139104933028021) (lf 139104933028021)) (lf 878288798956634136)) (node (node (lf 91277957943850287122169870) (lf 7600833269868454576168) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109332) (lf 639588115316588556) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445872513899808129212) (lf 954870335869190202))))) (node (node (node (node (node (lf 155653) (lf 1144024269602144328) (lf 155653) (lf 155653)) (node (lf 105015105904783) (lf 6715398561528040243240) (lf 105015105904783) (lf 105015105904783)) (node (lf 47834326425623) (lf 675616914483101708) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186634747998)) (node (node (lf 95118293082253) (lf 8043555114444149587984) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639541) (lf 7600977387255553949740) (lf 8120639541) (lf 8120639541)) (node (lf 8523604055) (lf 765693307493105684) (lf 8523604055) (lf 8523604055)) (lf 3522847)) (node (node (lf 47830836371475) (lf 6420241640352802766872) (lf 47830836371475) (lf 47830836371475)) (node (lf 401441) (lf 9371864823832450269238) (lf 401441) (lf 401441)) (node (lf 1941613) (lf 1062960569982205988) (lf 1941613) (lf 1941613)) (lf 3342675)) (node (node (lf 270353) (lf 7527055294175667142684) (lf 270353) (lf 270353)) (node (lf 1062970472298815690) (lf 129749620391969) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1117027414004367540) (lf 900827138058944536))) (node (node (node (lf 4630814725) (lf 6862873421732043227152) (lf 4630814725) (lf 4630814725)) (node (lf 7583703081) (lf 7822239234749645635624) (lf 7583703081) (lf 7583703081)) (node (lf 5973401685) (lf 1098955282677530636) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 81605370723245044522893318) (lf 7379517363785671557136) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16845873339) (lf 7600869301964008489006) (lf 16845873339) (lf 16845873339)) (node (lf 778273) (lf 1062931982679572502) (lf 778273) (lf 778273)) (lf 3440941)) (node (node (lf 84628054252200188107210772) (lf 9371729699350954491928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1728707) (lf 74775448289288) (lf 1728707) (lf 1728707)) (node (lf 1135039063399170220) (lf 1126029657402867748) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3260783)) (node (node (lf 57727112241161) (lf 7600977378459460927516) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781587041621250719886) (lf 1126029657402867745) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9372063017957968363702) (lf 1144021518205829148))) (node (node (node (lf 92919001391241) (lf 7895909104260166680592) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339638464533) (lf 8043735271623384268840) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905995) (lf 78072305188878) (lf 52232909905995) (lf 52232909905995)) (lf 3416479)) (node (node (lf 97316511015053) (lf 6198808653873847435288) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 111055640772644) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 14698373277) (lf 9371864807339775852568) (lf 14698373277) (lf 14698373277)) (node (lf 1035945575462789314) (lf 82465788272662) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9372026984762366017742) (lf 108858631045188) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473785)) (node (node (lf 1053937981860438154) (lf 7379472335485979164702) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16174948553) (lf 765686706262540296) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 918841537642201128))) (node (node (node (lf 11476770955) (lf 6420223621556246741008) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544570728486) (lf 7896017206044386557996) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6241755165) (lf 675621310382129172) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 46731190542357) (lf 7600770210677578252312) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 8043699249423435006004) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 108856349327396) (lf 16040911047) (lf 16040911047)) (lf 3490121)) (node (node (lf 14832345237) (lf 7600815248872875294748) (lf 14832345237) (lf 14832345237)) (node (lf 1486237360156401674) (lf 4563714081) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846348531) (lf 1126034055449444420) (lf 16846348531) (lf 16846348531)) (lf 878288798419763216)) (node (node (lf 130303739125901) (lf 7822230222052832739358) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 891787497708224520) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658288700) (lf 954870335063883822)))) (node (node (node (node (lf 1161938600137375748) (lf 1144026468625399884) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1071953480082866318) (lf 7822203205952626606120) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135804250415255) (lf 909804095509135372) (lf 135804250415255) (lf 135804250415255)) (lf 140204578889967)) (node (node (lf 918820095555379338) (lf 7379481334988652527632) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639129) (lf 8855355984270085161004) (lf 12416639129) (lf 12416639129)) (node (lf 14967070935) (lf 1071938082557165588) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 7527046284777389129752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564857) (lf 9371873840927309676616) (lf 1564857) (lf 1564857)) (node (lf 68727060930605) (lf 1126010965704917028) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)) (node (node (lf 1319057) (lf 9371729701549977747484) (lf 1319057) (lf 1319057)) (node (lf 1062970472298815628) (lf 135247849619489) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 69826975031351) (lf 1144021517937393688))) (node (node (node (lf 1543626759) (lf 7895891089861657165840) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 7822320299542938452008) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 909804097522712588) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 96217938927759) (lf 7822257235954015617040) (lf 96217938927759) (lf 96217938927759)) (node (lf 1532075) (lf 7527091332868290822190) (lf 1532075) (lf 1532075)) (node (lf 663585) (lf 1125982378402283542) (lf 663585) (lf 663585)) (lf 3522863)) (node (node (lf 101715094462613) (lf 7600869289869380583448) (lf 101715094462613) (lf 101715094462613)) (node (lf 4899512325) (lf 76970377617420) (lf 4899512325) (lf 4899512325)) (node (lf 62129856700463) (lf 1108019656671526948) (lf 62129856700463) (lf 62129856700463)) (lf 3408241)) (node (node (lf 89464347826477860678565896) (lf 9371864809538799108124) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965263) (lf 630578717172793352) (lf 7583965263) (lf 7583965263)) (lf 113643749955258445950812216) (lf 878300893987373086))) (node (node (node (lf 109961364504713) (lf 6198817656675055681552) (lf 109961364504713) (lf 109961364504713)) (node (lf 11363464596172608667668) (lf 6641611587432091074604) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14832853203) (lf 1125977980355772430) (lf 14832853203) (lf 14832853203)) (lf 3547567)) (node (node (lf 97316510998665) (lf 7379400274593406222360) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091053) (lf 7379535397975390371892) (lf 16980091053) (lf 16980091053)) (node (lf 133056612319426) (lf 134148203528228) (lf 133056612319426) (lf 133056612319426)) (lf 3473729)) (node (node (lf 14698373259) (lf 6641539521041959993372) (lf 14698373259) (lf 14698373259)) (node (lf 40136939708425) (lf 8657354788) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372022478413690945710) (lf 1126015363751493700) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391869)) (node (node (lf 33538124898341) (lf 7895981169550786134046) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 945830694041714696) (lf 50033618231379) (lf 50033618231379)) (lf 1702428837122097210) (lf 878300894926897196))) (node (node (node (lf 13624270987) (lf 7600815242275805528080) (lf 13624270987) (lf 13624270987)) (node (lf 16577405111) (lf 7527091331768779194412) (lf 16577405111) (lf 16577405111)) (node (lf 14832853149) (lf 81368424153108) (lf 14832853149) (lf 14832853149)) (lf 3473689)) (node (node (lf 99516339658901) (lf 9297870665461944008728) (lf 99516339658901) (lf 99516339658901)) (node (lf 17114325175) (lf 8043708256622689763380) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 129749620391972) (lf 62129453998121) (lf 62129453998121)) (lf 3293515)) (node (node (lf 1302559) (lf 6420241642551826022428) (lf 1302559) (lf 1302559)) (node (lf 8634058124478159274122) (lf 129749620146209) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056435) (lf 1062958370959196230) (lf 2056435) (lf 2056435)) (lf 878304191582781456)) (node (node (lf 1062952877965025420) (lf 7822257243650597011486) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 102762974726248130400632852) (lf 1098953083654275080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105067245789) (lf 954870335466537012)))) (node (node (node (node (lf 1409359877) (lf 1144031966183538774) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 7379508369780556333096) (lf 1450033) (lf 1450033)) (node (lf 135804116164759) (lf 1098955282677268492) (lf 135804116164759) (lf 135804116164759)) (lf 140204578824383)) (node (node (lf 1171471) (lf 6715425569931664982032) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 9371873825534146887724) (lf 16711622825) (lf 16711622825)) (node (lf 14967038159) (lf 909808495569223700) (lf 14967038159) (lf 14967038159)) (lf 3506473)) (node (node (lf 118209782161559) (lf 9371720692151699734552) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548465) (lf 8043735291414593568844) (lf 1548465) (lf 1548465)) (node (lf 139104127639757) (lf 129749620686884) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)) (node (node (lf 3020201989) (lf 7822230220953321111580) (lf 3020201989) (lf 3020201989)) (node (lf 61028197556239) (lf 1062958370958917665) (lf 61028197556239) (lf 61028197556239)) (lf 140204444672231) (lf 878300893853155356))) (node (node (node (lf 4764917767) (lf 6346382602065745772560) (lf 4764917767) (lf 4764917767)) (node (lf 16174686377) (lf 7822338313941447966760) (lf 16174686377) (lf 16174686377)) (node (lf 14564384921) (lf 675618011847245838) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 927828394321764490) (lf 7896107262643771342864) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094124077) (lf 7822320302841473335342) (lf 4094124077) (lf 4094124077)) (node (lf 1827025) (lf 1071939182068793366) (lf 1827025) (lf 1827025)) (lf 3359031)) (node (node (lf 7969822190145161576596) (lf 7527091320773662916632) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 78067741761550) (lf 1630279) (lf 1630279)) (node (lf 140203907735787) (lf 130849266532390) (lf 140203907735787) (lf 140203907735787)) (lf 3506545)) (node (node (lf 32438747504683) (lf 6346436652957855711262) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965257) (lf 666607514057605128) (lf 7583965257) (lf 7583965257)) (lf 136905775554745) (lf 954870333990141982))) (node (node (node (lf 1006739467) (lf 6862900443329807499280) (lf 1006739467) (lf 1006739467)) (node (lf 12416622741) (lf 7600842279266732589100) (lf 12416622741) (lf 12416622741)) (node (lf 16846119123) (lf 1098956382189158414) (lf 16846119123) (lf 16846119123)) (lf 3375377)) (node (node (lf 7674638256168252850312) (lf 8043483061248158040088) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341791) (lf 7527172400960118521908) (lf 4228341791) (lf 4228341791)) (node (lf 860197) (lf 891806189405683748) (lf 860197) (lf 860197)) (lf 3211591)) (node (node (lf 119859250954378) (lf 7822131141761518780444) (lf 119859250954378) (lf 119859250954378)) (node (lf 99135754527527676485877768) (lf 17247535140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153054011731837136) (lf 135247849914436) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3359103)) (node (node (lf 59926403964941) (lf 6641611579735509680158) (lf 59926403964941) (lf 59926403964941)) (node (lf 1522266157846519826) (lf 1107960283042971656) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 140204578791611) (lf 927848737165393964))) (node (node (node (lf 1155085) (lf 6420241635954756255760) (lf 1155085) (lf 1155085)) (node (lf 135802505322647) (lf 7527109346167288709164) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980353229) (lf 81370840072212) (lf 16980353229) (lf 16980353229)) (lf 3391773)) (node (node (lf 98966516727957) (lf 6641584554839210524696) (lf 98966516727957) (lf 98966516727957)) (node (lf 516157) (lf 9371900851529957670964) (lf 516157) (lf 516157)) (node (lf 15906726091) (lf 137447141310500) (lf 15906726091) (lf 15906726091)) (lf 3490125)) (node (node (lf 86441664369572614550765582) (lf 7600833263271384809500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59928551710789) (lf 108856349327393) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852433461) (lf 1062960569982451786) (lf 7852433461) (lf 7852433461)) (lf 954870333050617872)) (node (node (lf 61026049810447) (lf 6715389554328785485864) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704470319253) (lf 1062924286098735112) (lf 134704470319253) (lf 134704470319253)) (lf 139104664527037) (lf 900827140340645946)))) (node (node (node (node (lf 2483134469) (lf 6346364587667236257808) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 7896017203845363302440) (lf 7583703087) (lf 7583703087)) (node (lf 9076770979996205891734) (lf 909804095509397516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099734106302)) (node (node (lf 43432789794827) (lf 7822230214356251344912) (lf 43432789794827) (lf 43432789794827)) (node (lf 11585104751533025091626) (lf 9371909854331165917228) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14966972575) (lf 82467935780886) (lf 14966972575) (lf 14966972575)) (lf 3309867)) (node (node (lf 117659959230615) (lf 7379481339386699038744) (lf 117659959230615) (lf 117659959230615)) (node (lf 2105521) (lf 9371927890719907987540) (lf 2105521) (lf 2105521)) (node (lf 139104127393965) (lf 137447141605412) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)) (node (node (lf 1324087980348203014) (lf 7600896313666168111132) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 131405532717199) (lf 945866981079924810) (lf 131405532717199) (lf 131405532717199)) (lf 136905775308983) (lf 963877533110681628))) (node (node (node (lf 22541666230281) (lf 7379400270195359711248) (lf 22541666230281) (lf 22541666230281)) (node (lf 12483739828) (lf 7822347321140702724136) (lf 12483739828) (lf 12483739828)) (node (lf 16711885001) (lf 78069889269774) (lf 16711885001) (lf 16711885001)) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 7896161305839299887120) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 9298086850338686091310) (lf 4094009373) (lf 4094009373)) (node (lf 1777825) (lf 909809595080851478) (lf 1777825) (lf 1777825)) (lf 3391803)) (node (node (lf 12550660253) (lf 7600959361861928157208) (lf 12550660253) (lf 12550660253)) (node (lf 1468216364308684806) (lf 1062927584633036814) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 132507192058031) (lf 945849387216158762) (lf 132507192058031) (lf 132507192058031)) (lf 3277175)) (node (node (lf 1342104577880973322) (lf 9297915704756752678942) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16174948559) (lf 666607518621007880) (lf 16174948559) (lf 16174948559)) (lf 1153058410315284664) (lf 878297596123529256))) (node (node (node (lf 5033287691) (lf 8043492064049366286352) (lf 5033287691) (lf 5033287691)) (node (lf 16443154581) (lf 7379508371979579588652) (lf 16443154581) (lf 16443154581)) (node (lf 6241869901) (lf 1062927584633618446) (lf 6241869901) (lf 6241869901)) (lf 3490065)) (node (node (lf 5570224147) (lf 6641539518842936737816) (lf 5570224147) (lf 5570224147)) (node (lf 8523341871) (lf 9371846808334429126708) (lf 8523341871) (lf 8523341871)) (node (lf 958533) (lf 1071950177184858148) (lf 958533) (lf 958533)) (lf 3342663)) (node (node (lf 10478164998020239958028) (lf 9371657643955939688476) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663051) (lf 10805379108) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 1099009158747635780) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 90673421238059478307651596) (lf 6862999530218191224862) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1089990970819895490) (lf 74773770321928) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9372081034554964132026) (lf 878304193596047406))) (node (node (node (lf 42334217674757) (lf 7527046280379342618640) (lf 42334217674757) (lf 42334217674757)) (node (lf 3825655849) (lf 7600959372857044434988) (lf 3825655849) (lf 3825655849)) (node (lf 6376087639) (lf 1107966880112738324) (lf 6376087639) (lf 6376087639)) (lf 3359007)) (node (node (lf 954862087519273109) (lf 7600815246673852039192) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 499745) (lf 7527172402059630149686) (lf 499745) (lf 499745)) (node (lf 16040943787) (lf 1098987168514752548) (lf 16040943787) (lf 16040943787)) (lf 3195219)) (node (node (lf 1318945) (lf 8855211860285916020764) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947140) (lf 6979878945) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641074869) (lf 1098993765584797778) (lf 136905641074869) (lf 136905641074869)) (lf 878294296514854936)) (node (node (lf 91277957943850287122137102) (lf 7822194198753371848744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364884) (lf 639588117464072204) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872510601273245884) (lf 1144021520219095098))))) (node (node (node (node (node (lf 90119) (lf 954875284275494988) (lf 90119) (lf 90119)) (node (lf 131404458745999) (lf 7379481348182792060968) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426781003799) (lf 76968364376076) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711704186634616894)) (node (node (lf 112710479126669) (lf 9371720687753653223440) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825541145) (lf 7822338316140471222316) (lf 3825541145) (lf 3825541145)) (node (lf 6376054815) (lf 909808493555908628) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 47832447049751) (lf 6641602569237720039448) (lf 47832447049751) (lf 47832447049751)) (node (lf 1056817) (lf 9371900852629469298742) (lf 1056817) (lf 1056817)) (node (lf 7584194637) (lf 1071967769371164708) (lf 7584194637) (lf 7584194637)) (lf 3391829)) (node (node (lf 1319071) (lf 7600842270470639566876) (lf 1319071) (lf 1319071)) (node (lf 990906280989769868) (lf 130849266237473) (lf 990906280989769868) (lf 990906280989769868)) (lf 1135041812513849524) (lf 918841536568459288))) (node (node (node (lf 1543577607) (lf 7379382255796850196496) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 1107962482066489356) (lf 5973401673) (lf 5973401673)) (lf 1056893)) (node (node (lf 87420906365067) (lf 7527091316375616405520) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564859) (lf 7822230230848925761582) (lf 1564859) (lf 1564859)) (node (lf 1056861) (lf 1071939182068531222) (lf 1056861) (lf 1056861)) (lf 3457325)) (node (node (lf 84628054252200188107210760) (lf 6715425574329711493144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 46734412161093) (lf 74773770280968) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 1099009158747635748) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 57727112224777) (lf 7822338307344378200092) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 1126030756914511905) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150697582724241866934) (lf 878294296917508126))) (node (node (node (lf 110511187435657) (lf 8043483056850111528976) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325255864357) (lf 9371900844932887904296) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 1071934784022020110) (lf 67626072694859) (lf 67626072694859)) (lf 3449251)) (node (node (lf 97316511015049) (lf 6346382606463792283672) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058205) (lf 7822239241346715402292) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 115454224154660) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 12550660235) (lf 6198817663272125448220) (lf 12550660235) (lf 12550660235)) (node (lf 1035945575865442498) (lf 82472029683734) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9372026984762366017710) (lf 111057654333508) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3219847)) (node (node (lf 1053944578930204810) (lf 7527046288075924013086) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027399313) (lf 74771354386440) (lf 14027399313) (lf 14027399313)) (lf 69827377979451) (lf 927848736896958504))) (node (node (node (lf 13624254603) (lf 6641584550441164013584) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570728470) (lf 8043591158634331406380) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14832853205) (lf 675621312529612820) (lf 14832853205) (lf 14832853205)) (lf 3375385)) (node (node (lf 46732801155093) (lf 8043492068447412797464) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325179) (lf 9371864822732938641460) (lf 17114325179) (lf 17114325179)) (node (lf 16577781959) (lf 111055641018404) (lf 16577781959) (lf 16577781959)) (lf 3539273)) (node (node (lf 12684861581) (lf 7822176177757792567324) (lf 12684861581) (lf 12684861581)) (node (lf 1486237360290619402) (lf 8657600550) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577880275) (lf 1126035154961088580) (lf 16577880275) (lf 16577880275)) (lf 878294295977984016)) (node (node (lf 130304007577741) (lf 7896017198347805163550) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135158293) (lf 945830694041976840) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672121417788) (lf 963877534318641198)))) (node (node (node (node (lf 1597579) (lf 963886881576763476) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 7895990182247599030312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976631495) (lf 945832893064970252) (lf 122609976631495) (lf 122609976631495)) (lf 140204578889951)) (node (node (lf 918828891648401546) (lf 7527055287578597376016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622839) (lf 9371864818334892130348) (lf 16711622839) (lf 16711622839)) (node (lf 14967070927) (lf 1107966880113000468) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 84023517546408279848181766) (lf 7600833261072361553944) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564849) (lf 7896161336625625464904) (lf 1564849) (lf 1564849)) (node (lf 7315497005) (lf 115455700910116) (lf 7315497005) (lf 7315497005)) (lf 3539291)) (node (node (lf 29140078370853) (lf 7379508363183486566428) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 909835981346619425) (lf 1695823) (lf 1695823)) (lf 1684412239320891446) (lf 878288799225069596))) (node (node (node (lf 2617368583) (lf 9371630615761105649680) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 7896107275837910876200) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 8707773006888699510796) (lf 5973286937) (lf 5973286937)) (lf 2105597)) (node (node (lf 113810124972175) (lf 7527172381168909221904) (lf 113810124972175) (lf 113810124972175)) (node (lf 16845856939) (lf 7822239238048180518958) (lf 16845856939) (lf 16845856939)) (node (lf 106390194915959185433296928) (lf 765694407004733462) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797)) (node (node (lf 101715094462601) (lf 7822230218754297856024) (lf 101715094462601) (lf 101715094462601)) (node (lf 5704884293) (lf 76974471544844) (lf 5704884293) (lf 5704884293)) (node (lf 69826438094895) (lf 1126034055449444388) (lf 69826438094895) (lf 69826438094895)) (lf 3441009)) (node (node (lf 12349472937) (lf 9371873816738053865500) (lf 12349472937) (lf 12349472937)) (node (lf 5436465169) (lf 630578719186059272) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445145505848) (lf 878304192522305566))) (node (node (node (lf 109962438246537) (lf 6346391609265000529936) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363716799950966136868) (lf 6715398563727063498796) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070931) (lf 891790796242862094) (lf 14967070931) (lf 14967070931)) (lf 3244303)) (node (node (lf 114908697043081) (lf 7526974227183351070744) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091037) (lf 7527109350565335220276) (lf 16980091037) (lf 16980091037)) (node (lf 893033) (lf 135247849373732) (lf 893033) (lf 893033)) (lf 3506497)) (node (node (lf 102265185861770) (lf 7379409283991684235292) (lf 102265185861770) (lf 102265185861770)) (node (lf 57729259986953) (lf 4563697697) (lf 57729259986953) (lf 57729259986953)) (node (lf 111225898279995991730552880) (lf 129749620686916) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3416479)) (node (node (lf 24741897609229) (lf 8043555122140730982430) (lf 24741897609229) (lf 24741897609229)) (node (lf 1522266157846528083) (lf 74773770305544) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1702429936633724986) (lf 878304193461829676))) (node (node (node (lf 1400971) (lf 7822176171160722800656) (lf 1400971) (lf 1400971)) (node (lf 12819292311) (lf 7822239236948668891180) (lf 12819292311) (lf 12819292311)) (node (lf 14832804045) (lf 891794094777729044) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 117108525703317) (lf 9371657641756916432920) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226783) (lf 9371873829932193398836) (lf 12819226783) (lf 12819226783)) (node (lf 66527500509225) (lf 130849266237476) (lf 66527500509225) (lf 66527500509225)) (lf 3342667)) (node (node (lf 10551960966121102950414) (lf 6641602571436743295004) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1679437) (lf 137447141064737) (lf 1679437) (lf 1679437)) (node (lf 1990867) (lf 1071965570348154950) (lf 1990867) (lf 1990867)) (lf 900827137522073616)) (node (node (lf 1433647) (lf 7600977379558972555294) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 1107960283043233800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139105067180253) (lf 981891933230809140)))) (node (node (node (node (lf 2483101701) (lf 5756068777307456864272) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 7527082322370501181480) (lf 3288719405) (lf 3288719405)) (node (lf 135804116066455) (lf 1107962482066227212) (lf 135804116066455) (lf 135804116066455)) (lf 140204310388959)) (node (node (lf 25840603766799) (lf 7379508356586416799760) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 7896161321232462676012) (lf 16711622809) (lf 16711622809)) (node (lf 17114587351) (lf 9076897043945958047764) (lf 17114587351) (lf 17114587351)) (lf 3522857)) (node (node (lf 118209782210711) (lf 6641611576436974796824) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105533) (lf 9371900864724097204300) (lf 2105533) (lf 2105533)) (node (lf 139104396091597) (lf 130849266532388) (lf 139104396091597) (lf 139104396091597)) (lf 3440993)) (node (node (lf 30239724216359) (lf 8043591149838238384156) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197523471) (lf 1071965570347876385) (lf 61028197523471) (lf 61028197523471)) (lf 140204444672183) (lf 900827138327379996))) (node (node (node (lf 4765048839) (lf 6420169578360718196752) (lf 4765048839) (lf 4765048839)) (node (lf 16174686353) (lf 7896125290236420390952) (lf 16174686353) (lf 16174686353)) (node (lf 14564368585) (lf 675618016410648590) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 927837190414786698) (lf 9371846788543219826704) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094074925) (lf 9371846805035894243374) (lf 4094074925) (lf 4094074925)) (node (lf 1810649) (lf 1098960780235669526) (lf 1810649) (lf 1810649)) (lf 3424567)) (node (node (lf 7969822190145161576584) (lf 7896026202248525037592) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834058006599) (lf 78073983172622) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192090831) (lf 93465468239914) (lf 132507192090831) (lf 132507192090831)) (lf 3539313)) (node (node (lf 32438613270539) (lf 6862945487022662680606) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436416017) (lf 666607514191822856) (lf 5436416017) (lf 5436416017)) (lf 136905775325369) (lf 963877533244899358))) (node (node (node (lf 2885787659) (lf 7526983229984559317008) (lf 2885787659) (lf 2885787659)) (node (lf 16443187381) (lf 7822203208151649861676) (lf 16443187381) (lf 16443187381)) (node (lf 16846119115) (lf 891790798524825614) (lf 16846119115) (lf 16846119115)) (lf 3408145)) (node (node (lf 7674638256168252833928) (lf 6198817661073102192664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 7600959377255090946100) (lf 8523341883) (lf 8523341883)) (node (lf 958573) (lf 909820588183601188) (lf 958573) (lf 958573)) (lf 3227975)) (node (node (lf 119859250970762) (lf 7895918118056491204636) (lf 119859250970762) (lf 119859250970762)) (node (lf 99135754527527676485861384) (lf 108856349065249) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445818464107209818288) (lf 137447141605444) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3383707)) (node (node (lf 33538124849165) (lf 7379481342685233922078) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 1125974681820889096) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501134042) (lf 954870334929666092))) (node (node (node (lf 24740957921293) (lf 6641602564839673528336) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287310998) (lf 7600896322462261133356) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14832738461) (lf 1062930883167944724) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 116558702772373) (lf 6715371531134182948888) (lf 116558702772373) (lf 116558702772373)) (node (lf 516153) (lf 8043744285419708792884) (lf 516153) (lf 516153)) (node (lf 15906726059) (lf 909835981346619428) (lf 15906726059) (lf 15906726059)) (lf 3440975)) (node (node (lf 10671546511) (lf 7822194192156302082076) (lf 10671546511) (lf 10671546511)) (node (lf 42336231399437) (lf 108860308766788) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028083) (lf 1098989367538286666) (lf 139104933028083) (lf 139104933028083)) (lf 1144021517400522768)) (node (node (lf 61026049777679) (lf 7379472340983537303592) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716114) (lf 1071931485487693832) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445872513900345131196) (lf 918841538850160698)))) (node (node (node (node (lf 4630618117) (lf 6420151563962208682000) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 9371756729744811786280) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061472918) (lf 945832893065232396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099733975230)) (node (node (lf 43433863536651) (lf 7896017190651223769104) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548475) (lf 9371927868729675431980) (lf 1548475) (lf 1548475)) (node (lf 17114587295) (lf 909809593067274262) (lf 17114587295) (lf 17114587295)) (lf 3326251)) (node (node (lf 117659959279767) (lf 7527055291976643887128) (lf 117659959279767) (lf 117659959279767)) (node (lf 9445588753034933305504) (lf 74769206878216) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1135039063399416012) (lf 1071986461069115428) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539297)) (node (node (lf 1384489) (lf 7896044218846057807900) (lf 1384489) (lf 1384489)) (node (lf 131406606491791) (lf 1062964968028782625) (lf 131406606491791) (lf 131406606491791)) (lf 140204310323383) (lf 981891931620196380))) (node (node (node (lf 40133852274697) (lf 7526974222785304559632) (lf 40133852274697) (lf 40133852274697)) (node (lf 16241836212) (lf 7896134297435675148328) (lf 16241836212) (lf 16241836212)) (node (lf 14564270233) (lf 891790796242845710) (lf 14564270233) (lf 14564270233)) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 9371900831738748370960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107381) (lf 9371873826633658515502) (lf 12685107381) (lf 12685107381)) (node (lf 9445732885817342951584) (lf 93461307244580) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473723)) (node (node (lf 14698143901) (lf 7822320290746845429784) (lf 14698143901) (lf 14698143901)) (node (lf 1468220762355195910) (lf 81368424128532) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 140203907735727) (lf 1071950177185366058) (lf 140203907735727) (lf 140203907735727)) (lf 3408249)) (node (node (lf 129204361732267) (lf 6420241643651337650206) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448465) (lf 675614713312362504) (lf 14027448465) (lf 14027448465)) (lf 1153058410315055288) (lf 878300894658461736))) (node (node (node (lf 5033517067) (lf 8855148803294062952464) (lf 5033517067) (lf 5033517067)) (node (lf 1098981675520925844) (lf 7527082324569524437036) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6241869853) (lf 1071934784022577166) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 1220629) (lf 6862900447727854010392) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 7600977391653600460852) (lf 8523341855) (lf 8523341855)) (node (lf 958501) (lf 1098971775351734308) (lf 958501) (lf 958501)) (lf 3408201)) (node (node (lf 85837127663781805736230924) (lf 6420223628153316507676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081294923) (lf 17247830052) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846332147) (lf 1108016358136594500) (lf 16846332147) (lf 16846332147)) (lf 3539327)) (node (node (lf 90673421238059478307602444) (lf 7379508364282998194206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1089990970954113218) (lf 1071931485487153160) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9298289549712696230074) (lf 900827139535339566))) (node (node (node (lf 42334217805837) (lf 7600833256674315042832) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 7822320301741961707564) (lf 3825655833) (lf 3825655833)) (node (lf 8523604059) (lf 1125981278890655764) (lf 8523604059) (lf 8523604059)) (lf 3408159)) (node (node (lf 1237015) (lf 7822176175558769311768) (lf 1237015) (lf 1237015)) (node (lf 466993) (lf 7822320307239519846454) (lf 466993) (lf 466993)) (node (lf 16846250187) (lf 1126008766681628708) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 270367) (lf 9371720694350722990108) (lf 270367) (lf 270367)) (node (lf 100344827939109294114947084) (lf 10805379140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664330421) (lf 1071986461069115496) (lf 139104664330421) (lf 139104664330421)) (lf 878296495538143256)) (node (node (lf 97318524510351) (lf 7895981175048344272936) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 639588119879991308) (lf 1761367) (lf 1761367)) (lf 2089087) (lf 918844288233209928))))))
set_option maxRecDepth 524288 in
private def p18643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b92341c71d0d050036362800c8ccb1b1433246f98e661be2379c7330de51a9e39986a68e131d0c38446e18e861b8235bc7430d6d1bc63a786f08d7b1d3c35e470b8eae1c2a257c71f095d1c5638c84ae8d9f1c5c25746cd8e2a12ba184c6cf061119063668308801b190400646358c6a00320b7c17f02dd05c60bf817082e705fc0b940bf830a02fa316c62d1c6918be3178e2e8c6318c46f146338c5e38ca0c6c18d1c7115660c68e3086d30c9471640d7831a035a069c18d01a5061e191836882f7061c0bd45578c6615622aac6330aad0f7e319855487b70c941ed43d9864a0f62112c62b04490d16190834486870c841a143dd864a0f721b6c32507bd062e191836c8273062c09c4135831604d21b5c32306d517f631785fc8b8318c42e046238c5a188a2dfc6310b7d16f631885bc8b7718c42dd46218c5a188230fc62d0c3d1876316861c8c3718b430d45fb8c5e17ea2fcc62f0bf117de31785f683cb01940f240d5831a03523a0c18b1c551a463a186908da30c2425787410da1396e72d84d51aeb136c6ba4e5b9cb6340a363c6c70611398e18486d30da139860bb80b49cbf0184061808e9cbb05dc70c4e4380d2390a72dc4d5099e3412005c403088e002c00380091b3b0d9c1d2cddb07a9002e2018447074a002c6da43a789a613542678cec874b100c2238d9c84270e9c25a83a4841b083418782128d571d5c3554e59806236720f2c4f703ca071a72bc0730646004231dc63b00193746037873d864a0042388cdd10339194e38886528b1f0d042c786d90e4f1c9c39e4e558682364434c4e53806e36dc6c2473b8e760d02391c7230dad394631c83668c7b003431e868c9c7f00dc71f473b8dae1804391c73b0e4614ca727c1cf0375393620280350e8d392e36d83409c9305dc08f474786821b5600686d50e8e18d26fdc7471bf5391e2e385c51b79391630085329c8705dc05d47218e8e1c82720c38f06cd38fe6dc819c9c7b0ffc1a04e3b84c206726d0cda1037512f60c080e5050e04a2110c03f044201dc513416b897a12dc163816a9c7308c40694e378a620d8c37687289c6b124431140d5879208dc06a4e33859e17ea2a7c62b0a9d38c61e380d29c5f15fc23885f8831306240b54e2d8ad20f7a715c115051a38aa342c4f10a99196e19383b1070105d6257865b02e90d4e215832706a519f60b884490cfa1a12092c42902020492715c4350269057e072846302bd197638e865c9c53019c008467b8e3a19ea713c55d0999193632686849c4b3894425807f110d389603c807b12fd056e0c0815a8d271ccc349415f8306057a365c309024e1b2c335c7430cd5388e36583089bdf37bc1844a27830604a406087398cd61d0c32c46b58eae1ad2389ca2702b919be38e866e8e1f01b400842bb8ae60aea32dc6750e251926324865a8cfb193438746758eae19f20afc1290cea057a396c7470e710476095811c8cbf193432f46a38e5a1a8a6efc1811bbd2e0e12986af0cd119d633a874f0cd11cc632487308dc71ccc37146978c9a1a5a5afc071002117a627081ac85770aec2f4474d8e9e1d32338cb5f09c22e0a2a5c64d0ce115262a584c10a91388603580109c3f01bc0084e1d8ada0ac41214e1b80ba0d8a70cc06902ad385e1ea8701801a1c04393863a829b05340084e1589c61512709c2b1029d384603480109c1f111c1e9434786420d1a706c1410021382e031808e8e3712bc38d83ee9c0f12bc70386069c1312bc6e38e078eaa1c4a702c1430021380e6f3860a9c03062416082e1063d37fe1748df69bfb018c0084dfb8daa0cfa2adc6330ab51b2636483089bcf379c1844df9864200426fbc2771beb15a41204df3899600426f8c06301151d06326871e8c8f191c3a04a27895e19d43a78714940b289c16e8a049bdf1b246f6c74f0d451c6e38a87078e9e1c1a325c64b0e3612ba6f5c4b307451bd638e86f49bd309ec2c683091b8e379e36387558eae1d52330c7470cc11abe3a786ae9bcb094c18486af0e9e1b226f1c43d0b7d2d565aa8b51063d3786476857311d5377e0af82530cee1ac63a186b09bbb15942664133831604ca6d7c3d51b5e198209bc18b026d1a1e6d786869bb71bac37f4dd99b620f526ebc4e5099937561918c1c9ba713f46e74dd1814a1a24327c73b0c9d373e27184cc8c6f1b5431b86e906c5373630684e30b51372e2808dc88d771d5c35d4dc9855e0722305c6250912182a6e3c6250c151cb63a7872c9b8b1bfc3a4c73b0e913056600825d1829370e2b484cc9b4336846d24dc19b4e1a62322c6af0d62191432386c90cee0c24253815e9b7f1a2c331c7270cc536de6db833c8db71c4436d4dbd86ce36840de469f80b607c40de46438c861a7a6ddc69d0c7f003431ec63f0c7936666cc833c8d1f190c3474db98d1e0d0432186dc9b6f1b6c388868c9b6b0f546d9c3411b631b546d7c7470df91bae39d86ea8e071c443814dad8e4e1c026d5c037033536a601781f7033918e600686eb0e7618e205bc0c300c202da6d3cd890331369602f83649b471bb41b34da18d3a1bb638886ec9b3f0e446cec3671b370d046cccd910dd1365e03080109b2b18dc343819c9b271a740de4d918e8e1b5234dc73b0d35363e01b8d8d833a362e34c8d898e8e1a1a6c3c3910681361601b819c844b0ed411284ed0a9d) (ReplayFast.packedGroup 6 0x11d41664dbd8a0636f2793c56f04853c962b782408c6711e431943bf877e034a151c50105453c8e2b48273047d3c862b185849e3f0b241498f1d8bf212dc2e0452d8a5a153a78dc2291e330ba41044f1785ba10a4081858d032e049c13486b50ccd3c560728f1382520fbc3838668910b15747834753910a01e44bd46c38d861d4a713c4e31c4d3c1e27183169d97144c26643a58c021642111c28704450d961d283648917122c76545e58bca16c2111c03d04463c1c0944f1181fe09da1b4c569048616841b44f0f851209da3a1c4690e8531ee7878c7b07ca33c2787c3e307ce31b26cdc29f04812c9e02d8d9a929f06040c2817f1062011c4a74b239e1e2c9c0d18b229e1f06840d38b6a8a6307d42984eeb8a063baa786c0891ddd15f6149857d0b810eee01b800c868b0d141dd83469cd739ac0de43b986d60ee40c54f0b89e6157c2f585de9d7714ec1de8556840b0ab475d41ff840a07fc18f4f0984820a241214dc587ca0f4a2e6c0db088e0f4c6e285cc9c2b183470a4f078cd6388a0b9c48b05be05ca33cc15d0cf202f2782c563047d3c0e1c780b48bab175431040b1877e02c2780c06902ee39740a78eff88da062277ec03107261d1a39cc39706960cf2210c739017d107621084b308393bee1d984610d9d127e24f817a886f10dc21883448c5f0bb424b85a10c450f16164862e873b0f142ab83c9009d061e27d839d030d3be621985ba9def10141e84ef588d617ea058c22b0162034a779c50305d20b846de45458a8a1534778c22d0ab539be2238e6e9ddf11dc0c443c5878a155a776c2db0da13bae03981868717111c1ea4389871612e41c445a58b4a16a421985c09b3b111c6ce4ee9872a0d9a392c7270e49164e754859309990a8e15181c6822f0bac08b849902f53b9e24e849f0a993aee2818eba8a8315bc1ed45238a460ef42ab83a1042608dc24e80b28a470ef42a0822d0aad0f0626085230a420f042ab466582220d0433286dc9dcb125425f4ee389c618342d14ee189c23b7e2698c749dbb15b41204edb8c7a066a76cc4330b7d16b614a85c08ae7044c09a4285850a15cc2d642cd859a14742fd4ed788820a5c09c4ed5846e035a769c44102693b4622085c092c323d450d80e512c13a362b28dce86230c4474642a586220a92700c3111c0112fe18884be863f0c4418f4ecf80620cf2766c443071e062a703c48b05be381a765c2df0c1119e632486789d931cc43a24ec78e921a6c0dd85110b993b162218e189cc301a47304dc98a023722761c06f02ad3b06209836c9d7f01940474ebd80c6058404840bb82da07bc05d4e6b9cd6029275dc073038d36f603981c896ab00fc5134713872600c46cc8e1a8d0301e4389467183020af403f8712863b19243404311862219c218dc05f1b790c5e27884cc86230c7418d83170622134c26a8b54879f0f8c1e74eb989ee1332723c05f1c8d368e6d1869c9d6f017c1b14e7d9cfa1bfa6e4c06f1b913ad615681c89d6719d40b84eb189ea019c1c181869d5f1be43ad4ead80ae06e2755c6f10cad3aa614785be9d4f08ac6fe80d285ff061438a86cf0c9219ac05f82ff02513a9611685548ad715ac22a83dc9d471b5419e4ea1817602d474fc22b01ad3a761c883629d3704840284e9989360e82283c39503ea141a372c099017d1b0614d84490dca1b0274bc4551ced3a561308d849d27156c18a85fc9d230c946fe4e8f864a3842746c2c5044e0c7a745c5e10bb211ac73f44d78abe15fc2ef44cf89b2135c2678d529d130f042ad4e878e4e1a2a742c033033538de06e840704c638da6f3c4031c691cfe16e850f9bce1822284c1cb0e7d009e2038263004d141e02f85090a0e143c29881b90c861caa741c1ef037900567418019002a31b2741cbc700462ed2013c0d9004d3a062ef85d905da18b273fc2c90bf939f634d81ba8cb7120432d4e7b81b231a21f9c3f307b939e60108c809cef15ac1b64e7582ce053a31bc3910c6e361a739c2b10e3939c61de85549cdf0d9c6ed83d29cdb17fc2c84e6b8ca61a72734c70107a1142602f85089ccf133c6754e3780660442105c22b041517761318033033914261b18e370dde142432181b88bb7177426385da86770e4419d4e658ada090a720c38f1c8538e60f8802f033936366c681b89c6b00dc19f4e3382560142718c29904c2090a717c56d09f20c846eb4d9b83e206e2091c0310726366c1b1402782460054013810d1c5b198c31d4e2b82ee02ca152c2a505560c7a6ffc44101f11d3623c82cf03111cfe14c81ba8bcb1cfc3a685e49bf70bac0bd4de9806a0cfa3abc4cf0ead378e12e87329bbf2d3c368475789b61364675474f84c238723a1c55f0bda177a399c56d0562090238fcdfb0c691c36018870c8e3b018c0b081548e330c846fe47178a9a110c720470d87260d02369c59107aa17fc22185e08cfb0b6c6f4465b82fe19f2110c3b70441191615c8dde8c570a2c6ff4629830219120afc42d02bd12f621684bc86a70ec41a9412583060492313c4610cb50aee31482ba8b6318a42d845af8c5216ba0aec18102b9181e31286068c13189430446058c4a18122d6c6290b5903060c280c0817b061405e45518c561542094c1830251049e0c181268bcb189c2f245e78c4e179a361c6d30d851ab636986ac8dcb1c7438646c58e3a)) (q (ReplayFast.packedGroup 6 0xba417082ed11b607247bb88df11de13dc27e863311da171c5d3852f0a56239473888e880cb055403282e905c201bc0e484c9002101960aa806f00c901ce0e481c704560b2c18f406582aa0044032817d02560a34264807280cb0a340be806505d615cc08984b302f60f9c2648e2087cf01ac039c277055a3ad46fa8311038d0196146818102fe01cc5b8806516e50e261e48fc483c30cdc5c9406588e6078403280cd010a004470084c9038d07860c4806f058200442648f5e83830c9c1e68b7a80e705fc03987b51c3d01ce039806f0e7a021e0438b7b16820fac5d04087810e2cfc1f38b8a810f0f8c1f28b4280e706040bf808703c20e243c78011030205fc4aa8951129e0c9c0c28831062a01cc032806b03822de459680d3058a0b241bc83c90a4a2e121c4c1e1058e0b3c2c385890aba078e2208ea883c3021c0f181e10382062423c806f1be6161a0e0c181030a05fc418878f129e25544a8894d008a0c9c0088947169e063c4a481c11fb107860c0817f00ca07843c7801083c30a3404381e11c020e220f0c1e1019a3afa1c4cfd903c705f414685630472372c1c4806503ca078c31985811da609bc008831f09923cf26e5c18102fe2dce3c78e1e87133bfc7614087830206140bf838900ca00443c780870ec90e2672b818102fe0e2427b8b7107860e1c23b84750f1e38840c68fc50a412dc60c2817f0eca387a1eec2cb063e08bc118804a82ab2dc42698b72821338b40844153830605fc6f088dc81e708e479683b901e6054c0aa8069022d0eb616381888037015c00d8634833307cc0cc42af85120eb47998dca83c71404157806503c63cf41ee8dca9fb709b412a823e9fb3158c12040f181e204d21eec2e9063d0ee62b783dc86eb0dd41dc4fd784e616a27eac4151fa709cc08f4f0f9e4e3c3c79247318dd21c863908e448d7f1cc435f4daf9b5e04427afc06f1ebe053a7e8c26b052204620f6c231010a07b27e7c14f05d6090a7e3c2b31f8d3f362b7823e9f970f242ab4fc98ad2090a7e3c2810d8d3f1611b80d288df15841ee443185d208b418f436b898613041b583dd06da11bc1dcc43107713cc627c8f309f870fd422c4fc188820a5c2df4fbf82c205427b1c0551f31389e06e8e269d9b1b743828ecc8cfb121433e4e5980ba396278ac4631e29381e3128e069e93007c7b14f3d80ca3cf21d6c5011e9108761d6821c840301941004f5980e23d627dec0c3009d335e26c8cd69f77197405e4fb982c2053a7dbc0a508860a640b681569f6b0c846cb4fb389a630427d8c019004a2f3e2698bce9bbb0c8c6ee45d78bd6175a7d4c3230e1d001e1c8833b1b0e0ca400383629eff13842698ca289ff13fc2af8f7e9f2f157c7cb4f5989fe3d62713cfa9006a10147138e689d2b07cc74a4faf970604a27d6c19f1b55335e66b8cdb0a06341266bc4f709ea335a7d5c4d319f104260bf818302113cde22383911e6d3ea6199832d1bdd389e1958f6c9b8b13ec71347018e0237127d3c4970c350f0626185eb1e1617641e0830f0c593dfe2f585870b060dd47bf4f8b89a63e2a7d2c4dd1a593e8e2708fa189a6346a7cfc4e11f3b134c6644f9b89a633627ccc63d1b513e5e2f585869f2b13847c84f9389ba35027c8c4dd1a33134c68c4f8f89a63112681c4d31a053e3626e8d2e9f17136468a4f8989b2134c2708d149f0f13847c2c4d31a1d3e0e0fa81bc9f03017c1b34f7f88720fe27becea90b093de67bc863a9eaf016c7ab4f7b8a961d7a7bcc66302211936326875e9bbb13fc6ee4f778a0207220cdc26303353d5e0178f569edf072c7b74f578c7e3d5a7bac0c301193dce0d281989ee3030432f84ae9cb30e4c72c4f6f86de397a361c6c305390fb638483ec9edb00d436a843e9b3336641b14f6b804a007c6064f699ec6302a7b0c01f1ec138f61c78e3c9ecf0d240284f658c1a17827b1c01d003631b27b0c023180137be21f8db11bdd3d7e16581c69ebb012c2ac80509eb700940118c689eb3115c0c54f578d3a2c9a7aac64f01493d0e1c78f429ea736fc71b4db39b660f426ecc4051bb210fa7a8c1a31b553d3e1a58bce9e9b100c19f4f4b80560d3419e4de9806a37a27a4c2af038d3d1e099804a9e8b08ac18f4bb9802e00845dc4f4383de02da7a0c405006a0d026f4c4051b6637ba21fc4051bd104ce0998135087e013a79fc43107f13cf60f081c69e7708cc11b808e9e73037479bc405006a36d279ac2731c393cce17483109dcb00f444b43b983160ee47724f318c1a175a797c28d02692796497810113c93bde0b3831e83c701940f141e983d2079c18f4def81ba3bda0eecdef03b903d61fb843b01e90dd6233846f06d50d861ba83609e2f10e42dd4ecd86823b341ea43fd88863cb21fdc2ad04810a8e1fe84b707f5078e0f182a28403078410081c48cfb189433e4f15885a3c52111c18504453bf602e8efc9cd7016c7354665806a1992703c17f1c0d19c623286709df709f478b452d830a3bea091c05d024508862178220843b08742964da180be368239cc0310e71371606d8dc49d1b13e47464f1f8af63c7a796c56f06d9385627c8e148ae70a342b94dcd8aca3732771c5651dc53cae01b81989e530ab47614eb580de3ad2786c2cb1e1915f621c857c893f0bcc24f4ed1852e3b4276ac3c91da93b4e14b8ed2859b) (ReplayFast.packedGroup 6 0x20403982eb051a044c09e8df701da05ac2b9408180e60bac0be8081051a02140668ef6810b01cc0408113051a0bac032817d030a02140bd813d02ce05846cb876d063e04cc11782290ed206d43b5408580e6020408984b302c23cba040c183030a020406180610509020603281b300e603bc066813d01020214175818302120044104810f8efe06d43c041098f060042077c07305d601940d9818302fa06140f6804b103a3c6c40f81b5027a2092039c18300e605fc07780630ef60042077c18502fe060c03988190ef601940d980ef021223640e1813505820b3c16388df11ba06d446d810f02a6235a087c10f1e3504d6039817f03061dec706806500e605fc0c181b301de042446c818510321dec0be88df036a236c0aa828b1ece23842ac810f9c0a3862084c2cb03d503be0c2817f030601cc40c8065046208ac46c88db036a237c0bf818300e606fa051c0dd021101ce03980ed0256058c0b0828d00ca06cc0c2817f026a1d94051884f1c1a07ac1878df6814706140bf81350eca38340c2807301de05fc42c80ed10a61d9409580650306098442a81b5036e2144315884d031e2d142868e0500d2217459a802d01461944331810f07fe0f341ec8b58826b01cc077816302ca05841468065036605f40bf80470382050c0aa8135028205a41ce413580ca14040088323026905a60bf814100e20b3409a829c82ab0ba47a24143808e011407780ed02ca058406f81b3095a12ac254817f007214440388069071226d44e289cb13822744276814306ae1b7c383857507dd050e19389c7026b0f0c1c340738a7e1d340a180470a7e0aec039874102fe11cc0c48315059605544e689d3138a01a40698389077e0f0c4e8852513920d0c4e3850b066e2e52039c0730576050c023853f00ca06cc3a0817f02d2062416582c10f5227344e989cb138638141ec89cf026a021c1e685c907860e1c1c68ba300e213fa0b4c74108ee11b40b483d9026a070611881ea826b05fc4e689c50382271a039c2bb028614fc146806502fa05fc163816b1dde04d41378239063e3c04118822b046e274c4e389bf13a2149428580728577050c023853f051a01941bc82c7075a05ac7778473026a05f40bf82cd04de08e418f822b05750de60a18047008a14fc3a0806502fe1624160837913be279c4ee81b513aa02c44f18343089116260a180470a7e01940bf81891dde12e423982cd0a02003c0a080691d4e0aee1ce829d853a0c9c15d43798396070c0bf837902a626f21bcc2c10396070c0bf8379136e054e0c7815286f3070c25482fd05f60de42f3874b0d760a6a224c3371662073c5ab43798396070c0bf85c902a6063c3d38e051375054e1608b611b36131c26585211c0a38641c441438a7e1d041468065030a05fc0a1885102a60c540bf818505d21d940d98e110411054e174817f030a216c0be81891dde3bfc218831f08e611e442b885d10be089c42c83d910c2142c0a941438a7e01940bf81850e82216c3b284a905fa12947068855036a1434427807102860b2c786885d0312215c239847910b20f6443083cd0b922ccc5cd844906f21c2c3a585e68aab0b8413b453f80c61434146853f0aaa059c032817d02fe0334700831f05d237f43d781b50f551556031817f02a907064e781c1139514fe0c2817f010a1d946fe451182fe055428682cb046202140f5450d830a05fc3b280108a0305fc02382cd07ce13ac19387b3002113ae3da801087cf1ec4008439d93d206d44eb42cd965a073c5a742bb93da06d44ed429d93b206d44f541c383a2075459541558f5200420a9c525079a2e7a039cb6d03e22cf2032c15500de06040c1806503920a740a982eb00ca05540be813d038602b41158073010a071c27e821080e70bac0e1822b015a1564008805109920a2c039429d80ca060c0c282858ec200420f6c04b05160f720e4c7790021054e0a9818300ca06040bf88c3037f1dec706415382aa01941f3818502fe060c40c81811186237c0e181c902a60a1431988ed03da13f40df862111b212d42488ea511ce23a42e4850d174907b6032817f0306054c0c088c302aa06140f68818850b054c0aa8065030a05fc0c188190302230c28081ec82a707240c2806502fe060c40c817d02aa060446183e7038608ac46f84ab09520c0417e850509ee07940e38073051e0a2414588eb11ae0a142e1829d11da054c2f284eb11d214fc1ce428582fe060c46e88eb030a20640588181118612ac2548301059a23b40a982bb0ea2191c2d8828509d6162c474853f0c390b361658479059a17e40c481571dd603e42488fc283930614032817f030620640be81550302230c1f388df095a12ac182830111de072428284f7038e01cc165828f05120a2c47588dd11ae14442aa84790a3217e4474857109d6154476485b08aab05fc0c1828b11ae0a3c4758289095612a418082fd11da054c2e385e516c6068c5b74511830605fc28288df09520bf417d85c3053a23b436182ba853b060c0bf8505095a0c1417e82fb0a3223a427585510d7e0a720e4c18302fe019447781550302230c0c288190386237c0e481ed83da071a0e4c18502fe060c40c822b0302230c28084fd037e18cc46c88ed0b8e2e94288850d11c623a41e18554838707240e184f703db0b2c0f643e7830606040bf88c3061e))) (q (q (ReplayFast.packedGroup 6 0x4264b788c701ce25da078c3911b3103be1ca81f51c89034e1b78da0819b2c9c064cd8b1c71031e6d181b8816302c45a884d516fd02c627084d316b902be2b28f30815b010c41540ab88f20622054c4391bfd029e2488f2c814717dc2fe844b08e20ee2042c6290499020e2df8ed908720f6a039c6230c5a125c7964065887603c2025c557110a156a024c2e905c60c34185825f0ac6090a023c5d10c3d01161508edc80730c8c5af4011807201cc0898049030a012c0c0826100ca00443b18e108023060402380c3015e029c0088321064a1e5c3cc8045066e1e7424c8435083501165a48b6916622d5c5c8803300ae007405140398092012c0c0818502fe20c43c780390152004201cc181009605fc0398185106201144a380490192031c4a7878f012a019425684ab060a0c0425280391296020c4ac80b10dee0334056858b01a6021405540d38f1e02541aa86e70d2e06ac0f9839b015503361468109019a155c4ab89530a4e033e19b839a815b05fc0c0804b00920614418878f015a02ae0558952815b02c437b8759009606040bf894b00e606144188045128e01244a7809500ca12b4255830506020bec2528039019e1d142d7895b015a1b9c34b81ab03e6371c1cd895d0b2e0212056c355015a0cdc2ce8956819f1a4c37181ab06aa02b40f983371b8e255c2d0895c816305fc0c0804b007201cc024894f030a20c40228947095a12ac18086470dc2033c4a980b1015a25742c5859712b613bc2d740cf830205fc3c78185106202ae0558010819b1e3c27780ee81631b84323804b030205fc4a58073030a20c402289470092253c04a828d095a12ac18082fb094a00e429780ad0b16371c3ad86f907360cdc4ab81090b3a16bc4ad40ad810a0d5427781e312b502161468335066e255c08a8435083e107413b848d05c20ee40788f24810706040bf894b095a12ac182830109da020c0d581ad03e6153c39a86c509c20d5a041c4ed0d2a1a44362872f06aa0874112833512a6149c295895d05da126c3108e990c46167c6ee404980e6012c03284ad060a06040c2817f0072020c0248831129e01141c4894712b213b40428953077e02c4118894b129202b4348872f044a15440fa81d5165102b61828301035606b40f881cf16510216276818502fe060441881b3095a12ac042895d05da02b410e82251296149c115820e815b0bb414687350d8a0d5419b8957022a168413b408589da12b42558305060214a42a787350e6e1b1434b85e906ad012604180730096019425482fd05f612940c0818505d6044c08b817b093e12d425984930092033c3b188451096211c00881471076172c0874081845a3c62024c07302260bac0bd8117093a020425a849f0106012c0328181030a01241c480d3031a02141158549019a02b43cc898712ea00440da8147133902b619b80ac819b1e744bc8989002206d40a3899e815b060459c8b97015a14a44c64049809201cc08982eb02f6045c24e8081009606040c2884503c22102024c07302260bac0bd8117093a020424984b5093e012c03281b303020614066804500923c6c3b188451082212c423883d106e004419b852f028e01c45cb8b8f107615241af81b5046a20fc41a851b0ab50336039811305d605ec2598117093a020425a8083009601940c08185019a033c1ad883c821f20ec1468df701e21b041e68842819f011c069818d0f2e08ac4b88011130606d40a3899a819b045c039811305d605ec24e8081096a020c025806503020614066883312d22594069833704562ce4056895e819b0d24039811305d605ec25a8083009601940c0818509da02141c4804e810b21243d080d3031a0044115897d028e262c0da89a0810701cc041808505d6044c24e817a810b020c039804b030206140bf88310f1e253c02280cf019a251c04284ed09de2564077c95b0aae14ec22085370b2502160c0804b02fe061441880cd00ca06cc5b58f19129607c459d40838106060402580ef01090426277895b0b3a3b62077c1170f3a37f2041c08300960212056c1f116d102160c0817f0f1e37f2041c3ff010201cc146804b030205f40c282eb022605ec24f84b3092615cc38e8dfd0f4a1d8c3cf8799008e03343cb831f054a0cdc1618b990b8a1e8a040c073051a012c1a183470692139c4a782eb022609da039c04b00e606040c1817f1186045c4698185102e1de40088081118e08c404180d3077e15641e188d106862334467833700e205245c7835f11a902060c1818100961de40bf88c300ca01cc0088185102e02141e380ad01a608ac04040ad8302060c02587791bf902160c1818100961de40bf88c300ca01cc00881b300a23c6c040c8c9036a051c46540738302060c025817f1186061440b80a70391012e03982eb01020b1c0be8289063e012c09d81550462019409e80850281012e0428073058e060c0c28065027a0bac0be8289063e012c1ee8132810301cc1758081015a04f40bb8df6815b03bc042807300ca06cc0c180ad062a0b0478c813b026902b6039808101de02141758065030605f409e831f02760424087822b009708a4025408181de0214040807300ca0c641458f5d027a012c05680a70283060c09ac109021f043c0084133903e20740da882481df0214040807305d601940d9817d05960f7418c81ea810b) (ReplayFast.packedGroup 6 0xf8c693404b8a2a012c2b2815b062a0c640ae85c1096e3b2c2fe415d809614542f58e8d07bd056e02585151d1a155a025c5150ad2012a042c31506323c72025c04b1d96156c18a85f680973c7c28a858b0ae216cc2bc804b092e133410a8315046608b411b8513086a0f7c3198ef50a4e14d46e98dc50a6e0214312815d02b6294c52f897313f22a1416e818105720a04701415b8c4a0a5c2c582f508fe08fc2ce815b130a269c41f89a513520b740c2824e82b7060415e82fd02b621ac51a807704a10bf63128aa315c62b8444c8adf05ba093e21283af1c11056e15e81810c4a0a040c7824f0d661abc33d86c902b60b740748ab885eb0a5c4d58ae514722c541ab88b882bb024c14b858b077208fc2ce82f505fa0f6423f815d12ee25e44ba83cd06be30aa0aec625030205745268a6114ca298c16e83a9084a38220aec2b902ba09443398a570eaa0b746e343d992f62a6453382b904a10bf617e875306be396a17ec97500f221fa17ac2f500fe01ec4218845108e20e44198841079a063c1af8d0085eb189417a82fd07b211f44cb8af315ee22840c082bd084a1214280447d8c4a11fc1af899315d62ba444d8181057a109428043d9856e063c1ec8251148a0d7c51e43d992d60d7c4b2425181d2057433986770eaa1ac412882f70502371c3058485147d021611f859d07b2021217ac2f51835021614b808514d22b9c57d8af515f2228c4cc8aef084a0f3423e8185057a0d7c5ce8500810b024c14b8085147626b445d8a8f162e0d5e140818f01d20c0603b8644810b389417d8301010a284414085768603221c4bf8a9f153a2a6c54a8185076603a41e6835f173a0c02042c08505ea0d7c4d78b19148203a4140835685eb30bc0e88c0c810b0adc58d89b3163a292c46083a901d20a040c7809905ea02122bbca59131a2b040c780e90c8914562cf85bf0b7a12dc2bb84cd0a26156c1ef831509f214522cfc3190626156c28984cd0aee16ec25b856d0bf1164e2c9845d08c229122c9ca3908b628d22c6c4850c4a0b6c2c68b8d1c1114562fc85fb0aee0c5a21ac4750a2a17ea182c5d31de90b7e16f8606821310d408442fb85f6136c18245898abe13cc2eb458581ba3cda2bac34b0e3d15ce12c80448213161476b81088ab310b4789454f825604622a4c25d1e45151e20183d08a870974782408189f23854040854c8a5708fc29582408a7f09747ec823f0a570a6413080c88a5313745e945259c92046420681388a37390c71e8e4882af018c0ab4511897637aa21bc05d1dd1104613582550479047e0b683ff023d0db6030817706da07b41078e7486db018410180c501650d16273841106da0f6c1a38345091e119c21b8208898f131c27383470b52126c17385430ba90a6e35e829a8a1b087c15b8308863b00fc08080c1063a05c2285c4bb096e0e1a280c3b30d0113fe06e863488ef138c23b44ef80b63e0a276c3231c5112fe0f98eac889b0e541bb8e1a847708e411d8e80879309847d643c387920f0c29243f3889a0fca117cf2d045e0ee2256c0dd1c9912ae1208f09043912962b6806f044b387411283fa893f049416a848702023acc3334497846a012c2d644778c1a13e42a3426984fa065c1344473876e086a1dac3b7076a21f411b8a8c884300fc13f842f024d03d619280f501f50c1e1db842f007e0a0c0718a26860701e40718ba885ff0bfc1818307084204a222fceb700be18e2225c56107ea0f6a224c4890756192a21dc42b064e1c6a21ac435120e0394531443581d2038c488421b812e086c05f4297852e10d44d3845b135510d622e846113610a5e231846508be2c5209bc297088204da17cc52d0dc20d4a17ac2f905ea19e2067c483019d011e1738046863f0a0c18f442981ce10a2218c101024d10a61db828316a9106e0c784158d9210266f681de87db0e440f9831a87d7017c6c643dd84c6102408643c78032007c5d543bf8b9e06f42ff81ef0d090eb6312842903060b7c08086ca874f1d743418172873b3e9467941a79a6a069c665439b82ee04621c4c1a317b20d2c5ed437983462eda1bacbc91e9e2f1a1b5cd3309aa33021abc18f0c890d565218461146d0bf617e8c12868731ec6748d1307d631ca18fc0e702510c461d38d1486173e7466042fb85f6336a182c4d919a50c0623e83cd084a0fb436742fd89b2302a17dc4e11a710b365a582cb834a2c7a079c4551c3a03cc399411b82ee046a160cfd5082a07240a58f2c857700cc0ce8dbf02210abe1568242854b0e543988366854304ac08d429d8aca13e47b24285805e07c4735424d869a37ba0aac7ff099902c60588154846302c4218422f81620dd2114c0b106d5089605882ae83d302c40f441ff816207fa10ec0b10621083e05882a4841302c425f41ed81620c7a0f1c44706c9078671b80bb0bb9075670e856d0562098473685e0839309cc7e441c38c4a0b6c71141c180d205e475041bf80ba0e4c0dbc0310daa3b3a091c403024506ae30684e30a99063671d8242830f10143a3417d8532059a0bdc4051c2d05ae036818682d3101c70b41678c7e364a0a9c4f11bad051e0108e16828700c431f414181c624fa09dc6250da104d65038865007e23ca099c32309f6138c6e14117812e02644f741138dd21bbc6c486431c721a7c087c26105323c9a064c0c90d3d)) (q (ReplayFast.packedGroup 6 0x41e0428fc111f206a4516842d0306057423081070ab6155c75d85190a7214f409d41a98af23c5a0aec2930af616f20acc295035d04ee4fb8a2b1462281c50a88f909120ea431282dd022f085c1418296820f0c3c10a8319046608b411b82351db216fc3188a0713ee28bc25984230882285443488f905060adc0c283b3017a28c405fc5390c4502f631282dd090a1b42042c58b0b2a166427184e70b36155c1ef8215063208cc1168237046a141428b815d1e3e02142b885b30af217cc1ad820908f604ec05e80bf0296041c4fb8a15145a28c45108a2f10d209ec15b84610c4a10940c282f4820f052c05f847b0762041c4fe8a43144a291c506886f1436109c312818504f60adc368867d0b2614bc2478a3c820f0c9c08b8159020d052e0a58a0482b318945b38b7717022e245008a1110e607dc1a7807b166e2c9472f8b2e82970b6c16c8a10822f05fc0c28b87109a2194439852f093a21b2083c461076211ec21d80df009e04e205fc47b145228d44358a17141228ec5118a3713f210ac0c283b704f60adc16c86250da219f42c9852f091e28ca05ec47b0ae20c5410a814b017e09f405e81a90c4a0b6c0838a7b10fa2a241da8a53085606140cb815908b62a2c249848f0172045c5428337189d056632586b904c9041e16d862508f611840ac887b150229440c283b3084a3824325852f0d7229f4134849d020e27120acc46104fa10ac1d88327035a10ec32580e10da2037c0ac86b900ea3b4c0c480ff04d225b20d6c18516ca065c43a40eb876210ac23080eb087506a613e8a9d14b22a0c547888714d2109416c819707620c9c230818505fa2d9c38d80eb84921b4205ec47b01d602f45858abb03522b9a05ec27d035a0c9c0e6818f1552228c16c819716ce02f20e6c32707620bf45a98b4f032e038403d8892835b118413e88b715ba2c4c55b818507660adc0c7842505b2065c5a686d081d709f423d862505b603ac0d68461039a223444b88b5032e0adc0c7842519822d2c36886c906f610220e6c46104fa10ac1d88327038622240cb82fd16ca03840eb86d083870adc0c78dde835b22bc44c888f0353063c0cb82fc81d70b6c312827d08f602f407583b7008206a4551819705fa06b415e81d7056a07344c880c1159e195435581f9012e04f44f041ad876e10ac0c2847b06121b4432e845b08e62b9424989e0835301040c2827d056e063c0e1869109d206b2075cad51562063c0cb830a817b061423083b300f6038405e842515b60adc20d40bd80f60ecc0c287150c961924379850d017a0dfc550809501320d741098ad681c3118421580e0817f02fc44a8acb14b62b145648ac3030a189423083b100f61094070c7150de6189a05fc28103b629c45368a6b14e621e4527842508c20ec40208625030a0b7417c852d0e2a382421d86d106721a4432480e101d609240d480c11ec602fa0edc281056e063c10d862503b62ab4555888b08c20ec4193842b030a1b44677860319e9086e4558b01160a0edc020807b0c4e3aac06041db8c4a0b740ed88a5114e10ac23083b1064e377a0edc2dd0c4a061436386c90eaa37b46e381db03be07cc03d82fd15f9052e0a58b0714de2c0c55788a9158e189415b818f00f60b740c282810829052e127814b14c62a9c0cb819105f9052e127827d08f6094454b8a9b150e295c44084270c4a0b6c1d88197030a01041a582b304ca29e435c865d0c96086c22e89cb02962a621a5c2db0c4a11ec368867d08ba14bc54c848f1521094615b818f05fa065c560825111210bf66608cc90696330a128c2db0c4a09f40c2804103861b243488ded0352077c0cb807b1571093e13e8a7f16222c244598ad9056e189416d807b030a106a09dc053049e04ec05683af04a20bf449f43af94de2bfc5638357831e0dd217ec25116222c3c77d8ab484a30dd41c48bdd032e295c0c78aa6827704ec12882fd007a0d5c1ba838917ba2fa40cb832714a6063c5514357807a10b41ab8aa114a22adc07382b70c4a0b6c1114357832e2f642708bc285fb0a1c0c182fd10f6223444b88b7116a0adc16c810303861adc13442fd80860dd41c48bdd17d2065c193888e84a3094443c8895114a063c021837484a310b401e8251158629ac5558b0101ce0adc16e8625044509461ba838917d20c9c562818f14d904ee1288919124e24d44118909126e24cc49c82dd050211841d88185056e109409d425184a22074410881f104e20a40c78197064e3302128c27d030a0944494891d1282250c485893b05b2109431282b708c20bd61d986d084a301041ba838917ba2fa40cb8327123d093e127825111e2240c47b88f5120223ec47c881b056e189416d827b084a11841d881850da10946216826704a227d45118a13144209fe03d842884cf10b40c1886710d621cc43480e708c20ec419386250e35094613f842d0306099c1db8251020629244ff8355143a189416d8297856e1b42133c27f085a060c4fb8a15145228c415b8461076618947764251876e00fc21086670cda1ad432480c104a2280403d8a3a84a309fc16d8266849f27f45218a25148e23fc516886f1436040c0c1827f08420adc33581c2815b093c05688b2849f010401e893e82bb0ac40ae41a7849e069c5ef424f8342068c5fb41819a3233c20aec59b0986090a0adcd1119de) (ReplayFast.packedGroup 6 0xc642df84b3017e16f42b88423096e06b40ac8fc1046e014c0ae82331db2020c0d484c301ca010403c80c101fa04ec28b85530bd6024c09281890212041a0c4c07b031e01dc5ea8bd117ae18044d6413b81fa130c1ef84e5020e0d5c0844107977a0de45da40c1810a0c642df84b7062a076c03c8083010a3f040ae81a9035a0c6476c8159046608dc02985bf096e12cc21185bd0ae2039402083b7061e02fc067822d062a0854083813b0312030432b865f1bda071415b818f03be0dd428284e507bd07164898911122a11843128485095d06261db807500f606244898911122a037c19384610c4a121438d413b8502010409d807500f6062406f81290cda19ac32481c5064e11842ac41c59536295c07184730566272c09e8a78827701047058124820f0a0402083b7063216fc211822d046608547e08107027601d4060865d03a210a45438ab9038a2c5a0e8c281128a243448f81c585ba143209dc3190b7e12dc18a81c4820f1894590818f151d01e604180851f8205740d481ad06323b640ac8233046e014c2df84b70966108c2de857101ca01041db830f017e033c18a8215098601e408381db15c224ac5718ae7050e1894242813b00ea071605481888277030432c86490cd61c54218845b13c204fc572410781fa010411b82330986130408381250126145c1ef84e504020dd41c48bf5177a2f8c0e88108820f01d408385170719041e52f8077132101e60208233046e014c067836f020e024c092807b00f225ba092cbab1762068c5d6410780820edc1198315042a041c0c480df07b604944978a63050e01ec5134125876e0c9c2308bef175e2c945f3871b00f610045324107846e08cc1b78e0a81cb0c3c05f8233046e033c1168315042a13040838287008604ec02388a3113a222444f8625090a0b7409280df01ca20e4055807500c607140ed889907620c9c0708bc703a22f820edc51707be17ec29d8f59070904963128129024a199c44c8755026904ee440887710ea220c44380e7063e189424282dd0cce1d54092887d026b145c1ef85fb0a4e04ea092c3b108c210ea071c62505ba388a023c287056e063c08b88911f5e037c07188430156018c0e28bc5036a22b4023813d117e21641d688bc822f039c5c1831e820f08dc1168233062a0854187882d104220ac40e881f05020adc08385270a72154c41785fb090a0b742e18124820f0f7c3118517105e20a4312848505ba0ec423086d0819f06140c18821103a063c1668b5a810706b40ac8085035205747e0810701060c6411b8ed90b7e16f425b84b3019e06140c1881a819f15c411b822d04660c5410a830f03b6045c09a836f0762052c06785050aa6188c10b81f9143e27cc312848500f603820fcc1d903f1085e40d8267090a21ca0ecc07b03b107e623083b1140223c4312848501ce10ea0ecc461076210a431389030de2189424286cc829727fc4808a1d04fe21c209ac215062a08cc1168237022e076c09a8901146e28744388517085201d41c64135846e08b41198315042a0c3c0ed80cf0a2e154c50b8a0911f627e443586230506039c15b83b7007e28ec11080bd075a258c2c9813f1371033e1ef85fb0a4e14e429d84e50b8607e409a8a031432287c0678866826b170c0a581f903b604d450089f110c60b7401f86091ef60c7a0a5c1f911fa240c479881b019f0eac04c82dd019e3abc3044135856e014c0ed828301ce04d45208873066e00fc2148bf303b22f2209ac1f90b86014c09282dd026a282c19b80f917750496312850e822f076c47f8a0d143627f45218283056e045c51a851707be17ec29385390a76170c52381f90c4a1cfa08bc86f007e0edc50d828313fa0dbc03d8a27060e037c4b38e0b0155020e0428fc1035205640d6810703b60574261855b0aae3aec28b85190a4e14e429e84e5029612dc2598433039a045c51a8a4711fe283450d8a3d13fa290c1d8862505ba121410b8283066e0adc731867d017a1d7c37d8a250b2618241cc828f0b860d740418458822f3f040d481cd03b6057408b8a17141223ec51989f9147628dc14180e7042e0eac15b862505ba02f433e8e2308c6288c3358963051e049416789b903af0bac0f64117876211840eb821b149227fc5078a1d147e189416e8489022d086e23083b104360cdc4fd8a411416286415b8217050602f210dc3271a8a135467241f98906121452041d788c20c9c1d888f511fa23c448188f31202122410b82b70c4a0b7419b86cf0da233943848245048e0fba0e6c18311fa23fc47d8901064e0cdc5ba414b8a0a3f040d481db02ba16fc2dd8ea9062609e42b885f3041207341d881d7029605fc0c184a911ae23dc47f890309320c9c2c6890083af18942538a47143e240c19380e70ab22ddc1a78b8082970ec423d81db0296118421d80e101be01d40c4896101ce03a4462414b88f6052c5238a0d143627f415b821703ae1b420edc42b085e23fa0ebc4610b262894246867d06a9073623d814b146a285c50488fb146627e45118a3b0856060c1d58217056e19f431286d1146e12342c941ad810a10f431883190aae13941ad4159846a0562083c08502ba3f0447c8a1503060a0c0838a290a2e3a2477883df042a0c541198a070a4e14e429d89f7146228ac15b862505ba1b1c3aa84750bf6122409dc5c30c11)))) (q (q (q (ReplayFast.packedGroup 6 0x1de03b807980f2205424387b880f3128c2508e07090a1eda03bc00f00f20214041880f09d6204403b878a810b003c40183e7100a01dc3c2408388c20ec41938083102a1ee43c68101168e05d2041c6251c1101e640487870f66203403bc10105be19340b740758a2e0e12029c18f017d012e2ad85f503d9011e025808502ba06a40ac81ad0106011c2ad85571d76141428b85190a4e14e429e84e500a602b40c18287085e010c06a80ab00ee297c5348a6314c20ec42308107013201d42a584bd025203ac4b7407782ba06a406b8043085e0a1c0c1850501c2038c31282dd00f22a1c54883b109120394368871505720acc379897714f21d340a2807500ee2a62072c2dd0c4a11742328a9912ee051453c813f1f8e272c33a80a102e501e6312842f030601e4337854b06120ae415980e7150a25cc53a83ab01ca0262073c0e7064e11842ac824b18d9038e5478a9b064e039c6458c81034631b2070c42f030606a40ae8fc101be03f409486690cda19ac2a587070dc603845478a9515360c9c230835307de0cdc2b88ef91539038607182b301c2040c53a8a770762118404c41038c4a040c54283b108c21b3c23f81451525040e1d5809908c2039622d8145151503865438a9114f20ec404c845d028a2a62055c50501aa05740d480d7008602ac021842f050e060c28281a902ba3f040708ae115ea2ba41d8862505ba1224072810301321b442a582bd056a049c4ca8ad301fe045c09e89e515e1040e22e846515e626540a2874d15a601d415a81b503b90396312818301be03f4094866f0cd60c2436782b508ba2b4c0a28af281c3010c2178287030614140d4815d1f820384334866d0cd6152c37887070dc6039406f80fd0212038c15a812502062b7a092c6250762118404c86cf15a211fc0a28aec82132b9c577832708c20d4c1f783370ae23be457c40e582122b9c313807f01c9042607182bd056a03943138adf1322040e56783ab0132051422d8ae481c3010c2178287030606a40ae84bd0252049c06f80ff01ca040c5778adf0c4a0ec40708117090a2baa081c42f024e03fc0c181a902ba04241678117024a041c571810308622b144f0828f03ad04961d58ae715f20c9c241833716ee038208bc433083e10742dd848d08dd041e1d5810682130eac4c88999020f189424480e081cb01d43a689931332264416e862508c20c9c1d8848901321b3c38a86d10d5a1b8437981d306a60df41c981fa81ab05740d48043085e0a1c0c180d501ca2aa45538aa3154a18941d8846109121b3c070866b00ea01fc094898101d7037c3a640e5808602ae0c780ab06e90356217818301a9035e021842f0306087c10c80d594ae294c52a8a4d14b201e41d884610a960262056cfc1015a087c10c8904815b06a40ae8fc101aa248c48b8925123e2414490842b050218941d8832708c212240e180ad01c20b6c16b807f1232246c464828f1c0103560d4815d1f8202ac05f8b2301ae063c48680d51221035e49780d7125502fe05f837506a20d3467c40d787620c9c05f80ad01aa063c498892d0c4a1224070807500f6035c41040d588c20ec42158907122a243c140862505ba1224075824b0da102b65a78b6503462df2029c159010a0574023855b0a3206b40d485170aae14f429c85271d76020c7e0805301573f0402840998c4a12242574079885a0c7a03bc35f06fd014e282805315b224a45508add15ae2b5421681830c4a0ea424484610d9a12bc378865f00ee225c76a8075015501de10c803d0dc9014e282805300f2026410f8076813329fc43d8a8314a229f453d842d01ce00f404c83a90912118417f4077856e063c05f8bcf03060a04056803d00ee10b445b888d116222bc1f4862505ba0ea424486d0817f2f1c67581a5198101e62828ed500ea02fc10f8078817f060c53f8a8314fa29ec21686250752122423086cd0de202ae197838080f30a0415b818f03be1aa435286a70dea1ac403c8b11161a2c2c07383a908c2094c26e838080f3060c312864105ba2ad45588ab3085a11841d484890c95014e140891d1216250c49e893b04320b7415b818f0c4a014c4138ed501aa01d404a81df0d4237b435586c903fa0b2c5ad4053875208641408185013201ec7dd850c808f020c0d68159010a06a40ae8fc1098613041878215062a0c64119822d046e3b642df85bd00a612dc25984230ae2033c05f8079008e02ac14080e5123a242c49f8941104e250c16e82b7090a189473181db12760ecc23084ae81cb039403b80ac81cb0424072810710f504261408b11156a29fc587862505ba3bec2868aff0cde3c440934107863e199c335875501ca2a045418a51090a189416e852d026a29ea072c281056e063c08b40ab817e033c56c892915422b6c44b8add14ba0b74242803d0c4a039406f80ab00ea076c56a83b308c23dc2072c03d050e130409482230cd60ad42968acd15aa145c1ef8385071a0c1429d80670315011e2b88047015a024c772892881270a0403b890b104e23340c780e908c60c0203bc281007a039c45b888d10f6189416e82b7031e3792023c57100ee209c44b804710f501de07e809301822b64494898f050e0af403b815e8183063c5da80c11346039c46640c181d20502049c0fd121629745418a51021225c431282dd0572088a03cc085061e) (ReplayFast.packedGroup 6 0xa47b940ad9a3e34141c88cfa815700840118f6881530e9c245409980be031a04bc4df1b05024e2218d9e8113137c6ae400f9f2e0264007855f0bd6160414982c50151003e15885eb09e6147c04c8f970abe16040078293011216fc25d84b70bbe115c70e82ed015502262af85eb0b023e5c149800f0b7e13cc28f85890bd613cc2af85d91f2e02642c0829308ae083c0f3850a801f157c2f5858109e6003c15880930bb1003e7cb8099058a157c2f58581052613cc054851f012e02b400782f10439003e2af85eb0b023e5c1498099058a13cc054851f012e02b41918dc9001e07a41c382b10e85003e007830f05ce0bcc0f58089029d02b619184f30bd6157c2ec8589055611a4055c1e9070d025e2f584f30abe16047cb809709760a4c2df85971c3902a627985eb0abe08cc10781ed0bb218543088557097616fa04cc55f0bd6160427985211f2e387411c85df0bb2124417685970c46154c041409785621762049c5950999024603782ad1d6a12ac0e3408f864209cc2b481c909ce131c266408782c60a7c0a7408384ae096c0f6407388aa15ac39982b11c3a15fc26b85db05da13e41b4807280ff09741fa80f880f703740b4407989de07d4390869880cb0a44032407780560d341c88ea280eb3d6c73c8cc080a70ab411e404b83e22c9c0178dc0808f05846f840418332362c25f403f864a159c783403d880636d2008c15900f6014c01e8237002212dc161803f0b720a9c025403f8e6617e201ec053088210f40238051002202a421c84b700f60c8c03a80ad001e023c041874d00ee00f4020803f0b6601e42828e928083132c11f403f851e16f42b880410f7e1d9c3be8791050600fa03cc43d08721104054800f011e1d3401e8077010601442198423096e0b0c19284cb098a16cc2db85f9010e17442d482e103da010410a87bf0f8a025c3dd405380f60b0c023832300ea004405683250642003c1ad815901aa01fc25880530bf215c403c804f011e024404980f90e9a01dc01e80ab01323aa2055c0410f7e1d9c3e0877d0f2209ec01fc03f1e29026603f84b100f60b0c02985f90b6a011c008832501aa01e4190835b001e02b42fd8159009e024c07c832300ea023c3a68077007a10ac04885050b2e1674170804b042a154c29180410f7e1f143dd81cd012f1d9c0ec814a80830c8405f804107122fa2020c04100861d82049c0931f810246027832501aa024404180939e4604da041c00f011e013c19080828123003c047804f064a03541908fc1010703e43a6803d012e02ac05f403d81f2013c3f487d10f861dbc060803d0f0901e60238011099601e4754823e80f308dc7e5807f096201ec16180530bf217ec02384cb098a16d430b804b05c20b8c2d484950d09014e03f847b008e0c9406a815906420d6c03d832300ea004405684c9098a170c04185d3012217ac778855b07be15147738215063208dc29384950b7e013c2c5809300a601e44004053809e131426584c9019e014c3e881550f861f7c3b7880510060adc14081850766109405e40538856014c04c83b1076e1dc2067c46108b6202a029c3210f96014c3ed40998c4a1814703875d0eca061432540938fd21fb43f587f10f5a10ac1d884611c0d0246023801109961704147823e80ff082403f85ed0bde170418c855a80ff011c00780ad064601d4104847901220c9406a801101f611ac0ac832106b6026404987c30f921f143dd80970f2203a403f8c028133003c04883250fd21fb43f587cd0f2a1fbc21583b1064e01fc5978dd5183e11143384093808e0c9406a8011041211e407d846b06420d6c1918075015a024c3eb87d101321f643c980e9190e32242238c908127011c00780ad064601d4104847901220c9406a801101f601ec14c85e3031e024c403879b00fe300460c8c0f0b9a3032049c20908f2011c1928011015a063c190835b01aa03ec10f815909960d0c2b885f31de2156c18c82370b7e013c11f8139017e165c0678093018103562bc847107ed01d623a8074815b08cc28c855a8157025c04c818f0fda0c9c3f540998fae0c9c3e940978f920c9c3e2408586420d3c1a88ce48107183c30985bf0632155a03dc04709960044120407986421f5c02987c880ef01443cd88010f16201c3f687c90eea010c1814011808e132c19084c90646131416482931e3e15f42bd815d1da2170425b84b3084610cc21e8e7f0a2e1464008825f01ee020c2d28271047207b42f08553074204fc03b817f03061dea03bc58b0b86097c07b84cb099213142d282390bc209c40f6813f00f2037c1188085046e085403d86070eba18942828077012e02643ef87e50fc61f84230844880f7205440287db0f1a20343bb87b900f60ecc18e40998c4a14bc3ea87890ee61f1c15a8222812f1f3c3fa87f70ffa1fe43fd876d00f6041a042c2f7010a0b7416987fc810b1f9c3ee8781093e1eaa03bc4cb098a169413881ed0aa608c411c805100ee021416e82d70fb9020e2cb85d1048501de12f80f700a2162c2e183250996132426285a51fae09c411c823103da178411b8553027e01dc04b81a70106056c40040978f4e1d9c04b87bc81070c840414085864220143e58083834e02fa008c4230b16170c19084c90646131411a855703da149c3068dcd05a20ba413a82eb0a9a06c42888011012a)) (q (ReplayFast.packedGroup 6 0x63670e8733051209bc1b641718c7a063205fc0371d3a03c431b86e906920ffc6c480be826b067c0d3408989c2022208ec403080a32e2082c06b044903e619a8527072e083410987e2819b00e426a828e817f38cc1e4811c8103020410084d51c3a0984040802502e2129469b40a389f2138c30687170539020604081db008a135409a80391c3a098426a8d750ada170c05f80c909b6028c1498d6c817f129417d409981f21772040c0cd008a02fc0e380cd017e1ccc70e828904c20ac4252856d09e604140e482710396138c306829d0bb2020422184510bd617c41c78dfb04be07b404e855308ee07bc26a8c5117fe073c04c41cb89aa314462f8c3700be07cc0198d9509fd041606684d5017e041415884a518a2318c02f8e2f18ae00dc20184df18c204dc7858c330886051a082c7331c3a13cc11d85eb03d102fe70e8261008a12942b684f30b8600bc26a81051a7a07c40648d6b0642088419084a51a7a387413082b10ada13cc1f581cb09be38bc26680bf1af9041670e826109aa0ac4252856d0b86041401680c9195e07246a184031dfa036c642813703b9041608284d5056212942b684e11a6e04940cd80db09be38bc64981371ae1041670e826109aa017415884a50ada13cc2e181050392085c0518d6f0642088627384cc842f34fc15c8cae820b3874130873309aa129427985c3047617ac10b80a3044103362798039094a3874158804504c2033426a8c591a7635cc0168e3900b632f4346868b03921c0c0a187271af2036c2018c9503aa04dc2218d77079e351a066c2871c3a098425284d51a7635a419080cd039e37f461640c98726017401781f1024a032471f8711020a066a15cc0dd031d028e02e8395031e01ce06e80c8808b3a5c22a80730e66387415880f301460a2412f85f1008900b606e84050059033e7a980ce856f110c21b42b389be32da155c41305410806012820085531a1c067404b832a064c02542a58ada09ea0e1c1c302490a6e306856509f20a742ec846b0bf90a5e71781d0852b15b412e85430bd6039a008cdcd1dc609846c281ef08ee15341de80110746123c05741538642054a149ce2f1afd08962b68224851f13846a3428b9d160902143c4d518b10a1626a8d5284f700bc13d42839a1e0a062698ce884ff007c2ba418781ba061a13ec4dd1a4d09ee1cb8e4b0249076e26a81da84f3138469b42699ec23da212dcf8b04b5099e65184d11951099662484d11889047e1cb80d3023e0a1212dce6719d9094e677825189a6345a127cfa119e5092e7c78c3c84933e6c669424798ee0f840078342831b07cc0c68166848b05b47e9423d99d608e62688cf0846f134467e41258d1a1a74092423589c20802119c021190508c626a8cb2845b00945dc415b804a005c0ad40eb804a03aa114c56d04e20aa4121421b89c2086a111c4e109b6356a110c4df1b01087626a8d548437137c6a5421989be358a10bc4df1a81085627084d51a6d06f627181bc84171384105420f89aa079a105c4d509b6353a100c4d518a507f626f8bec83f713546a841f989be30920f4c4e109be31520f3c025003a30820eecf931a6d076e26d8c5c80f700cc03d419180522f92046c02f1eae064404641d9805e02320ebc4d509c235220e9c4d51a91074627081cd89aa35120e3c4d518b507160fb80e483871bb47c0414781b6051a020c1a10081024e2a083b907fe024a0e0c407071505ee01a817a837b36246c8860d09f200dc6d58f2b04c207bc6e68e3d0a9906e60d2870c831b0a640c641b5866606fa020c1cf008106c61c8800a828b18040a241ad8ac63ae20d4c563062d069622181a4834f0d247de41a587fe3cb20cdc02f025106660418fd88027004c006408f882e023a0c7c02f1f3101467e68f2505c209dc145828d00a1062e6c383910e4502f61c881f30179062615681c8830b0f5c79f418389aa351a0bcc179016904ee0e7813a82ff13847cd41758936186a0b9c0371b7236aa0b8c195019902f601b834f1b6e02f20b7c38f03c105ae6ed8e0e82d3017c0de41639c86082c73040b982da02e20a2c1f302890326017805d03e20fac71c80c90e220ad434682d50dda3e042408171053619fa0afc68f0c8604920aec07108a608a20adc4d517d1056665984d51939055612182bf047d051613181450bb9052e13180cf028b3a1c2c841419a9e13446ac413f827e00740098bc6827f302c00b8bae827707cc6c784be826f09747ec413589b635ea068c4030e190136026805101a206ba093c38f024d04a602e863e824f07bc72140a38ada090c2ef85db09f218ba022c0a305920112092c69f1c6238e208bc0dd1b39043612c8d9a81a700c41cb8e5509dd02861c9800a813f0e0c0b5409d80c63ee2046c05b03e2369c31a408b811602340e580d281370e540fa831a805b00b404d82bb02221994331809f0c75026e04d86dd0682028404e863d1b09026e34783bb01363612084c02b006e2f0a083c40318f9040e26c8ca4820333cc26c8d2281fb067c7de40f99b1213fa075c017178103a63968dad0da5039e2c1858708723aa2072c05d0549038e01983dc81c312d40e040df81ba3db206bc0dd1bb103561538fce8157037c05540cf8066066a063c025078d030602f81b8817f13cc1e040439b2200ac71a8d890cc204340218e84817b) (ReplayFast.packedGroup 6 0x19e099824f0806096c01b806718ea33ac06d83e5004636cc734838f00aa3ac460840678266093c201803709f613442698cf118da158c06d81db0296016c0af812502863b3403380aa839709b40e5422f89f60194141407180a20c2c117807119d6091466c8503048e0242122ccf9048a3ea462242478ac63e42122cceb006e016c7c88563033a13b40928c75044a036c31f41879e4609cc0bb8fd104ba1492038c187020a3ea403841199d3e3982038c071048a140c15682051d6a089c1088ef305de014c794814f0092110c0768119048e0e5c0da424789a63ce464e4245829609142b184d3035d09160da81f3006e0e5c02d827b02be04941ff8403080a1b743298739014a33cc1228c9c8483158c0b8422f80a20a0c0388453045e13d41104235989208d42a1825d08960fd42ce8f20847f017c21b839503ea3edc27741d7809a075a119c3e5048d08761ca8e6e841303340018d0e84030184234846d1ee907ae26e84e11a11072e12b823e82b33dfc0ac41af840208f20bacfa702ea0d1a0c3c4d309aa33ba026ce8f009905367d1821d19e5013601c804c829313b400fccf5003e3062053cfa7014e186a032c45300e208ba026c04d00ca0142027c719009d050627081fa826313546ab40f389ea133204bc1b518a50196270804d030501466818ce6809f3dac60e801d19cd013604b8e9101e615bc11283f3018e37e4190804d1e5a1504227814d02920fc410482411e120aac1ac8064809b031c112856f07e6102c20784130412061c0e5856f021a37e4037832109720d642fc805104aa013409883b9029a3c3c18781af03d6013c1e1814080cb019402640f3812e3a440798224842f085c11941318ade04c4032823f0aaa3c9212fccef00322f4211cc239004a008c63e423b99de008c63c423999e6008464742338466334a00ac22d002908de67a801717e108d60128023186108967a480ab030a300a10bc025004631aa0f8c1f11841025e0228187012e085a111c0330469025e2b780e500ba025c0e58223046e093c11d84431d8208e46778c9d044a31b211dc23b09a633bc0e28cf48477345c0e28d1c8473134c7708ca3044a345a11bc4e109aa01746aa8d57191635440e2822508863b046594223864213940d482208203088c080422584c6089211ac0d902e1089606c818e82a704dc2a1807f054e0a3413b409782a60e7426a809682a715bc0a0820102a6089427b8090844b089426e8cef19ea01e466942259a4e34bc03c8cde84431d5c1058310842f08d4125405980b22fea0c0c20101fb060426880fc8403137c270828483d3099c27082b283cf07a41324141899e050426e84e11a41072e1fa844b0816072a0edc4fd0121072e2b7854304ba3df20dac4d309aa30f2077c0ef19e903967cf836a80f301e40fa83ff07fa03920d5c02f0e2106762b1853e813300cc04c419b865606d20bdc0dd02f5061e2b38344830b00947b0413f88ce0612063c0c7027d05be2b48fda80ef006403b40ef89be3592048c2af01220ba475a4079872a03bc087807881fb137467540ef874a1c9407740c989b23492016c0bb019a03f406480cd02de00dc001802d1c3a0ac42528f3504c230ec67083930806163c77e85ab01b6337c09b8c6a805b03340b780031c3a12941308c9b005a30ea0b7c003094a3352064c0030b8615b40b78e1d04c203242698c3c82df15b40018c3f024a066c06d8c6f0a7e08da07ec0fd0395052e2698cd281fb03f4066814b00be000c0ee816f006e367c20184d31e6a33ca0b7c0030209052e07e814b09a6000c0d3873304ba08e20a5c0fd0006134c0c68cee820b134c67240fd819a000c07e814b0402076c01b8391020a01640c381e6820b0414604414b8006052c0f3800303b6101406e8037020a302402c827f02dd052e0ce84d30295067626980690066017c27f8d8901ba18fc34e819d03de19840018ce519de061c27c838f03c206ac679419d833a05a207ec0cd01fa072c100c0030402134c64e420183e6017c01980dd09fe059c6c4819d853206741308e6483cf041464d40fd819a03f40e5c4d30395076e0828cd48397000c0b7c10519a503f626980fd0297000c64e40fd80be0184001803301ba18ec31a86631b1203f46728cf302de061a07ec05f01ba00cc31a800319ca33bc06f81bd06920d3c07e8374819f0ac40674047818615cc27c856d0c1a1ccc15881cb008e097414d851d0bb104460f682030aa611da067c56d051503360018280810313846aa400381023a3c00140bb86423842001c00303ad02a6203814b0152033a001c081020a033426a80dd010208040ed84050176000c0128021002e079c5f48c8b1ce6072c221836f06c902ee0ed840504020374019808100d23874130827900be18fc27f87470d1a19841c78d85017604420edc2010ada03740198081042e09e402f817103b5085e01281e71f6a35120edc4e1052e3542066c081020a076c066821709aa088404084e11a6e308470e8f35031a09846aa8d510806071a10bc4d5042e08862708cb2842f03340ed8037010207742708f3500b235542018757028e353c26f8c8b052a354a100c039051d07c62688c2483bb110c1588e5c83b707441908e110101073e1ff8261038d072e03481611ee9071e1c881f31c7d069e158873300d205dc78082c71c25))) (q (q (ReplayFast.packedGroup 6 0x342469681b11a5d020e2b182af07f63984721826f0456020a07fc0911d6a158c0f78fa50806137439d8d2e81f30d7414540558062024c07c80550806342c60b805d0c72113207cc031065a0cc419987131b66100c68540f789ee0332078c19b1cdd034e7c280a6819b032426c810103623412053ccef000e33a40538ce7019a16142528cf4819b339c64e84a519ea06c40c48cf2817f158c04840bd9a1e033466340a79cae001a049c391072e310202ccd310b0a342a02ac09300aa01646204093817a1d1c1c88c4080f301e4625407f994232ac65681b1193d01e612b8c4080ab3bf402a8c0c80eb057c0e186dd037100ae2a1844b022a01fa003c2530492001c02280f700f208bc015805f000e024c05380bf1982137466683f500ea099c12040bf8ade043c0d2827a814f02fc117805f012615bc61e8c351872079c07884dd07ea08d41118c3080f3001c01580f701fe01e407c8f8f03ea00c42e1805f07220f2c74b83ff01a6367c31b8d8703160b5c1b980a681f3170c02f8391079630f401881f508aa39dc1ff80d31b3e18dc6c3818b05ae1174053c6d70cb63d5203cc33500560d7407b821300be0e44003820d036a15bc1608093014e02fc07881f500f22afc1328cce817f15bc66880bf034a043a078c1b5189603c461c40f79d1e001a079cd97018d03c61c881f3021e069439d402b80a200ac003815d064a3e4412d856101e5001e1298007050502fe1238cd0800f001c124409b82da3c0a003c0070136017c00c8391193a16146f48cf507c206bc0078220813700ac681800709da3ecc02b80199c4e3dfa003c2830492006404f805f07220d7419a80f7000e03c4109809b041a03e40f980bf0fc60ddc6fe8143182e30645fd8403054903e61ae8c39199e07d407c81231bfa0ddc60340f182560e4419a80f1036e046c36b83ff05fa0cea003c0f70242026c00380db038d001e1c881070dd63e04223805f0212387400382610472333c0c78c4a8243017c1c88177036e041c79a8fd3050e0ffc6ce8108820f1b5c090800901b6041c6c341218dfe1b5c13f80370482361c201823881ef0e44660803701ee30f404d81208213334463f803700460902078c12b02ee046c0e7854e800f100c3ab823307a21bf437f8d910dd6001a055c4dd015503660418f04817b00c41cb8746813f00ac01c8d0280ef003436e84031e9a0cac734402b8072339a00cc01919ba33bc688825f17a20d34145805f0056037c653402b97a200ac1a6805f199601dc06d8c79013e34a4791825d04f9027e1a68de709ba1b74693868f033a09742a18c470e6609846958d85024e002a03bc71f037e0ffc2018c471c9209cc69440198492006405e814b00be027c1c88077179a2efc7d884ac80ef017c1c88077069a3d2c07886d706de0ddc34d86eb1f02110c0ee8ca1181e03640848c7283bb110c12780dd01b6137422381dd1959052e04f805f072233a464e8405095a3d046cf8637002a031c36b844306de1a6c084cebd0a121c7205ec0bd003204240a5823f179a2ecc5e1824504820a0400a42459786036c140824484830e440b1423f8212052c02f8391069a3d2c07886d706ee193c34d86eb0482303c11f8c4284830e447a586d70dd63e04221805f02960d34078837700ee036c26e8447048a07746688d2f033a31320eec7331ce63052084c391021206dc36b86891b0e3d2c1ff8bc31d2a39220dbc69b0dd63e042218e5d05320ac40b481f3198e111c668416380be3a8c194845e817b006405e8bc68243330413c826d054902f666080bd19d503de6608ce901ee3cd40e48cf50532042e22383ec81ef017c1c8827904da07746cf40ab999e090469640198072339c6808bcb005600641a68163188201a40558c9f01ba1014126843f01be0f841f286d900ae31c43318c0d02c203dc090810b02da0a320b1c39700b63b3c0db86d701b61a6c63884ef050a07aa055c03919ce2f2c1a6802b1a02058c19f827509ba036c6848c7104ba150c0c3873304c202aa13ac06902ee2f2c1a6801900560a320b1c3ff080639246858cc504c209d40f98e53071e058a146c33f0e3e1b6402b8dad181a0f441ea83e508863efc638428b866a019a143c0db1dbd0a1614c8136820b100c39d40ab8db21b74393868f0156331c6688105199d0a060ce852884ff31a466783e50a8d09e66608cf503e609b439d8cf284db33a42018cf2823f047c1dc410f87223e043748d8907da043c05542679cf63262132c52b1c8e047e1e28abc813709cc0e48f350532026c1f6811f088e31320e3cc69038e31f212bc1b11899093e06d80dd18c9091e13d8c4c813730e404d8cd0847f018c11f4245976a31a405e8c74838f100c0d881c70e9e31fa04dc447013508be0188035186906d601880371871052e018802b1765050e60681b1182d041620183a4815707cc6c2409f805600d45df40719b62151a033c06700db041467c406780e20144185822f0646019c036809f0e1e311204fc3230e1e06d2036c06d19d63e440ce8137055a05fa036c4d109a633c40ce8137055a334a033c133049e100c12d803709f6019c0368c4518ea33ac04f80db07ca008c7c88c111cd2158c02b809102fd01b60338133049e100c12d803709f6134426981b519e231b4036809f0ac6036c76682251816076c1dd80570295) (ReplayFast.packedGroup 6 0xdbc1a78d9880372f1c22380d7069e33aa009c1b3000e33947478ce900da339c009808104e6072414c8c0b00ae00dc1cd812b18da089406d801b02ce364401e40819816015c64e808919ea08a4040822502f6110c158829c810315cc0b781ed1bc6080c23b85530101022620280dd1816015c223838b03c605ec37f807d044a1a6c0dd8299026e0602041ce8d19e9004e5e380c7181606cc0038ce519ce004c64e8187035d004e02b8569006e037420284ff0026010c38282610716090c67a8299037a065c0b3408189f21834067407f82e20502020c08903e201040fe406589ea0192036c35d00cd001e0038ce480d70e440f9805f00d61a6437480c11ede0d8a031c06301860e7c0bc406b9b12364401b833d026a3caa02ecd6102e200dc0c8405989c609c430c85a4809f013c27180af0c1a119c09f805907f1016e06d837707ca00c60b58030809f0c9405e404d85520292014ce5d00d205dc041816508b21234150804e802700a4009403d83de146a018c4471b4900ae0158152805f01847ba401f811e007a008c55d03950036125804d05060c2c008806d006202440068de301f9003607e8031007a158c01780ad001a01aa017c02f00ba02b4006807f18f2111c06d808104761c0201ec0fd0062158c01e800d18f2337406d823b00b600bc31f8124807b0674124403181fa139419081a904b500460268283061603f404f80a10022129401880db007a034436c87270806002427c8e590886075201ecce1033a31f2018c00909f20e4c01880990806034401e86d908861c9c0ea409999e6338404c819d0471004607e809f0142002407e860d0022110c2c4825a8023183427184f900ba0e4c1ae833506ce396437483ff1b120042050c0c90ac6036406680db01d20e4c050844703863382066c563019903662b181db001103262ae80c9019a036c06c80e999c6067463f40d98aba0e4c22381c3049103360668ce319ea067463f8023013103361c98447019a070c66940d3888e070a064c0c90011033602e839301e103262b481da817b159c6e7404d809a01b405e856f001203240ed8cd2819315bc00481db02fd02f6026806d009a019c1858075872615bc03a40ad8ac609741fd40ab880e037427f80e90c7501ce0398cba80e3100c01c4001800a00040388f4c814f110c73940a581ba070204cc3930062058a049c4d517f20d346ab4091801a09440404025804a00746024035803a00d2047c025003a30a2041c177029d02060068cee80ff0034695403580ae36ec01a40798b0a308a039ccb1196a06c465c4053888e05ea028c0fb08ce03d2027c48f01c101260618f4680731354040403580ae393a019c0dd006a10146d7400d801a0114006804d0a4e00240198c3f198607dc01c856f00920abc67b826100ba0e546d481ab0d1a05b437682b71e5100e6006804d0a4e00240198c3f0ade3354661820d02be14ac089872b007201342938009187e07d467f8cf704260e5421b85330886391c08f40339d1e0032016c16d1d89003600684a50a4e013a006c02d0a4e02f4006402d849200b4293800d00720c2c02880331f1e00bc0398053030900ce0168527001a00e41858051187a00bc039805304d100b6185852700f2003401c805100be15b4190802d00fe023c1278d9704d205c40198ca280ff149c03c8321001a0c2c01c8051005a07cc02f8d9704d2346c04c81a7194500b60168d9704d101ce02f856d0b860e5470e826100e605c2029c39500be07cc2b681250386194c22180a502da0ac40ab4049855a08140248dbc809f003403c8221009e0c840d680fc809f13042618090801b0a0c03f800d009e31ac6718c3b197e036c223805d072a00bc10b8e50809f017c029808318fe30c4223804e8107017c06d8083088e092c1ca802f038a070c72885690471020e0f9805f189a33d41ca802f0046117c0b3812903b23d5c1b88377056a1ca4269821f0125014e6688c69010630e406d821c809f0e540e281c30ad231f2006c24900fe083403c80a7061600346388c41009e339c06d802f00b605c42b181ea801b014c00684ed0449014e7708c6c801b036c006803300a602ac2b480ad044502ae6258cf300b602aa006c0db00f200342b4808f186a00bc02d8170801b036c056800d005e092a056c05b049500360f9807902e200340b384c30ac61c141a182a307a6172c0ba8ac0814f31fc6868c4d19a233d406d8149005e016c0b885631f19014e20381448093089c1088ef30092014a049c3950a0e14c40ef86a30aa1020e63483e5198101fe05d8079801201b2037c1191c8501ae683850301210156186805480b310e42d14009800e37440048251014d002600480d280ab0c6413580d88013029c00380f900aa03741568009049e04dc0f44009855a129406d80090392016426e80cd09ee024475a856303de34b40828d2e80b30ab4037838f0722024c63881771c86104404381fe80ab001c252805501f2029c00380590ad2001c0d98091055e13dc130806b00f2040c2c28cd680f332b46868d25080a3d0433286d702da1bac794844306c101ae19a84d90159016603f803500b213740358391036203fc27b80c880d734242b180f70121015607c80a7000e0624252806b00f2015415681e5019901ae03584a5055a05dc72e814f08da137422c848f0106)) (q (ReplayFast.packedGroup 6 0x54033856300120034000854304ba00142f5801701cd00160048001000a150c13081370532001c0f7805f001a003c2698f87029a3474713800b1c823dfa007c05f0a9200647c34005807e00aa000c05f0ac600242788037000a003c2f583e1009e01140008021041100060118239065a0004639400580be00dc00d84d3000a007c68780219dc2053406d8076803f134c02f8d0f003e134c770805b1a39007e713800909a60034608801f1efd0016002802306660cc4639803118fd007e2b182730392061c0aa802e80373a3c00640178ae605bc1148110802b3e5400140119f12000a003cd8f02d1000e0038003012e003426a80150022352406d8c8b033a06ba008c0650415000e003800303060032001c00d012e07440018075009602340088d4d01b632440ce80ee802301d41c984d5002e067400885690436002c10c401789aa012c0468075072600442b485630436002c06d84df192d004603a80111a910056025808c80230e4c06940079d1e001c00881cc8027036c64540119f52060c00981d30022000c09880150ac6060200ac07109aa111c01b805f028e00e4005838f0302322c02a8543021a39840588e428027017c0e98003002210740098073002a006c013806b1abe098c0194015800600b400a4013823a017c00180170026365c00f8813088e359c65d82630066006a00fc20100c61162009c05f0006004c118801b806e12b427f817b071e19846c4844700d207846b340138006007c00e80250026309a00bc05f0006005c0ac801582f6005422382631acd005e001801701d608dc5f78193009900460c181d300360044010802900d60502014c1c90532000c0fd83ed088e061c077402180c2017c2b480370042090c1308029018601ac65a8033007500a62b4803d02b10086001806100be00dc14c8029007a030c03580351ac200842238c8d02c2022a01ec003005a017c06e817b088e0172016c01701d608dc2c28bea802300dc008827303920e6c14c802d006e061c02040118ad2004414c824304c200f4602813b196900f62b48003006e017c01380dd00fd00460018027006e0044014ccb5021632ea013c01f003a01e4012401b8ad2074c271802700523c8c13981c9057e0e6c148801b005f018401e402980c2017c2b48037005237d4121826104e2135401780c3006632cc01dc0dd080a12b404d8f78806700dc001819503260fac6d581ef0d1a02dc36d86ed071e3d047c08447197500be1218261051200dc001802f002a07a45e081370342319c06d8eda805f08b4075823704b21014223811703da00cc1c780c5040602e2014c05f006e0a64014802f02b200d606e84ad1e86059a017c02102b2030c02f8003080a00d4648802f01dd00d614c806100be111c08b808b071e04f405a402982b6056402f8053005100be14c80030a8609846ab81a31ea205cc344838f0d363a0c05b4029800608dc04980de804f00dc013827303920e6c14c8029005b04ac26a8c211916036c01a40299e4615a4139839b0522138c00dc01b0a920602013c05f0ad200dc01382990486098426a8cb301ba1014014817b005a3de2014c225003a04dc0fc4027800600dc118820f0021005601b80dd080a13fc0bd8043088e2fc2008c05f01ba05ec01a84471851001e7478011005201b46748ce519e606cc003852719ce017c00a8cf5031a33d42b6806119d233946798403012a107464e8263004e2f1c6cb87f301520ac4784819f04ee01240b080d4804f098c06e8403004e010c63686fd014e0f5200acce700be100c01b800b071e00bc64e80150186398200ac44700be00ec00a8e1701b605dc04e8c6c802b017c00280f3002a078c265824306de09bc75e84ab1c8500ee223805f00c20a6401d8e1701b605dc73082a7053e31b40628d9702c207b40a8825500aa014201dc44700be0014079838b03c6131437f869b0e923b1c1df8cec805f111c026807b01ae067c1a4803b1f7a2f1a014c0111d1e01b46748ce50366001c02c80290562011c0d3402999ce302c02b8ce919ca33cc201803719ea111c005838f00de00bc03e8e1701b600a4636407d80520892017c44700ae0a640178e1701b631b40bb8e611c860a7c2a7826b016100be02b8005071600bc0f1406f99d233946798ce719ea002c1c784470806031c70b80db18da01a40bb80e100520a9c730806f010e032c25d81ed083204b408d405999ce302c02b8cf3006e3274131801319ea15b427c82b101560894023c137047900be03e8e7c80270374223804d014a01ec06b819f0dfa031c1a486611d36038a008ce8f0366001c009813300c206cc0038ce919ca339c0088f2304e6072415f802f007b030c023839b025e00f2023c20705ca02ca01ec1ed040638aa017cce71e6a072414c8f23057e09cc03081b3000e138c2b48cf50736111c148801b0a9203b404580c500b207b200dc1391dae10342d3401180be15a46748c9d080a006c0178cf5035e011c11480c300223d1c0cf81bd0dd20ac40518203033100be06180dd00be018408b81e3071e0dbc05b80b5005e397c103813d0955006e20280dd00be15a401b8bc70036020467a8229007a13fc02181bd04c2065c0be824281032f1c22380d7010a33aa00dc01b010500f630684f9178e018427180150ae605bc0f6820308ee153479d838f19d6) (ReplayFast.packedGroup 2 0x1ca0004001822109ee02fc0c04003842a0922000c00309c2000438c80050006002426f8007003a13540c08c53033a004c046400797fa012c003400981760002003cbfd184a02340ce80db1805001600081d70007000405d800c8003000c27080031f56000c27080030022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18643 : (runProg 6 (evenMask 217) (s18643,get4 s18643 0) p18643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h50 h66 h67 h73 h77 h82 h83 h89 h98 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s18643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1178,Z5326,Z1178,Z1178⟩,⟨Z2201,(R Z6903 u82 82),Z2201,Z2201⟩,Z3222⟩,⟨⟨Z275,Z4806,Z275,Z275⟩,⟨(R u32 Z1424 32),Z5467,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2405 48),(R (R Z7217 u83 83) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3464⟩,⟨⟨Z519,Z4946,Z519,Z519⟩,⟨(R u32 Z1637 32),Z5671,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2725 113),(R Z7539 u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5102,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1950,(R (R Z6547 u98 98) u116 116),Z1950,Z1950⟩,⟨(R Z2993 u114 114),(R Z7837 u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1215 32),Z5353,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2241,(R (R Z6995 u98 98) u116 116),Z2241,Z2241⟩,Z3261⟩,⟨⟨Z320,Z4833,Z320,Z320⟩,⟨(R u89 Z1499 89),Z5511,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2456 48),(R Z7313 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3527⟩,⟨⟨Z565,Z4971,Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5975 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2782 u114 114),(R Z7558 u82 82),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3820⟩,⟨⟨Z992,Z5144,Z992,Z992⟩,⟨Z2024,Z6641,Z2024,Z2024⟩,Z3044,Z4176⟩⟩,⟨⟨⟨Z160,Z4760,Z160,Z160⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5396,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2287 112),(R Z7087 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3327⟩,⟨⟨Z379,Z4897,Z379,Z379⟩,⟨(R u96 Z1548 96),Z5571,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2511 113),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩,⟨⟨(R u77 Z652 77),Z5015,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6205,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2823,(R Z7675 u116 116),Z2823,Z2823⟩,Z3860⟩,⟨⟨Z1076,Z5209,Z1076,Z1076⟩,⟨(R u112 Z2070 112),(R Z6769 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3104 u116 116),Z4268⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4782,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5435,Z1360,Z1360⟩,⟨(R u48 Z2359 48),(R Z7160 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3424⟩,⟨⟨Z469,Z4927,Z469,Z469⟩,⟨(R u96 Z1599 96),Z5618,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7510 u82 82),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3654⟩,⟨⟨(R u77 Z702 77),Z5075,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6381 u82 82),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2927 113),(R Z7765 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3976⟩,⟨⟨Z1124,Z5238,Z1124,Z1124⟩,⟨Z2136,(R Z6819 u98 98),Z2136,Z2136⟩,Z3157,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4600,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1195 u83 83),Z5331,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2209,(R Z6947 u82 82),Z2209,Z2209⟩,Z3235⟩,⟨⟨Z293,Z4813,Z293,Z293⟩,⟨(R u96 Z1440 96),Z5475,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2409 48),(R Z7250 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3501⟩,⟨⟨Z533,Z4954,Z533,Z533⟩,⟨(R u32 Z1642 32),Z5754,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 Z2747 50),(R Z7543 u82 82),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5109,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1973 u98 98),(R Z6555 u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R Z2998 u114 114),Z4092⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4742,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1232 96),Z5373,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2249 48),(R Z7000 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z329,Z4842,Z329,Z329⟩,⟨(R u89 Z1505 89),Z5520,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2464 48),(R Z7317 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3533⟩,⟨⟨Z591,Z4981,Z591,Z591⟩,⟨(R u50 Z1724 50),Z6029,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2795,(R Z7562 u82 82),Z2795,Z2795⟩,Z3824⟩,⟨⟨Z1010,Z5159,Z1010,Z1010⟩,⟨(R u48 Z2032 48),Z6714,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3051,Z4196⟩⟩,⟨⟨⟨Z187,Z4764,Z187,Z187⟩,⟨Z1324,Z5407,Z1324,Z1324⟩,⟨(R Z2318 u13 13),(R Z7092 u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3335⟩,⟨⟨Z386,Z4907,Z386,Z386⟩,⟨(R u96 Z1558 96),Z5592,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2516 113),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨(R u77 Z659 77),Z5058,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1818,Z6257,Z1818,Z1818⟩,⟨Z2837,(R (R Z7748 u98 98) u116 116),Z2837,Z2837⟩,Z3869⟩,⟨⟨(R Z1094 u81 81),Z5214,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u112 Z2076 112),(R Z6797 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z4288⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4789,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1385,Z5442,Z1385,Z1385⟩,⟨(R u112 Z2376 112),(R (R Z7202 u82 82) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨Z478,Z4933,Z478,Z478⟩,⟨(R u96 Z1603 96),Z5625,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 Z2644 50),(R (R Z7524 u82 82) u98 98),(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z3663⟩,⟨⟨(R u77 Z707 77),Z5082,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1920,(R Z6413 u83 83),Z1920,Z1920⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7770 u116 116),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3992⟩,⟨⟨Z1141,Z5258,Z1141,Z1141⟩,⟨Z2153,(R (R Z6842 u98 98) u116 116),Z2153,Z2153⟩,Z3184,Z4432⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4672,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1199 u83 83),Z5339,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2229,(R (R Z6953 u82 82) u116 116),Z2229,Z2229⟩,Z3250⟩,⟨⟨(R Z298 u66 66),Z4819,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1451 96),Z5481,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2430 112),(R Z7256 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3510⟩,⟨⟨Z538,Z4959,Z538,Z538⟩,⟨(R u96 Z1647 96),Z5773,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2754,(R Z7548 u82 82),Z2754,Z2754⟩,Z3756⟩,⟨⟨(R u50 Z896 50),Z5118,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1989,Z6573,Z1989,Z1989⟩,(R (R Z3025 u51 51) u57 57),Z4128⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4751,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),Z5381,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2269 112),(R Z7039 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z336,Z4860,Z336,Z336⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5542,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2472 112),(R Z7354 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩,⟨⟨Z605,Z4990,Z605,Z605⟩,⟨(R u50 Z1731 50),Z6065,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7566 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3829⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5173,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u48 Z2041 48),(R Z6725 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3078,Z4216⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4770,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1330 u25 25),Z5421,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u77 Z2337 77),(R Z7112 u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3386⟩,⟨⟨Z398,Z4913,Z398,Z398⟩,⟨Z1572,Z5600,Z1572,Z1572⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7500 u82 82) u83 83),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3619⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5064,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1834,(R (R Z6362 u82 82) u98 98),Z1834,Z1834⟩,⟨Z2866,(R (R Z7755 u98 98) u116 116),Z2866,Z2866⟩,Z3876⟩,⟨⟨Z1102,Z5218,Z1102,Z1102⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6802 u82 82),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3135,Z4332⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4793,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u89 Z1399 89),Z5448,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2386 112),(R Z7207 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨Z501,Z4937,Z501,Z501⟩,⟨(R u96 Z1607 96),Z5632,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2708 113),(R (R Z7528 u82 82) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3672⟩,⟨⟨(R Z747 u13 13),Z5092,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1925,(R Z6453 u98 98),Z1925,Z1925⟩,⟨Z2946,(R Z7784 u116 116),Z2946,Z2946⟩,Z4016⟩,⟨⟨Z1160,Z5313,Z1160,Z1160⟩,⟨Z2166,(R Z6847 u98 98),Z2166,Z2166⟩,Z3193,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4734,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z5344,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2236,(R Z6958 u82 82),Z2236,Z2236⟩,Z3255⟩,⟨⟨Z310,Z4829,Z310,Z310⟩,⟨Z1466,Z5489,Z1466,Z1466⟩,⟨(R u112 Z2434 112),(R (R Z7307 u82 82) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3519⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4967,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1652 96),Z5822,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2775,(R (R Z7554 u82 82) u116 116),Z2775,Z2775⟩,Z3761⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5126,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1998,Z6597,Z1998,Z1998⟩,Z3033,Z4160⟩⟩,⟨⟨⟨Z141,Z4755,Z141,Z141⟩,⟨(R u89 Z1281 89),Z5385,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2280 112),(R (R Z7082 u82 82) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3321⟩,⟨⟨(R Z351 u67 67),Z4871,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1531 32),Z5552,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2478 112),(R Z7360 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3578⟩,⟨⟨Z617,Z5001,Z617,Z617⟩,⟨Z1774,Z6133,Z1774,Z1774⟩,⟨Z2818,(R Z7647 u98 98),Z2818,Z2818⟩,Z3852⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5199,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R Z6754 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3094,Z4252⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4777,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 Z1339 89),Z5430,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2342,(R Z7146 u116 116),Z2342,Z2342⟩,Z3394⟩,⟨⟨(R u1 Z408 1),Z4922,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1577 32),Z5610,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7506 u82 82) u116 116),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3647⟩,⟨⟨Z688,Z5069,Z688,Z688⟩,⟨Z1851,(R Z6373 u82 82),Z1851,Z1851⟩,⟨(R Z2891 u116 116),(R Z7760 u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3883⟩,⟨⟨Z1114,Z5226,Z1114,Z1114⟩,⟨(R Z2131 u73 73),(R (R Z6808 u83 83) u98 98),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3153,Z4352⟩⟩,⟨⟨⟨Z262,Z4801,Z262,Z262⟩,⟨Z1413,Z5457,Z1413,Z1413⟩,⟨(R u112 Z2390 112),(R Z7211 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3455⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4942,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1629 32),Z5642,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2718 113),(R (R Z7533 u82 82) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3684⟩,⟨⟨(R u77 Z765 77),Z5096,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1934,(R Z6537 u98 98),Z1934,Z1934⟩,⟨Z2984,(R Z7806 u116 116),Z2984,Z2984⟩,Z4052⟩,⟨⟨Z1169,Z5318,Z1169,Z1169⟩,⟨(R Z2184 u98 98),(R Z6873 u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3207,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1184,Z5327,Z1184,Z1184⟩,⟨Z2203,(R Z6907 u98 98),Z2203,Z2203⟩,Z3226⟩,⟨⟨Z276,Z4807,Z276,Z276⟩,⟨(R u32 Z1425 32),Z5472,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2406 48),(R Z7228 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3465⟩,⟨⟨Z522,Z4951,Z522,Z522⟩,⟨(R u32 Z1638 32),Z5673,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2726 113),(R (R Z7540 u82 82) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3704⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5105,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1960,(R (R Z6548 u98 98) u116 116),Z1960,Z1960⟩,⟨(R Z2994 u114 114),(R Z7840 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1218 32),Z5354,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2242,(R Z6997 u98 98),Z2242,Z2242⟩,Z3262⟩,⟨⟨Z321,Z4837,Z321,Z321⟩,⟨Z1501,Z5512,Z1501,Z1501⟩,⟨(R u48 Z2458 48),(R (R Z7314 u82 82) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩,⟨⟨Z567,Z4972,Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5977 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2785 u114 114),(R Z7559 u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3821⟩,⟨⟨Z993,Z5150,Z993,Z993⟩,⟨Z2025,Z6649,Z2025,Z2025⟩,Z3046,Z4184⟩⟩,⟨⟨⟨Z161,Z4761,Z161,Z161⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5397,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2295,(R Z7088 u82 82),Z2295,Z2295⟩,Z3328⟩,⟨⟨Z380,Z4904,Z380,Z380⟩,⟨(R u96 Z1549 96),Z5588,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2512 113),(R (R Z7492 u82 82) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩,⟨⟨(R u77 Z653 77),Z5020,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R Z1813 u67 67),Z6221,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2827,(R Z7676 u116 116),Z2827,Z2827⟩,Z3861⟩,⟨⟨(R Z1089 u81 81),Z5211,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u112 Z2071 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z4276⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4784,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨(R u48 Z2361 48),(R Z7161 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3427⟩,⟨⟨Z471,Z4928,Z471,Z471⟩,⟨(R u96 Z1600 96),Z5619,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2612 113),(R Z7511 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3656⟩,⟨⟨(R u77 Z703 77),Z5079,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6397 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7766 u98 98),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3980⟩,⟨⟨Z1129,Z5239,Z1129,Z1129⟩,⟨Z2144,(R Z6823 u116 116),Z2144,Z2144⟩,Z3158,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4604,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1196 u83 83),Z5332,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2217,(R (R Z6949 u82 82) u98 98),Z2217,Z2217⟩,Z3236⟩,⟨⟨(R Z294 u66 66),Z4814,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1444 96),Z5476,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2411 48),(R (R Z7251 u98 98) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3503⟩,⟨⟨Z534,Z4956,Z534,Z534⟩,⟨(R u96 Z1643 96),Z5760,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2748,(R Z7544 u82 82),Z2748,Z2748⟩,Z3733⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5111,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1975 u98 98),(R Z6557 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2999,Z4096⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4744,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1235 96),Z5374,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2253 48),Z7009,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z330,Z4848,Z330,Z330⟩,⟨(R u77 Z1508 77),Z5522,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2467 48),(R Z7318 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3536⟩,⟨⟨Z593,Z4982,Z593,Z593⟩,⟨(R u50 Z1726 50),(R Z6045 u82 82),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2796,(R Z7563 u82 82),Z2796,Z2796⟩,Z3825⟩,⟨⟨Z1014,Z5160,Z1014,Z1014⟩,⟨(R u48 Z2035 48),(R Z6717 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3054,Z4200⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4767,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1325,Z5411,Z1325,Z1325⟩,⟨Z2327,(R Z7093 u82 82),Z2327,Z2327⟩,Z3337⟩,⟨⟨Z389,Z4910,Z389,Z389⟩,⟨(R u96 Z1559 96),Z5597,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2518 113),(R (R Z7497 u82 82) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3616⟩,⟨⟨(R u77 Z660 77),Z5059,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1821,(R (R Z6349 u82 82) u83 83),Z1821,Z1821⟩,⟨Z2838,(R Z7751 u98 98),Z2838,Z2838⟩,Z3873⟩,⟨⟨Z1095,Z5215,Z1095,Z1095⟩,⟨Z2083,(R Z6798 u82 82),Z2083,Z2083⟩,Z3121,Z4312⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4790,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1389 89),Z5444,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2377 112),(R Z7203 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨Z479,Z4934,Z479,Z479⟩,⟨(R u96 Z1604 96),Z5626,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2646,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2646,Z2646⟩,Z3665⟩,⟨⟨Z723,Z5083,Z723,Z723⟩,⟨Z1922,(R (R Z6425 u83 83) u116 116),Z1922,Z1922⟩,⟨(R u113 Z2936 113),(R Z7776 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3996⟩,⟨⟨(R Z1142 u82 82),Z5259,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z2156,(R Z6844 u98 98),Z2156,Z2156⟩,Z3189,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1200 u83 83),Z5340,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2230,(R Z6954 u82 82),Z2230,Z2230⟩,Z3251⟩,⟨⟨(R Z299 u66 66),Z4825,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z5483,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2431 112),(R Z7259 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3512⟩,⟨⟨Z544,Z4960,Z544,Z544⟩,⟨(R u96 Z1648 96),Z5778,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2762,(R Z7549 u82 82),Z2762,Z2762⟩,Z3758⟩,⟨⟨(R u50 Z899 50),Z5119,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1990,(R Z6577 u116 116),Z1990,Z1990⟩,Z3029,Z4132⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4752,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1242 96),Z5382,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2274 112),(R Z7047 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z347 u67 67),Z4861,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1520 32),Z5543,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2473 112),(R (R Z7356 u98 98) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3569⟩,⟨⟨Z612,Z4992,Z612,Z612⟩,⟨(R u50 Z1732 50),Z6073,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7591 u83 83) u98 98) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3830⟩,⟨⟨Z1042,Z5186,Z1042,Z1042⟩,⟨(R u48 Z2045 48),(R Z6734 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3081,Z4220⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4771,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1333,Z5422,Z1333,Z1333⟩,⟨(R u77 Z2339 77),(R (R Z7131 u98 98) u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3388⟩,⟨⟨Z403,Z4915,Z403,Z403⟩,⟨(R u32 Z1574 32),Z5601,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R (R Z7502 u82 82) u98 98),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,Z3620⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5065,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1840,(R (R Z6363 u82 82) u98 98),Z1840,Z1840⟩,⟨Z2870,(R (R Z7756 u98 98) u116 116),Z2870,Z2870⟩,Z3879⟩,⟨⟨Z1103,Z5220,Z1103,Z1103⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6803 u82 82),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3141,Z4336⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4798,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1402 89),Z5453,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2387 112),(R Z7208 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3451⟩,⟨⟨Z504,Z4938,Z504,Z504⟩,⟨(R u96 Z1608 96),Z5633,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2712 113),(R (R Z7529 u82 82) u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩,⟨⟨(R Z748 u13 13),Z5093,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1929,(R Z6469 u116 116),Z1929,Z1929⟩,⟨Z2959,(R Z7797 u116 116),Z2959,Z2959⟩,Z4020⟩,⟨⟨Z1161,Z5314,Z1161,Z1161⟩,⟨Z2169,Z6851,Z2169,Z2169⟩,Z3201,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1209 32),Z5345,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2237,Z6974,Z2237,Z2237⟩,Z3258⟩,⟨⟨Z314,Z4830,Z314,Z314⟩,⟨(R (R Z1489 u13 13) u25 25),Z5493,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2435 112),(R Z7308 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3521⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4968,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1654 96),Z5831,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2776,(R (R Z7555 u82 82) u116 116),Z2776,Z2776⟩,Z3762⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5138,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2002,Z6601,Z2002,Z2002⟩,Z3034,Z4164⟩⟩,⟨⟨⟨Z157,Z4757,Z157,Z157⟩,⟨(R u89 Z1284 89),Z5389,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2281 112),(R Z7083 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3323⟩,⟨⟨(R Z352 u67 67),Z4875,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1532 32),Z5558,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2481 112),(R Z7361 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3589⟩,⟨⟨(R u77 Z646 77),Z5012,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6145 u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2819,(R Z7661 u116 116),Z2819,Z2819⟩,Z3854⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5203,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2061 112),Z6755,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3099 u116 116),Z4256⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4778,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u89 Z1340 89),Z5431,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2349 48),(R Z7152 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3395⟩,⟨⟨(R u1 Z415 1),Z4923,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1579 32),Z5611,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7507 u82 82),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3649⟩,⟨⟨(R Z694 u13 13),Z5070,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6377 u82 82) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2892 u116 116),(R Z7761 u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3884⟩,⟨⟨Z1117,Z5228,Z1117,Z1117⟩,⟨(R Z2133 u73 73),(R Z6809 u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3154,Z4368⟩⟩,⟨⟨⟨Z263,Z4803,Z263,Z263⟩,⟨(R u32 Z1414 32),Z5464,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2401,(R Z7212 u82 82),Z2401,Z2401⟩,Z3456⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4943,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1630 32),Z5646,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2719 113),(R Z7534 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩,⟨⟨Z775,Z5097,Z775,Z775⟩,⟨Z1937,(R Z6541 u98 98),Z1937,Z1937⟩,⟨Z2985,(R Z7818 u116 116),Z2985,Z2985⟩,Z4056⟩,⟨⟨Z1172,Z5319,Z1172,Z1172⟩,⟨(R Z2186 u98 98),(R Z6887 u82 82),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3208,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4588,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1188,Z5328,Z1188,Z1188⟩,⟨Z2204,(R Z6922 u98 98),Z2204,Z2204⟩,Z3232⟩,⟨⟨Z287,Z4808,Z287,Z287⟩,⟨(R u32 Z1426 32),Z5473,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2407 48),(R Z7232 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3467⟩,⟨⟨Z525,Z4952,Z525,Z525⟩,⟨(R u32 Z1639 32),Z5679,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2734,(R Z7541 u82 82),Z2734,Z2734⟩,Z3706⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5106,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1971 u98 98),(R Z6549 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z2996 u114 114),Z4084⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4740,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),Z5356,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2243 48),(R Z6998 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z326,Z4839,Z326,Z326⟩,⟨(R u77 Z1502 77),Z5513,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2460 48),(R Z7315 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3530⟩,⟨⟨Z588,Z4978,Z588,Z588⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5991 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2786 u114 114),(R Z7560 u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3822⟩,⟨⟨Z999,Z5157,Z999,Z999⟩,⟨Z2026,Z6685,Z2026,Z2026⟩,Z3047,Z4188⟩⟩,⟨⟨⟨Z184,Z4762,Z184,Z184⟩,⟨Z1321,Z5398,Z1321,Z1321⟩,⟨Z2306,(R (R Z7089 u82 82) u116 116),Z2306,Z2306⟩,Z3331⟩,⟨⟨Z382,Z4905,Z382,Z382⟩,⟨(R u96 Z1556 96),Z5589,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2513 113),(R (R Z7493 u82 82) u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨(R u77 Z654 77),Z5028,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1815 u67 67),(R Z6237 u82 82),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2834,(R (R Z7735 u98 98) u116 116),Z2834,Z2834⟩,Z3862⟩,⟨⟨(R Z1091 u81 81),Z5212,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u112 Z2073 112),(R Z6794 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z4280⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4785,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1382 u25 25),Z5437,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2363 48),(R Z7174 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3430⟩,⟨⟨Z472,Z4929,Z472,Z472⟩,⟨(R u96 Z1601 96),Z5620,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2613 113),(R (R Z7522 u82 82) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3658⟩,⟨⟨(R u77 Z704 77),Z5080,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6409 u83 83) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2930 113),(R Z7767 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3984⟩,⟨⟨Z1131,Z5240,Z1131,Z1131⟩,⟨Z2145,(R Z6839 u98 98),Z2145,Z2145⟩,Z3181,Z4396⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4620,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1197 u83 83),Z5333,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2225,(R Z6951 u82 82),Z2225,Z2225⟩,Z3248⟩,⟨⟨(R Z295 u66 66),Z4816,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1445 96),Z5477,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2428 112),(R Z7253 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩,⟨⟨Z536,Z4957,Z536,Z536⟩,⟨(R u96 Z1644 96),Z5767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2749,(R Z7545 u82 82),Z2749,Z2749⟩,Z3739⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5114,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1976 u98 98),(R Z6561 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3018,Z4120⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4745,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),Z5375,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2255 48),(R Z7010 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z334,Z4852,Z334,Z334⟩,⟨(R u89 (R u77 Z1509 77) 89),Z5523,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u48 Z2469 48),(R Z7319 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3543⟩,⟨⟨Z594,Z4983,Z594,Z594⟩,⟨(R u50 Z1728 50),(R Z6061 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2797,(R Z7564 u82 82),Z2797,Z2797⟩,Z3827⟩,⟨⟨Z1015,Z5164,Z1015,Z1015⟩,⟨(R u48 Z2038 48),(R Z6718 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3075,Z4204⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4768,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1328 u25 25),Z5418,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u77 Z2328 77),(R Z7094 u82 82),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3339⟩,⟨⟨Z391,Z4911,Z391,Z391⟩,⟨(R u96 Z1560 96),Z5598,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R Z7498 u82 82) u83 83),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3617⟩,⟨⟨(R u77 Z664 77),Z5060,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1822,(R (R Z6351 u82 82) u83 83),Z1822,Z1822⟩,⟨Z2839,(R Z7753 u98 98),Z2839,Z2839⟩,Z3874⟩,⟨⟨Z1100,Z5216,Z1100,Z1100⟩,⟨Z2084,(R Z6799 u82 82),Z2084,Z2084⟩,(R (R Z3130 u53 53) u57 57),Z4320⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4791,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1390 89),Z5445,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2378 112),(R (R Z7205 u82 82) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3436⟩,⟨⟨Z497,Z4935,Z497,Z497⟩,⟨(R u96 Z1605 96),Z5627,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2647,(R (R Z7526 u82 82) u98 98),Z2647,Z2647⟩,Z3668⟩,⟨⟨Z724,Z5088,Z724,Z724⟩,⟨Z1923,(R Z6429 u83 83),Z1923,Z1923⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7782 u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4008⟩,⟨⟨(R Z1147 u82 82),Z5261,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2159,(R Z6845 u98 98),Z2159,Z2159⟩,Z3190,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,Z5342,Z1201,Z1201⟩,⟨Z2231,(R Z6956 u82 82),Z2231,Z2231⟩,Z3252⟩,⟨⟨Z300,Z4826,Z300,Z300⟩,⟨(R u96 Z1457 96),Z5487,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2432 112),(R Z7266 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3514⟩,⟨⟨Z548,Z4965,Z548,Z548⟩,⟨(R u96 Z1649 96),Z5797,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2768,(R (R Z7552 u82 82) u116 116),Z2768,Z2768⟩,Z3759⟩,⟨⟨(R u50 Z902 50),Z5120,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1993,Z6581,Z1993,Z1993⟩,Z3030,Z4140⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4753,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1245 96),Z5383,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2275 112),(R Z7054 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3319⟩,⟨⟨(R Z348 u67 67),Z4862,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1521 32),Z5544,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2474 112),(R Z7358 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3572⟩,⟨⟨Z614,Z4993,Z614,Z614⟩,⟨Z1765,(R Z6113 u82 82),Z1765,Z1765⟩,⟨Z2815,(R (R Z7619 u83 83) u116 116),Z2815,Z2815⟩,Z3831⟩,⟨⟨Z1044,Z5193,Z1044,Z1044⟩,⟨(R u48 Z2047 48),(R Z6750 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3082,Z4228⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1336 89),Z5423,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u77 Z2340 77),(R Z7134 u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3392⟩,⟨⟨Z404,Z4916,Z404,Z404⟩,⟨(R u32 Z1575 32),Z5608,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7503 u82 82),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3644⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5066,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1843,(R (R Z6364 u82 82) u98 98),Z1843,Z1843⟩,⟨(R Z2887 u116 116),(R (R Z7757 u98 98) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3880⟩,⟨⟨Z1105,Z5222,Z1105,Z1105⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6804 u82 82),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3146,Z4340⟩⟩,⟨⟨⟨Z247,Z4799,Z247,Z247⟩,⟨Z1405,Z5455,Z1405,Z1405⟩,⟨(R u112 Z2388 112),(R (R Z7209 u82 82) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3452⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4939,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1627 32),Z5637,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2713 113),(R (R Z7530 u82 82) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩,⟨⟨Z749,Z5094,Z749,Z749⟩,⟨Z1930,(R Z6533 u98 98),Z1930,Z1930⟩,⟨(R u50 Z2966 50),(R Z7803 u116 116),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4024⟩,⟨⟨Z1164,Z5315,Z1164,Z1164⟩,⟨Z2172,(R Z6869 u116 116),Z2172,Z2172⟩,Z3202,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4736,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z5346,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2239,(R Z6993 u98 98),Z2239,Z2239⟩,Z3259⟩,⟨⟨Z315,Z4831,Z315,Z315⟩,⟨(R Z1490 u13 13),Z5498,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2436 112),(R (R Z7310 u82 82) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3524⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4969,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1656 96),Z5846,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2780,(R (R Z7556 u82 82) u116 116),Z2780,Z2780⟩,Z3763⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5140,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2019,Z6603,Z2019,Z2019⟩,Z3035,Z4168⟩⟩,⟨⟨⟨Z158,Z4758,Z158,Z158⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5390,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2285 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3325⟩,⟨⟨Z377,Z4883,Z377,Z377⟩,⟨(R u32 Z1533 32),Z5564,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2483 112),(R Z7371 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3591⟩,⟨⟨(R u77 Z647 77),Z5013,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6149,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2820,(R Z7667 u116 116),Z2820,Z2820⟩,Z3855⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5206,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2064 112),(R Z6758 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3100 u116 116),Z4260⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4779,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 Z1343 89),Z5433,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u48 Z2350 48),(R Z7158 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3397⟩,⟨⟨(R u1 Z421 1),Z4924,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1581 32),Z5616,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7508 u82 82),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3651⟩,⟨⟨(R Z695 u13 13),Z5072,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1871,(R (R Z6378 u82 82) u116 116),Z1871,Z1871⟩,⟨(R u113 Z2921 113),(R Z7763 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3885⟩,⟨⟨Z1119,Z5236,Z1119,Z1119⟩,⟨(R Z2134 u73 73),(R (R Z6812 u83 83) u116 116),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3155,Z4380⟩⟩,⟨⟨⟨Z266,Z4804,Z266,Z266⟩,⟨(R u32 Z1418 32),Z5465,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2402 48),(R Z7213 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3460⟩,⟨⟨(R Z511 u66 66),Z4944,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1634 32),Z5663,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2720 113),(R Z7536 u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3699⟩,⟨⟨Z777,Z5098,Z777,Z777⟩,⟨Z1945,(R (R Z6545 u98 98) u116 116),Z1945,Z1945⟩,⟨Z2988,(R Z7820 u116 116),Z2988,Z2988⟩,Z4060⟩,⟨⟨Z1173,Z5320,Z1173,Z1173⟩,⟨(R Z2187 u98 98),(R Z6891 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3210,Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1194,Z5330,Z1194,Z1194⟩,⟨Z2205,(R (R Z6946 u82 82) u83 83),Z2205,Z2205⟩,Z3234⟩,⟨⟨Z288,Z4812,Z288,Z288⟩,⟨(R u32 Z1430 32),Z5474,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2408 48),(R Z7249 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩,⟨⟨Z531,Z4953,Z531,Z531⟩,⟨(R u32 Z1640 32),Z5692,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u50 Z2746 50),(R Z7542 u82 82),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5107,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1972 u98 98),(R Z6553 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2997 u114 114),Z4088⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4741,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2247 48),(R Z6999 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z328,Z4840,Z328,Z328⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5514,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u48 Z2463 48),(R Z7316 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3531⟩,⟨⟨Z590,Z4979,Z590,Z590⟩,⟨Z1723,(R Z6005 u116 116),Z1723,Z1723⟩,⟨Z2787,(R Z7561 u82 82),Z2787,Z2787⟩,Z3823⟩,⟨⟨Z1005,Z5158,Z1005,Z1005⟩,⟨Z2029,Z6697,Z2029,Z2029⟩,Z3049,Z4192⟩⟩,⟨⟨⟨Z185,Z4763,Z185,Z185⟩,⟨Z1322,Z5402,Z1322,Z1322⟩,⟨Z2312,(R Z7091 u82 82),Z2312,Z2312⟩,Z3333⟩,⟨⟨Z385,Z4906,Z385,Z385⟩,⟨(R u96 Z1557 96),Z5591,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2515 113),(R (R Z7494 u82 82) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨(R u77 Z658 77),Z5057,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R Z1817 u67 67),(R Z6255 u98 98),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2835,(R (R Z7742 u98 98) u116 116),Z2835,Z2835⟩,Z3868⟩,⟨⟨(R Z1093 u81 81),Z5213,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u112 Z2074 112),(R (R Z6796 u82 82) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109,Z4284⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4786,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1383 u25 25),Z5438,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2375 112),(R Z7178 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3432⟩,⟨⟨Z475,Z4932,Z475,Z475⟩,⟨(R u96 Z1602 96),Z5624,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2615 113),(R (R Z7523 u82 82) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3660⟩,⟨⟨(R u77 Z705 77),Z5081,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6411 u83 83) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2933 113),(R Z7768 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3988⟩,⟨⟨Z1137,Z5241,Z1137,Z1137⟩,⟨Z2146,(R Z6841 u98 98),Z2146,Z2146⟩,Z3182,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,Z5334,Z1198,Z1198⟩,⟨Z2226,(R Z6952 u82 82),Z2226,Z2226⟩,Z3249⟩,⟨⟨(R Z296 u66 66),Z4817,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1446 96),Z5480,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2429 112),(R Z7255 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩,⟨⟨Z537,Z4958,Z537,Z537⟩,⟨(R u96 Z1645 96),Z5768,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 Z2753 50),(R (R Z7546 u82 82) u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3741⟩,⟨⟨Z894,Z5117,Z894,Z894⟩,⟨Z1977,Z6569,Z1977,Z1977⟩,(R (R Z3023 u51 51) u57 57),Z4124⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4750,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),Z5376,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),Z7011,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z335,Z4859,Z335,Z335⟩,⟨(R u89 Z1510 89),Z5525,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2471 48),(R Z7337 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩,⟨⟨Z599,Z4984,Z599,Z599⟩,⟨(R u50 Z1729 50),(R Z6063 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2807,(R Z7565 u82 82),Z2807,Z2807⟩,Z3828⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5171,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2039 48),(R Z6721 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3077,Z4212⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4769,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1329 u25 25),Z5419,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u77 Z2334 77),(R Z7098 u83 83),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3385⟩,⟨⟨Z392,Z4912,Z392,Z392⟩,⟨(R u96 Z1561 96),Z5599,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7499 u82 82) u83 83),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3618⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5063,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1828,(R (R Z6361 u82 82) u98 98),Z1828,Z1828⟩,⟨Z2865,(R (R Z7754 u98 98) u116 116),Z2865,Z2865⟩,Z3875⟩,⟨⟨Z1101,Z5217,Z1101,Z1101⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6800 u82 82) u116 116),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57),Z4328⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4792,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u89 Z1398 89),Z5447,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2385 112),(R Z7206 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨Z498,Z4936,Z498,Z498⟩,⟨(R u96 Z1606 96),Z5631,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2648,(R (R Z7527 u82 82) u98 98),Z2648,Z2648⟩,Z3670⟩,⟨⟨(R Z746 u13 13),Z5089,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1924,(R Z6445 u83 83),Z1924,Z1924⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7783 u116 116),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z4012⟩,⟨⟨Z1148,Z5277,Z1148,Z1148⟩,⟨Z2162,(R Z6846 u98 98),Z2162,Z2162⟩,Z3192,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z5343,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2235,(R Z6957 u82 82),Z2235,Z2235⟩,Z3254⟩,⟨⟨Z308,Z4828,Z308,Z308⟩,⟨(R u96 Z1458 96),Z5488,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2433 112),Z7290,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3515⟩,⟨⟨Z557,Z4966,Z557,Z557⟩,⟨(R u96 Z1651 96),Z5801,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2774,(R (R Z7553 u82 82) u116 116),Z2774,Z2774⟩,Z3760⟩,⟨⟨Z941,Z5122,Z941,Z941⟩,⟨Z1996,Z6585,Z1996,Z1996⟩,Z3032,Z4152⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4754,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1247 96),Z5384,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2279 112),(R Z7062 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3320⟩,⟨⟨(R Z349 u67 67),Z4867,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1530 32),Z5550,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2477 112),(R Z7359 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3575⟩,⟨⟨Z616,Z4996,Z616,Z616⟩,⟨Z1770,(R Z6131 u98 98),Z1770,Z1770⟩,⟨Z2816,(R (R Z7646 u98 98) u116 116),Z2816,Z2816⟩,Z3832⟩,⟨⟨Z1050,Z5197,Z1050,Z1050⟩,⟨(R u48 Z2048 48),(R Z6751 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3088,Z4232⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4775,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u89 Z1337 89),Z5424,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u77 Z2341 77),(R Z7139 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3393⟩,⟨⟨Z405,Z4921,Z405,Z405⟩,⟨(R u32 Z1576 32),Z5609,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7504 u82 82),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3645⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5067,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1844,(R Z6365 u82 82),Z1844,Z1844⟩,⟨Z2890,(R (R Z7758 u98 98) u116 116),Z2890,Z2890⟩,Z3881⟩,⟨⟨Z1112,Z5225,Z1112,Z1112⟩,⟨Z2110,(R Z6805 u82 82),Z2110,Z2110⟩,Z3152,Z4344⟩⟩,⟨⟨⟨Z261,Z4800,Z261,Z261⟩,⟨(R Z1411 u83 83),Z5456,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2389 112),(R Z7210 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3454⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4940,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1628 32),Z5638,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2714 113),(R Z7531 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3683⟩,⟨⟨(R u77 Z761 77),Z5095,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1931,(R Z6535 u98 98),Z1931,Z1931⟩,⟨Z2973,(R Z7805 u116 116),Z2973,Z2973⟩,Z4048⟩,⟨⟨Z1167,Z5317,Z1167,Z1167⟩,⟨(R Z2183 u98 98),(R Z6870 u116 116),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3206,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),Z5351,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2240,(R Z6994 u98 98),Z2240,Z2240⟩,Z3260⟩,⟨⟨Z316,Z4832,Z316,Z316⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5502,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u112 Z2437 112),(R Z7312 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3525⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4970,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1658 96),(R Z5973 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2781 u114 114),(R Z7557 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3764⟩,⟨⟨Z989,Z5142,Z989,Z989⟩,⟨Z2023,Z6633,Z2023,Z2023⟩,Z3043,Z4172⟩⟩,⟨⟨⟨Z159,Z4759,Z159,Z159⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5391,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2286 112),(R Z7086 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3326⟩,⟨⟨Z378,Z4888,Z378,Z378⟩,⟨(R u96 Z1546 96),Z5565,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2487 112),(R (R Z7489 u82 82) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3594⟩,⟨⟨(R u77 Z648 77),Z5014,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6193 u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2822,(R Z7674 u116 116),Z2822,Z2822⟩,Z3859⟩,⟨⟨Z1072,Z5208,Z1072,Z1072⟩,⟨(R u112 Z2065 112),(R Z6765 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3103 u116 116),Z4264⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4780,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1359 u82 82),Z5434,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u48 Z2352 48),(R Z7159 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨(R u32 Z1582 32),Z5617,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7509 u82 82),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3653⟩,⟨⟨Z697,Z5074,Z697,Z697⟩,⟨Z1873,(R (R Z6380 u82 82) u116 116),Z1873,Z1873⟩,⟨(R u113 Z2924 113),(R Z7764 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3886⟩,⟨⟨Z1121,Z5237,Z1121,Z1121⟩,⟨(R Z2135 u73 73),(R Z6814 u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3156,Z4384⟩⟩,⟨⟨⟨Z267,Z4805,Z267,Z267⟩,⟨(R u32 Z1419 32),Z5466,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2404 48),(R Z7214 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3462⟩,⟨⟨Z512,Z4945,Z512,Z512⟩,⟨(R u32 Z1636 32),Z5665,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2724 113),(R Z7538 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5101,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1948,(R (R Z6546 u98 98) u116 116),Z1948,Z1948⟩,⟨Z2991,(R Z7833 u116 116),Z2991,Z2991⟩,Z4064⟩,⟨⟨Z1177,Z5321,Z1177,Z1177⟩,⟨Z2189,(R Z6895 u116 116),Z2189,Z2189⟩,Z3211,Z4556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18643 ok18643)
