import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39645 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3391789) (lf 738672805616582678) (lf 1138821)) (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 88519813251080) (lf 119310502109321) (lf 119310502109321)) (node (lf 729121) (lf 7453124191697502322696) (lf 729121) (lf 729121))) (node (node (lf 112710479093899) (lf 3309935) (lf 1125984577425653786) (lf 112710479093899)) (node (lf 16040452239) (lf 9372080983420424912926) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 141297310679060) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374734) (lf 1071931485487251464) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46732801155093) (lf 1135020368882270286) (lf 9076743930354720194596) (lf 46732801155093)) (node (lf 8120639543) (lf 8855355988668131672116) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1098966830100152346) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 6124994650483552600078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6862900449933387776138) (lf 9298077831044803428376) (lf 1098987168514752562) (lf 6862900449933387776138)) (node (lf 17114325175) (lf 8043735291414593568844) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 1157559257807093828) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099197104318) (lf 891795194289242132) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 319497) (lf 3375425) (lf 9002758787979561713686) (lf 319497)) (node (lf 101716168335497) (lf 9298275991627431346204) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043708269824413548682) (lf 725162012774154252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445732885817342951584) (lf 1098953083653881864) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7527046286980976582788) (lf 3506553) (lf 9076743924857162055706) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 17247862804) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 9076689871766028861448) (lf 16846348531) (lf 16846348531))) (node (node (lf 100615985504407) (lf 7822122127965194256400) (lf 1107976775717503014) (lf 100615985504407)) (node (lf 9150418326558640242840) (lf 9297996782744185028662) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068499) (lf 141298250907684) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702428837122097210) (lf 7305649321597894688782) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8117414157133615939724) (lf 7379409283991684235292) (lf 9224263857341322543172) (lf 8117414157133615939724)) (node (lf 1548465) (lf 9298122896727891165262) (lf 1548465) (lf 1548465)) (node (lf 9224362949183415074970) (lf 1157562556476244038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 945846087204503572) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370117) (lf 3244363) (lf 9002902903167637831702) (lf 110511187370117)) (node (lf 12550791307) (lf 9150404802561591132190) (lf 12550791307) (lf 12550791307)) (node (lf 114912724082829) (lf 1157559254048997388) (lf 114912724082829) (lf 114912724082829)) (node (lf 16644964520) (lf 7453178234893030866952) (lf 16644964520) (lf 16644964520))) (node (node (lf 927828394321764490) (lf 3383707) (lf 891802890870865956) (lf 927828394321764490)) (node (lf 64324987297813) (lf 9372026947921477763116) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211795902611) (lf 882794047717539862) (lf 118211795902611) (lf 118211795902611)) (node (lf 134706483601589) (lf 9224470989938833129480) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84628054252200188107210760) (lf 9371873810140984098832) (lf 9224263840848648126502) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 9150566945342316298294) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 945847192018108454) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 9076545759876487626766) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031895) (lf 9371720694350722990108) (lf 9224471022924181962820) (lf 105014032031895)) (node (lf 5704884293) (lf 9298140915524447191126) (lf 5704884293) (lf 5704884293)) (node (lf 14832804045) (lf 141303216980076) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 891820483057057812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171595) (lf 3359063) (lf 8781388854094412939290) (lf 1171595)) (node (lf 12684992653) (lf 8043699237328807100446) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 891801246435426318) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 9224110701968642834440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015053) (lf 981891932693938220) (lf 7453376408669798318116) (lf 97316511015053)) (node (lf 65424633159703) (lf 9371909855430677545006) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1125988427595989014) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 7748380185467472363532) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270064574955225115) (lf 8043492068447412797464) (lf 9003083055948826001446) (lf 1270064574955225115)) (node (lf 4228341815) (lf 8043735281518988918842) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 141301337702450) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 891790798793261070) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319071) (lf 7896026204447548293148) (lf 1107996566927278154) (lf 1319071)) (node (lf 117661167575234) (lf 17247862817) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070927) (lf 5534653800828964536328) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 115455969345556) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597579) (lf 3195187) (lf 7748371183765775745046) (lf 1597579)) (node (lf 11678318759) (lf 9371864809538799108124) (lf 11678318759) (lf 11678318759)) (node (lf 1663051) (lf 945844441561317384) (lf 1663051) (lf 1663051)) (node (lf 1827025) (lf 9076437670186895654920) (lf 1827025) (lf 1827025))) (node (node (lf 95118293082253) (lf 3482023) (lf 882790196608270362) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 8043699242826365239336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 141298250317844) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712696787118) (lf 7305793433487435923464) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1243039680132513813) (lf 981902379597906006) (lf 1107975676206350372) (lf 1243039680132513813)) (node (lf 8120639529) (lf 8043708256622689763380) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 1157562553523453978) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554745) (lf 7453160223793056235534) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618171440365453450) (lf 9298140881439586730008) (lf 115455969345586) (lf 8043618171440365453450)) (node (lf 9371806279240076607646) (lf 8855419052257054507084) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 1157536168196784198) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 1071939182068416532) (lf 1056893) (lf 1056893)))) (node (node (node (lf 581647) (lf 3506497) (lf 891795194289471510) (lf 581647)) (node (lf 11879653541) (lf 8043537107742221467678) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 738678858970333196) (lf 1679437) (lf 1679437)) (node (lf 16242262210) (lf 675614714251886600) (lf 16242262210) (lf 16242262210))) (node (node (lf 43432789811215) (lf 3244411) (lf 1125984577426128922) (lf 43432789811215)) (node (lf 16174686353) (lf 8043699245025388494892) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 135250735710228) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 8781559980984648679432) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 8043492064049366286352) (lf 7748515307749944885286) (lf 118208171532435)) (node (lf 67624193450011) (lf 9298077847537477845046) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164759) (lf 1107975679092113444) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067032763) (lf 8781388847497343172622) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 7895918118056491204636) (lf 9076707919149887209540) (lf 34636696870935)) (node (lf 1515681) (lf 9298140911126400680014) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 1071967772794011722) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1125990074983677972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261177481) (lf 3391821) (lf 9224317875248083648534) (lf 110512261177481)) (node (lf 102266259734666) (lf 7527109338470707314718) (lf 102266259734666) (lf 102266259734666)) (node (lf 114912724033677) (lf 141296773791758) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 9076491713382424199176) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 3539327) (lf 1071946878650040356) (lf 1187857)) (node (lf 134702859460773) (lf 9150404811357684154414) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605092909203) (lf 909815645481811990) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863572) (lf 747674506507747340) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 119309428007049) (lf 9298275985030361579536) (lf 9002920926362240368678) (lf 119309428007049)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 1157555957258895398) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019261) (lf 909805195020877838) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 105014031999119) (lf 8043564128240474112028) (lf 9002920943954426413126) (lf 105014031999119)) (node (lf 117111478853765) (lf 9298276023513268551766) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832738461) (lf 141303753916524) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 1098986069003108372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1663115) (lf 3318163) (lf 7231871359099246788634) (lf 1663115)) (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 945844441963970574) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856700463) (lf 7453232278088559411208) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697043081) (lf 1116999922052169780) (lf 9002902910864219226148) (lf 114908697043081)) (node (lf 135802102669479) (lf 9298276001523035996206) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 747686059164614682) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 882782497342373900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 6862999526919656341528) (lf 891820483057057842) (lf 102815008792731)) (node (lf 4228309039) (lf 8855419042361449857082) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 141303216980018) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243663455) (lf 9002920913168100835342) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 9224471026222716846154) (lf 1351717)) (node (lf 12101460473106039078920) (lf 725156514947497992) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587351) (lf 7305541231908302716936) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 130849266565140) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 11074084997) (lf 3326259) (lf 9076536757075279380502) (lf 11074084997)) (node (lf 22542605918217) (lf 9371900838335818137628) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459019851) (lf 1098966828892192776) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810641) (lf 738665108095533064) (lf 1810641) (lf 1810641))) (node (node (lf 112710479093893) (lf 3252619) (lf 891797395863027738) (lf 112710479093893)) (node (lf 3288670225) (lf 7600842279266732589100) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 17247387668) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 8781532959386884407304) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47830836387863) (lf 1144046259834699888) (lf 9224443983734231646244) (lf 47830836387863)) (node (lf 12416639129) (lf 9298113875234985246772) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 882795697723179044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114361) (lf 6051225688587089690638) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237069845) (lf 9372062965723380514840) (lf 135247849947186) (lf 51129237069845)) (node (lf 466993) (lf 9298239989218691383372) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 141300532609094) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 84669643309076) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3342661) (lf 7305793441184017317910) (lf 1122313)) (node (lf 12416524425) (lf 6862972508620426952734) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710789) (lf 88520081686540) (lf 59928551710789) (lf 59928551710789)) (node (lf 958533) (lf 7748308125674411048968) (lf 958533) (lf 958533))) (node (node (lf 96216999387275) (lf 3375485) (lf 7453232293481722200100) (lf 96216999387275)) (node (lf 168229171806259) (lf 8043708252224643252268) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 725164212468531222) (lf 16174948497) (lf 16174948497)) (node (lf 8121131093) (lf 945830695786921992) (lf 8121131093) (lf 8121131093))) (node (node (lf 963857191877664914) (lf 7379517363785671557136) (lf 9076680881059448520742) (lf 963857191877664914)) (node (lf 138001394393243) (lf 9150512902146787754038) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571270) (lf 91270270042150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138005018534075) (lf 747675606824828942) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 52231030431771) (lf 9297870667660967264284) (lf 9002956971651933814852) (lf 52231030431771)) (node (lf 2105505) (lf 9372062995410194464846) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 1157560357721391178) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 909818389160312852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812294115631236) (lf 3162451) (lf 1125982378402873366) (lf 900812294115631236)) (node (lf 128655344124042) (lf 8043618172535514284062) (lf 128655344124042) (lf 128655344124042)) (node (lf 936861435992506508) (lf 1157509776159227918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056427) (lf 7231862342004387381256) (lf 2056427) (lf 2056427))) (node (node (lf 26939175837705) (lf 878304192388087836) (lf 7305793448880598712356) (lf 26939175837705)) (node (lf 134152768102564) (lf 9371783754641110941742) (lf 134152768102564) (lf 134152768102564)) (node (lf 8929188018558074372242) (lf 88520753250326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982617780) (lf 738667308058443788) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7969822190145161576584) (lf 6862891440528599253016) (lf 8781596026274342125606) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 8043681238323460374586) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 1157562554328760358) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 7453367389375915655182) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104918) (lf 7600869292068403839004) (lf 1071965570348187718) (lf 8191210140627843104918)) (node (lf 954873085387358340) (lf 9372026973210245202010) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523604059) (lf 1157560360137310318) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 1071965570347876372) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217707533) (lf 3473761) (lf 747682207786909722) (lf 42334217707533)) (node (lf 16040468655) (lf 8043744273325080887326) (lf 16040468655) (lf 16040468655)) (node (lf 122609439695047) (lf 1157555955648282638) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735787) (lf 9002758780282980319240) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850312) (lf 981891933365026870) (lf 909817291930681380) (lf 7674638256168252850312)) (node (lf 135801968320663) (lf 7896026217641687826484) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 882794047985975322) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822294) (lf 9002902897670079692812) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102814874558603) (lf 9297969744653746339864) (lf 1071964470836232242) (lf 102814874558603)) (node (lf 8523341871) (lf 9372026955618059157562) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 1157533969039278148) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634747966) (lf 9224317870850037137422) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 7896044218846057807900) (lf 1126030756914511980) (lf 99517413531813)) (node (lf 110514274869385) (lf 141296371138568) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587295) (lf 639585915219591176) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 1108016358136594452) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221798021) (lf 3424567) (lf 7453232285785140805654) (lf 13221798021)) (node (lf 101716168335525) (lf 9150566931048665137180) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 1157562552315494408) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105561) (lf 891787497707831304) (lf 2105561) (lf 2105561))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 7748542322750639390746) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 7527082324569524437036) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 141300532297748) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011731607728) (lf 7453376393276635529224) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447049751) (lf 9371630615761105649680) (lf 909818389160411174) (lf 47832447049751)) (node (lf 16711622837) (lf 9372026952319524274228) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 1157536165915082788) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979451) (lf 9002704740385986658318) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386186381) (lf 6420178592157042720796) (lf 891820485607211076) (lf 103914386186381)) (node (lf 1564849) (lf 9372081008709192351820) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 1157559257941311558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 90163309215764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 84122371432581) (lf 3424585) (lf 9002893895968383074326) (lf 84122371432581)) (node (lf 15772016813) (lf 8043591150937750011934) (lf 15772016813) (lf 15772016813)) (node (lf 59928551661581) (lf 945844441829752844) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081577) (lf 6125012661583527231496) (lf 16712081577) (lf 16712081577))) (node (node (lf 96217938911371) (lf 3473789) (lf 9002758795676143108132) (lf 96217938911371)) (node (lf 33538661834773) (lf 9371900847131911159852) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 747686058896179222) (lf 185823505580115) (lf 185823505580115)) (node (lf 7852433461) (lf 9224317867551502254088) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 8043699229632225706000) (lf 891803992932794406) (lf 1253401)) (node (lf 16845856923) (lf 8855401025763917086774) (lf 16845856923) (lf 16845856923)) (node (lf 9076798002144061472918) (lf 891803996489564198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501002938) (lf 7748380186566983991310) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 86441664369572614550798358) (lf 6862963500321660567580) (lf 1098986069003436100) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 9298140914424935563348) (lf 1663171) (lf 1663171)) (node (lf 14832853205) (lf 1157555960211685458) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 1098969576328445972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403029131) (lf 3293523) (lf 7305649328194964455450) (lf 10403029131)) (node (lf 11879686309) (lf 9371783745845017919518) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1157516373229092878) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 738665112927502344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 981891931754414110) (lf 8781532974780047196196) (lf 82209907429036952849072140)) (node (lf 65425170161715) (lf 7896134300734210031662) (lf 65425170161715) (lf 65425170161715)) (node (lf 48933972369429) (lf 1098966829831716886) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440148023) (lf 9224110704167666089996) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 6641539518842936737816) (lf 1071947978162143270) (lf 50029859676187)) (node (lf 16980091061) (lf 7896134307331279798330) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 141300532297778) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245757) (lf 9002893891570336563214) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270367) (lf 9297969746852769595420) (lf 9224471024023693590598) (lf 270367)) (node (lf 1468220762757857351) (lf 9372081028500401651824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 1157560360539963508) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 945866977925742612) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1207006484530167821) (lf 3211631) (lf 9224119719063502241818) (lf 1207006484530167821)) (node (lf 11745419407) (lf 9298140884738121613342) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 1157560353694859278) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 891787497708077064) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 954875284275494988) (lf 9224281854147646013476) (lf 14161240211)) (node (lf 1107986675685179542) (lf 7822257255745224917044) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098999269854716114) (lf 1157540563290570778) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050111280234678) (lf 945833992576466958) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 102815008776331) (lf 8043618169236979400728) (lf 909835981346619442) (lf 102815008776331)) (node (lf 12819325087) (lf 8043708269816829296716) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 1157540566109143108) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889967) (lf 9224470993237368012814) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 98967590600869) (lf 9297996768450533867548) (lf 98967590600869) (lf 98967590600869)) (node (lf 13490512009) (lf 738678858701897736) (lf 13490512009) (lf 13490512009)) (node (lf 761945) (lf 6124958618387998687240) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 7453178242589612261398) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1204357) (lf 3457325) (lf 7231862349700968775702) (lf 1204357)) (node (lf 1324087980348211239) (lf 7896125283639350624284) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13490495625) (lf 882794046778015752) (lf 13490495625) (lf 13490495625)) (node (lf 106390194915959185433296928) (lf 7748272096877392019464) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 86321394720901) (lf 3408241) (lf 7305793443383040573466) (lf 86321394720901)) (node (lf 105015105872015) (lf 7379517376979811090472) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 88521021014036) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144046262788374702) (lf 1098953083654127624) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46732801187861) (lf 1144027568137027662) (lf 9224317882944665042980) (lf 46732801187861)) (node (lf 3825639449) (lf 9298077846437966217268) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 1157559254988521498) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259286072) (lf 675618012786769934) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8043492070650799079562) (lf 9371864807339775852568) (lf 1107994367903711282) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 9150539935839179931724) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139035) (lf 1157560357318737988) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881518900173848766) (lf 909809593067159572) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 581641) (lf 3408193) (lf 9076545764274534137878) (lf 581641)) (node (lf 12416524455) (lf 9372062967922403770396) (lf 12416524455) (lf 12416524455)) (node (lf 8634004080183119200394) (lf 1157507577001721868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990891) (lf 5682272789415183171592) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3539321) (lf 1071941381092376602) (lf 1171471)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 141303216979988) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9224263824355973709832) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 8043483056850111528976) (lf 1125991174495420454) (lf 118208171548823)) (node (lf 1531963) (lf 7822338321638029361206) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 1157555957124677668) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936633724986) (lf 7453223274187839537166) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 990895282853224588) (lf 7526983236581629083676) (lf 7748542345840383574084) (lf 990895282853224588)) (node (lf 1548449) (lf 9371909873022863589454) (lf 1548449) (lf 1548449)) (node (lf 9224371956382669815962) (lf 945866983227408458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 90167201529876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111941) (lf 3260747) (lf 909809595349286934) (lf 110512261111941)) (node (lf 15772115119) (lf 9297978755151535980574) (lf 15772115119) (lf 15772115119)) (node (lf 121509793849541) (lf 1157560353560641548) (lf 121509793849541) (lf 121509793849541)) (node (lf 16107765928) (lf 7748326140072920563720) (lf 16107765928) (lf 16107765928))) (node (node (lf 927837190414786698) (lf 3441023) (lf 909817289648783396) (lf 927837190414786698)) (node (lf 93091568025198314593337380) (lf 9372062976718496792620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410819158163) (lf 1157532866440626198) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 6051171644292049518604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107194376) (lf 9371909838938003128336) (lf 7748542329347709157414) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 9298140897932261146678) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 1157540564095877158) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 9224119712466432475150) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218076311) (lf 6715398554930970476572) (lf 9224480030123436720196) (lf 122606218076311)) (node (lf 1459212463857270853) (lf 9371927891819419615318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353237) (lf 134151224066156) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 909834881834975252) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624270987) (lf 3424599) (lf 9002749782979330211866) (lf 13624270987)) (node (lf 97318390243469) (lf 8855355976573503766558) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 1157533965415399438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 747672308289945608) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 981891932828155950) (lf 7748524313849688014884) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 9371927869829187059758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1157562553255018518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775538391) (lf 747674511205515276) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1270064576834273307) (lf 7527046284777389129752) (lf 9224443984833743274022) (lf 1270064576834273307)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978123) (lf 10805411890) (lf 67626206978123) (lf 67626206978123)) (node (lf 2089087) (lf 9002902898769591320590) (lf 2089087) (lf 2089087))) (node (node (lf 1319069) (lf 8043600157037493141532) (lf 1126010965705195594) (lf 1319069)) (node (lf 117661570228418) (lf 141303753916449) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587355) (lf 6051162634893771505672) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 1071972167417741332) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597587) (lf 3227955) (lf 738672809508896790) (lf 1597587)) (node (lf 12215189671) (lf 7822347314543632957468) (lf 12215189671) (lf 12215189671)) (node (lf 1486237360290627659) (lf 1157540562082611208) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105567) (lf 9224011622776840503304) (lf 2105567) (lf 2105567))) (node (node (lf 112710479126669) (lf 3506545) (lf 9224254827052323602458) (lf 112710479126669)) (node (lf 3288719377) (lf 8043708250025619996712) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 91270269943828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1080983770423492698) (lf 1125990074984267812) (lf 1237015)) (node (lf 8120639513) (lf 9298086853637220974644) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 747687708901818404) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130777) (lf 7748308128972945932302) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539877081226) (lf 9150666008041444212760) (lf 1071972167417741362) (lf 8043618172539877081226)) (node (lf 516153) (lf 9298140910026889052236) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 945864784204152902) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 1098960780235292692) (lf 1056889) (lf 1056889)))) (node (node (node (lf 319511) (lf 3522881) (lf 945838390623223830) (lf 319511)) (node (lf 101716168319113) (lf 6862963501421172195358) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 1157515273583230988) (lf 44535388921925) (lf 44535388921925)) (node (lf 958573) (lf 7231799291609604079624) (lf 958573) (lf 958573))) (node (node (lf 43433863553039) (lf 3277179) (lf 747687701452734500) (lf 43433863553039)) (node (lf 32439284441139) (lf 8855355984270085161004) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 141303753916436) (lf 14027432081) (lf 14027432081)) (node (lf 8389599349) (lf 9002920909869565952008) (lf 8389599349) (lf 8389599349))) (node (node (lf 118209782145171) (lf 9371720687753653223440) (lf 882796793678037030) (lf 118209782145171)) (node (lf 67623924949019) (lf 9371864823832450269238) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068487) (lf 1157560355171254308) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578857147) (lf 9002749776382260445198) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915351) (lf 8043492070646436053020) (lf 9224281871739832057924) (lf 52228882915351)) (node (lf 2105529) (lf 9371927887421373104206) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 1157555959674814538) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 91262820859924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261243017) (lf 3457357) (lf 1071939182069121046) (lf 110512261243017)) (node (lf 128655344124076) (lf 7600896314765679738910) (lf 128655344124076) (lf 128655344124076)) (node (lf 121509793800333) (lf 725162012908371982) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 9224065665972369047560) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 1098968476816916516) (lf 9346855575561)) (node (lf 103366442524836) (lf 9371765740242601426990) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605361344659) (lf 1157536164975558678) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863540) (lf 7231799293808627335180) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 828750302635278472) (lf 9372080975723843518480) (lf 9076707902657212792870) (lf 828750302635278472)) (node (lf 8389107741) (lf 9298276005921082507318) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 1098969579348983846) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366109) (lf 945833992576712718) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218043535) (lf 6862999529118679597084) (lf 945864780647383110) (lf 122606218043535)) (node (lf 117111747289221) (lf 9372062999808240975958) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353181) (lf 137449758998636) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 1126007667169984532) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155085) (lf 3375457) (lf 7305658335394219212826) (lf 1155085)) (node (lf 61026049777679) (lf 9150512888952648220702) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 1157540562485264398) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 7748380183268449107976) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6493974569610265067656) (lf 1135014320561684532) (lf 9076689887159191650340) (lf 6493974569610265067656)) (node (lf 135802102669463) (lf 9372080992216517935150) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330785989) (lf 1157516374034399258) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310421719) (lf 7305793435686459179020) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120407194837147) (lf 7527082313574408159256) (lf 909834881834975282) (lf 120407194837147)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 141303619682354) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243663423) (lf 945833994321805326) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 29140078370853) (lf 7527109337371195686940) (lf 1071972167417954386) (lf 29140078370853)) (node (lf 114912455614661) (lf 1157502079175065608) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038111) (lf 7453115184498247565320) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 134148204101652) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 13221568645) (lf 3391797) (lf 9224110709665224228886) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 8043744272225569259548) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120410416455883) (lf 1157559253780561928) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105565) (lf 747672307484491784) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835717) (lf 3309943) (lf 9002902905366661087258) (lf 112711552835717)) (node (lf 7583703081) (lf 8855220876281263800364) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 107762944606228) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 9002893888271801679880) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 3691192343) (lf 1144052856904466556) (lf 9224471005331995918372) (lf 3691192343)) (node (lf 16711622839) (lf 9150566944242804670516) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 1157532867380150308) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 6125012664882062114830) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 9372080980121890029592) (lf 137447141638194) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 9372026965513663807564) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 1071965573770756166) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 1107970178647539732) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1677860873) (lf 3211591) (lf 7453367393773962166294) (lf 1677860873)) (node (lf 6789194545579406164104) (lf 8043564129339985739806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 882794047046451212) (lf 42336231399437) (lf 42336231399437)) (node (lf 958501) (lf 675614718144200712) (lf 958501) (lf 958501))) (node (node (lf 113809185431691) (lf 3391869) (lf 7748380198661611896868) (lf 113809185431691)) (node (lf 1482805) (lf 8855364991469339918380) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1157509776696098838) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 8781596009781667708936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 963870386017198226) (lf 9371765723749927010320) (lf 9224254833649393369126) (lf 963870386017198226)) (node (lf 12819325083) (lf 9371873831031705026614) (lf 12819325083) (lf 12819325083)) (node (lf 8191327264458147414166) (lf 141298384650278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138004481663163) (lf 7231871352502177021966) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696838159) (lf 9371657643955939688476) (lf 9076743947946906239044) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 9372081009808703979598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 1157562556744679498) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 945847186716147732) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294652502148) (lf 3195219) (lf 6125057707475405668378) (lf 900812294652502148)) (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 738678859104550926) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925323) (lf 7305649318299359805448) (lf 1925323) (lf 1925323))) (node (node (lf 44531361882121) (lf 954870333855924252) (lf 7453367401470543560740) (lf 44531361882121)) (node (lf 134153036538020) (lf 8043699246124900122670) (lf 134153036538020) (lf 134153036538020)) (node (lf 8929206032956583854226) (lf 141297311383574) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454280) (lf 8043483061248158040088) (lf 9002956955159259398182) (lf 972878685320454280)) (node (lf 16980091067) (lf 8043699252721969889338) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 107762944606258) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 7748515294555805351950) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843104910) (lf 7822230220953321111580) (lf 1098987168515063878) (lf 8191210140627843104910)) (node (lf 954875284410613892) (lf 9298276025712291807322) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6376087583) (lf 1126030759531855982) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 1098987168514752532) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 8781397861293667696666) (lf 42334217805837)) (node (lf 97318524477583) (lf 9371909846634584522782) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 1098966829294845966) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090831) (lf 9076545756577952743432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 1144021519950659638) (lf 8781559996377811468324) (lf 7674638256168252833928)) (node (lf 855785096552431766) (lf 8855256909476329340980) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134705007206597) (lf 891801247240732698) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371822262) (lf 1107962482066817036) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407060603019) (lf 7379517368183718068248) (lf 1098986069003108402) (lf 120407060603019)) (node (lf 8523341855) (lf 9372080998813587701818) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 909834887673495620) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 1098956382189486094) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 8043618171436002656284) (lf 1126034055449444460) (lf 95119098552453)) (node (lf 14027399367) (lf 725162012505718792) (lf 14027399367) (lf 14027399367)) (node (lf 778333) (lf 5534662808028219293704) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 1126030756914511892) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 882795696314450053) (lf 3506487) (lf 7748380190965030502422) (lf 882795696314450053)) (node (lf 92919941079177) (lf 9298140883638609985564) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 725157614727577612) (lf 120410282221707) (lf 120410282221707)) (node (lf 1777825) (lf 909801896485748744) (lf 1777825) (lf 1777825))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 909811794372542490) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 7822230229749414133804) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 111061479538708) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 7748524298456525225992) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 5829873768000938803216) (lf 945847186716246054) (lf 87421443301523)) (node (lf 12416524441) (lf 9298276004821570879540) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 945846092506480676) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727731871803) (lf 6125057700878335901710) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 121506572230797) (lf 6641539521041959993372) (lf 8781541999571487998020) (lf 121506572230797)) (node (lf 1564833) (lf 8043744299713359953998) (lf 1564833) (lf 1564833)) (node (lf 8191345281055680184474) (lf 1107994370789785670) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 882795691481792532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3539273) (lf 9076680872263355498518) (lf 92918464454789)) (node (lf 12550774923) (lf 6863008537417445982238) (lf 12550774923) (lf 12550774923)) (node (lf 100344237589254090412032012) (lf 1157540562351046668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16174882985) (lf 693629112761401352) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198697611) (lf 3506557) (lf 9076545771971115532324) (lf 113811198697611)) (node (lf 29140480991253) (lf 9371909854331165917228) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 1157516373765963798) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641320629) (lf 1098953083654602760) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13745439023113) (lf 9371864802941729341456) (lf 8781541983078813581350) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 9150548930943806783542) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798001593970114710) (lf 1157533967026012198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034554964132026) (lf 747675610717143054) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798350) (lf 7527046286976412385308) (lf 1107993268392394820) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 9372026969911710318676) (lf 1728707) (lf 1728707)) (node (lf 14832853197) (lf 1157559258746617938) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 1107976775717404692) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155211) (lf 3342675) (lf 7453223280784909303834) (lf 1155211)) (node (lf 11879686285) (lf 8043681222930297585694) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556295) (lf 88520215904270) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 8781388844198808289288) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 954870334661230632) (lf 9002893903664964468772) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 8043708253324154880046) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 1157559254720086038) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 747674507313201164) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 6862900447727854010392) (lf 1098969576329019430) (lf 50031738724379)) (node (lf 12684992669) (lf 8043708259921224646714) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 111061479538738) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975676) (lf 9224254820455253835790) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270365) (lf 9371756723147742019612) (lf 945866979670638666) (lf 270365)) (node (lf 118211393167559) (lf 9372081032898448162936) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 1157562559563251828) (lf 6375989279) (lf 6375989279)) (node (lf 3326235) (lf 111057922768916) (lf 3326235) (lf 3326235)))) (node (node (node (lf 95117487743115) (lf 3244399) (lf 882790193923768346) (lf 95117487743115)) (node (lf 16040452263) (lf 9371927861033094037534) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717199) (lf 1125988427059118094) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 909801896485994504) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 115459056910483) (lf 981896882039767116) (lf 945846088949710884) (lf 115459056910483)) (node (lf 9076653869361651826838) (lf 8043618184630142189620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109380) (lf 88521021685786) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 78072573493262) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820747) (lf 7822338305145354944536) (lf 945864778902454322) (lf 120407194820747)) (node (lf 17114325179) (lf 8855365009061525962828) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 141300398391364) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204310257855) (lf 738672804676943892) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 94569275629700) (lf 9371783744745506291740) (lf 94569275629700) (lf 94569275629700)) (node (lf 14027399365) (lf 1157515273314795528) (lf 14027399365) (lf 14027399365)) (node (lf 761937) (lf 639585917232857096) (lf 761937) (lf 761937)) (node (lf 3457321) (lf 693636813235109910) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1597573) (lf 3506477) (lf 7305649325995941199894) (lf 1597573)) (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399305) (lf 1157532865501102088) (lf 14027399305) (lf 14027399305)) (node (lf 1827037) (lf 639585921125171208) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 3441009) (lf 7453367395972985421850) (lf 95117487743109)) (node (lf 131403384938639) (lf 9371765736944066543656) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 141297579147284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913600174) (lf 1107960283043086344) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1243022086335823893) (lf 963886881576763476) (lf 1071946878650515492) (lf 1243022086335823893)) (node (lf 8120639541) (lf 9371864822732938641460) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254343) (lf 1107974029354909722) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872528070710125068344) (lf 7231799294908138962958) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8043618172539944263826) (lf 7822347312344609701912) (lf 1126008766681628722) (lf 8043618172539944263826)) (node (lf 17114325167) (lf 9298113888429124780108) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 1157562556342026308) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 945838390622994452) (lf 2105473) (lf 2105473)))) (node (node (node (lf 188431) (lf 3440961) (lf 9224119716864478986262) (lf 188431)) (node (lf 11342766217) (lf 9372080982320913285148) (lf 11342766217) (lf 11342766217)) (node (lf 8634058123378647646346) (lf 725164211797442572) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925315) (lf 6051207670890045292552) (lf 1925315) (lf 1925315))) (node (node (lf 2080514063) (lf 3187075) (lf 1098962979259252762) (lf 2080514063)) (node (lf 11879653521) (lf 7600977387255553949740) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 134151224066068) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 7748542312855034740744) (lf 16846315731) (lf 16846315731))) (node (node (lf 118209782161559) (lf 9371648630159615164432) (lf 7305793449980110340134) (lf 118209782161559)) (node (lf 67624059232283) (lf 7896125297933001785398) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 1098968479837356068) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140467) (lf 7748371179367729233934) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1302559) (lf 7600770212876601507868) (lf 909834884116725828) (lf 1302559)) (node (lf 2105533) (lf 8855419053356566134862) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 1157540566511796298) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1098968476816801812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 945838392368316438) (lf 92919001391241)) (node (lf 15772016779) (lf 9371765731446508404766) (lf 15772016779) (lf 15772016779)) (node (lf 112713566560397) (lf 1157562552583929868) (lf 112713566560397) (lf 112713566560397)) (node (lf 16644636840) (lf 693629116653715464) (lf 16644636840) (lf 16644636840))) (node (node (lf 927837191354318991) (lf 3473791) (lf 945846087204618276) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 9372080991117006307372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133604958691475) (lf 891801246972297238) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028021) (lf 6124958620587021942796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 9150666003643397701648) (lf 909818391442309158) (lf 101715094462601)) (node (lf 8389107765) (lf 9371927874227233570870) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 91270270517286) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084829) (lf 882783596854001678) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 105014032031887) (lf 6862972507520915324956) (lf 7748542346939895201862) (lf 105014032031887)) (node (lf 117111747322053) (lf 9150666042126304673878) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 141303619682412) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 945863679390810132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1269899) (lf 3539287) (lf 9076536759274302636058) (lf 1269899)) (node (lf 103915460010125) (lf 9298077834343338311710) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 909815644944941070) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 7231871349203642138632) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 954870335466537012) (lf 891802893421166628) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 9298239972726016966702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 738678859909857306) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672215) (lf 9002758782482003574796) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064576834289691) (lf 8855211858086892765208) (lf 9224471006431507546150) (lf 1270064576834289691)) (node (lf 4228341791) (lf 9298122885732774887482) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 17247862834) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243729007) (lf 909805197302775822) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319065) (lf 9150404801462079504412) (lf 9076870052035007725642) (lf 1319065)) (node (lf 1646665) (lf 141304022384673) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 1108000964973576212) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 106662426919044) (lf 3277107) (lf 8781388851895389683734) (lf 106662426919044)) (node (lf 12215238823) (lf 8043708243428550230044) (lf 12215238823) (lf 12215238823)) (node (lf 181424653697099) (lf 141296371859464) (lf 181424653697099) (lf 181424653697099)) (node (lf 1826977) (lf 675614712372822024) (lf 1826977) (lf 1826977))) (node (node (lf 112711552868493) (lf 3539313) (lf 7453376403172240179226) (lf 112711552868493)) (node (lf 3288702993) (lf 9372026945722454507560) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 141298384551956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 7748515291257270468616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080579607) (lf 1135026965952036954) (lf 9003083054849314373668) (lf 2080579607)) (node (lf 12416639157) (lf 8855392017465150701620) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907527) (lf 1157516374705487908) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130745) (lf 675618016679084046) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 130849266565170) (lf 1286173)) (node (lf 516145) (lf 9371927886321861476428) (lf 516145) (lf 516145)) (node (lf 122610245001371) (lf 1157540566243360838) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 1107967979624251412) (lf 1056881) (lf 1056881)))) (node (node (node (lf 581655) (lf 3547567) (lf 82470620250134) (lf 581655)) (node (lf 12416524453) (lf 7527046288075924013086) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162635) (lf 747686058225090572) (lf 59928820162635) (lf 59928820162635)) (node (lf 892997) (lf 7305586267904576503816) (lf 892997) (lf 892997))) (node (node (lf 5301854223) (lf 3309947) (lf 7231871364596804927524) (lf 5301854223)) (node (lf 168228903354419) (lf 9298077842039919706156) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 137449758998548) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 9076707886164538376200) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118209782210711) (lf 8043564121643404345360) (lf 8781532975879558823974) (lf 118209782210711)) (node (lf 12685107355) (lf 7896134305132256542774) (lf 12685107355) (lf 12685107355)) (node (lf 122609976533143) (lf 1125990077601628196) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578791643) (lf 9076536752677232869390) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 34636696870927) (lf 8855148809891132719132) (lf 945863681135755332) (lf 34636696870927)) (node (lf 1450145) (lf 9298239990318203011150) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 1098989370558283850) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 882796790993436692) (lf 3260685) (lf 3260685)))) (node (node (node (lf 756688309946753156) (lf 3490125) (lf 1098960780235997206) (lf 756688309946753156)) (node (lf 128654538801290) (lf 7822257243650597011486) (lf 128654538801290) (lf 128654538801290)) (node (lf 990906280989769924) (lf 1157507577135939598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958123) (lf 6125057697579801018376) (lf 1958123) (lf 1958123))) (node (node (lf 26939175854093) (lf 981891931351760920) (lf 1107975676205875236) (lf 26939175854093)) (node (lf 1098981675520925860) (lf 8043618181331607306286) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206034056162730178) (lf 945844442500841494) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004367540) (lf 6125012663782550487052) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 972865490711134344) (lf 5829873772398985314328) (lf 9224281855247157641254) (lf 972865490711134344)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 1157559255793827878) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 1125977980355887118) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7010483411371519295630) (lf 7379508363183486566428) (lf 9002956972751445442630) (lf 7010483411371519295630)) (node (lf 954875284611965122) (lf 9372081014206750490710) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087639) (lf 141304022384748) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 945864778902454292) (lf 3473689) (lf 3473689)))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 7453232287984164061210) (lf 24740957921293)) (node (lf 11879702695) (lf 9371873817837565493278) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 88520216379406) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648379043718479918) (lf 747672312182259720) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674566190327676371080) (lf 1144021519816441908) (lf 9224263839749136498724) (lf 7674566190327676371080)) (node (lf 105015642742935) (lf 7527091336166825705524) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206611) (lf 88521021210650) (lf 134705007206611) (lf 134705007206611)) (node (lf 135805995245751) (lf 9224254819355742208012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102814874558611) (lf 7822230218754297856024) (lf 945863679390810162) (lf 102814874558611)) (node (lf 8523341879) (lf 9298140900131284402234) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 141303753916466) (lf 67626341195803) (lf 67626341195803)) (node (lf 69826975227999) (lf 8781596013080202592270) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3020234789) (lf 7600896313666168111132) (lf 1126015363751706706) (lf 3020234789)) (node (lf 119310502125765) (lf 725157614459142152) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587343) (lf 630578721870413832) (lf 17114587343) (lf 17114587343)) (node (lf 3473695) (lf 135247849947156) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 11074117765) (lf 3424565) (lf 7231871356900223533078) (lf 11074117765)) (node (lf 10920724719606218129416) (lf 9371909845535072895004) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129206509478091) (lf 1157560353292206088) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810593) (lf 74770146295816) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 3342711) (lf 9076689881661633511450) (lf 112711552966797)) (node (lf 7583703057) (lf 9297942734051098345516) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 141300398063636) (lf 7583965261) (lf 7583965261)) (node (lf 16175194321) (lf 9076680864566774104072) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 5756068777307456864272) (lf 882796790993535014) (lf 47832447000599)) (node (lf 12416622761) (lf 9298140896832749518900) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 891802896977936420) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 7305604285601620901902) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 6198817663272125448220) (lf 7453376426261984362564) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9298276018015710412876) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 1157555959406379078) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 1125984577425457172) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 7748515298953851863062) (lf 22541666230281)) (node (lf 12550791341) (lf 6862999530218191224862) (lf 12550791341) (lf 12550791341)) (node (lf 59929625469003) (lf 1157532865769537548) (lf 59929625469003) (lf 59929625469003)) (node (lf 565285) (lf 9224047651573859532808) (lf 565285) (lf 565285))) (node (node (lf 113810124972175) (lf 3416479) (lf 747687705345048612) (lf 113810124972175)) (node (lf 31339638579237) (lf 9371873825534146887724) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618231379) (lf 738678859641421846) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566517) (lf 9002956938666584981512) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386419859607) (lf 8043618164838932889616) (lf 7453376409769309945894) (lf 963870386419859607)) (node (lf 16845889723) (lf 9150539923744552026166) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571222) (lf 882796797234806822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501134042) (lf 7305658328797149446158) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86440483642843358226989070) (lf 6862945485923151052828) (lf 9224317900536851087428) (lf 86440483642843358226989070)) (node (lf 1614019) (lf 8855419056655101018196) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 115459526328402) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 91266713174036) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652559497) (lf 3227987) (lf 738675004639838234) (lf 900812294652559497)) (node (lf 59926403915789) (lf 9150422816960100646942) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 1157515273717448718) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389533805) (lf 7453223270889304653832) (lf 8389533805) (lf 8389533805))) (node (node (lf 44533509398537) (lf 981891931620196380) (lf 7748515306650433257508) (lf 44533509398537)) (node (lf 1098981675520925860) (lf 8855355985369596788782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206034056095482002) (lf 1071945232067444758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511255) (lf 7748371178268217606156) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269787) (lf 9297861658262689251352) (lf 9076743931454231822374) (lf 1269787)) (node (lf 12685058221) (lf 9298077849736501100602) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 141300398063666) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 882783599538503694) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843072142) (lf 8043591149838238384156) (lf 1107994367904022598) (lf 8191210140627843072142)) (node (lf 1630279) (lf 9372081016405773746266) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 1157562559160598638) (lf 8523604055) (lf 8523604055)) (node (lf 3244315) (lf 1107994367903711252) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1207006483456327693) (lf 3514795) (lf 9002758790178584969242) (lf 1207006483456327693)) (node (lf 131403519221927) (lf 8855419026968287068190) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 1157559254183215118) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090799) (lf 9224119709167897591816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 981891933633462330) (lf 9002920925262728740900) (lf 10403111059)) (node (lf 1107989974287311014) (lf 9297978767246163886132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834406084) (lf 1157533966220705818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028513516011702) (lf 738668406630416398) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102815008776339) (lf 7527091320773662916632) (lf 1107993268392067122) (lf 102815008776339)) (node (lf 12819325111) (lf 9372026963314640552008) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 1157536168062566468) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186097745982) (lf 1107963581578444814) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517145063557) (lf 8855274910680699322396) (lf 1126035154961088620) (lf 99517145063557)) (node (lf 14564270279) (lf 1157507576733286408) (lf 14564270279) (lf 14564270279)) (node (lf 778329) (lf 5682236760618164142088) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 6051225692985136201750) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 122889) (lf 3522871) (lf 747680008763654166) (lf 122889)) (node (lf 11342766245) (lf 9371927859933582409756) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 1157503178955145228) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105553) (lf 945830694041583624) (lf 2105553) (lf 2105553))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 9002920919765170602010) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 8855247897879028072492) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 141301337702420) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 891787500258377736) (lf 16846332147) (lf 16846332147))) (node (node (lf 100615582834835) (lf 6641530507245635469328) (lf 91266713272358) (lf 100615582834835)) (node (lf 16711622825) (lf 9372080995515052818484) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 1157540563961659428) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243499579) (lf 738668407570071566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 846764701413228684) (lf 6715326497336932417564) (lf 9002902928456405270596) (lf 846764701413228684)) (node (lf 2105535) (lf 8855401038958056620110) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675162) (lf 1157560357452955718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 891802890870751252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499205) (lf 3162443) (lf 9224254824853300346902) (lf 110510650499205)) (node (lf 15772115117) (lf 7527091324072197799966) (lf 15772115117) (lf 15772115117)) (node (lf 100344827939109294114897932) (lf 141296640294924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711753897) (lf 7231817306008113594376) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198828687) (lf 3539325) (lf 9224119724561060380708) (lf 113811198828687)) (node (lf 64324987412517) (lf 8855419034664868462636) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 88520752775190) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1107960283043561480) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759301641) (lf 8043708236831480463376) (lf 9002902911963730853926) (lf 31337759301641)) (node (lf 4094124085) (lf 9298122883533751631926) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 909818394999078950) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 8781397854696597929998) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614550765582) (lf 8043555121041219354652) (lf 1126007667170312260) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 9298276022413756923988) (lf 1613893) (lf 1613893)) (node (lf 16980353243) (lf 1157560358258262098) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 1125991174495322132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624254603) (lf 3391829) (lf 7748371185964799000602) (lf 13624254603)) (node (lf 12684992677) (lf 7600977379558972555294) (lf 12684992677) (lf 12684992677)) (node (lf 43435743043599) (lf 141296774037518) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 9002749773083725561864) (lf 8389501005) (lf 8389501005))) (node (node (lf 82209907429036952849055752) (lf 981891932425502760) (lf 9076680879959936892964) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 9150512897748741242926) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 1107974029086474262) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684412239320891446) (lf 7231871351402665394188) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50031738740763) (lf 7526983234382605828120) (lf 1107976775717978150) (lf 50031738740763)) (node (lf 16980091053) (lf 9298086856935755857978) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 141300800766002) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 7453376396575170412558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270361) (lf 6863008536317934354460) (lf 1071967769371443274) (lf 270361)) (node (lf 963883583378350274) (lf 88520216551438) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523603999) (lf 1126035157578367094) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 1071967769371164692) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112709673787531) (lf 3260783) (lf 891797393312727066) (lf 112709673787531)) (node (lf 12819226767) (lf 9150666011339979096094) (lf 12819226767) (lf 12819226767)) (node (lf 131406606491847) (lf 1157562552718147598) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 945830694041829384) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 1144026468625399884) (lf 8781596025174830497828) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 9297996781644673400884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269653364932) (lf 141297579819034) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440393817) (lf 1107963581577723918) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073901723) (lf 8043699234030272217112) (lf 108858899480626) (lf 120409073901723)) (node (lf 12819292335) (lf 9298086866831360507980) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 1157555959272161348) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099734106334) (lf 747680004065902612) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 98967322140804) (lf 8043681221830785957916) (lf 98967322140804) (lf 98967322140804)) (node (lf 114912455598217) (lf 747686057956655112) (lf 114912455598217) (lf 114912455598217)) (node (lf 729169) (lf 7231763262812585050120) (lf 729169) (lf 729169)) (node (lf 3506473) (lf 9002704744784033169430) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 1204363) (lf 3162419) (lf 7453223278585886048278) (lf 1204363)) (node (lf 100067236446375) (lf 9298077833243826683932) (lf 100067236446375) (lf 100067236446375)) (node (lf 7969930299079227113608) (lf 891801246032773128) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827033) (lf 9002650693891923230728) (lf 1827033) (lf 1827033))) (node (node (lf 112709673787525) (lf 3457393) (lf 7748515301152875118618) (lf 112709673787525)) (node (lf 131404458745999) (lf 8043618178033072422952) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 90170758299668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788145326) (lf 1125974681821003784) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1243039680132481045) (lf 1117009268907638868) (lf 1098968476817391652) (lf 1243039680132481045)) (node (lf 3825541145) (lf 7822347327737772490804) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 1157560354500165658) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 7305586271203111387150) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618172539944263818) (lf 9371909843336049639448) (lf 111057922768946) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 9298122895628379537484) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 909835987185123398) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 82470620020756) (lf 1056895) (lf 1056895)))) (node (node (node (lf 319503) (lf 3473729) (lf 882787994900512790) (lf 319503)) (node (lf 97318121808009) (lf 6862945487022662680606) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 1157509776025010188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990851) (lf 6124994647185017716744) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3219847) (lf 1107970178648211482) (lf 25840603766799)) (node (lf 16174686377) (lf 7896125292435443646508) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 141303619682324) (lf 14027432137) (lf 14027432137)) (node (lf 1126035163149394130) (lf 909801898767892488) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 100615985488019) (lf 6862900443329807499280) (lf 7453367402570055188518) (lf 100615985488019)) (node (lf 67624193450035) (lf 8855355989767643299894) (lf 67624193450035) (lf 67624193450035)) (node (lf 118211661586583) (lf 1157559255659610148) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140459) (lf 738668411462385678) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 17044242358287) (lf 7822131141761518780444) (lf 9002920942854914785348) (lf 17044242358287)) (node (lf 1515697) (lf 9150566958536455831630) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 141300801044554) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 1107975676205760532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 9002956946363166375958) (lf 110511187435657)) (node (lf 15772115083) (lf 7379535385880762466334) (lf 15772115083) (lf 15772115083)) (node (lf 121509793849485) (lf 88520215658510) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549610152) (lf 9002704737087451774984) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 927837191354310794) (lf 3506559) (lf 90167201644580) (lf 927837191354310794)) (node (lf 134702591025317) (lf 7600869301964008489006) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361377491) (lf 1157533965952270358) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 738667307118788620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119307280507017) (lf 9372026932528314974224) (lf 8781559997477323096102) (lf 119307280507017)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 141298385125414) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019293) (lf 891790796242960398) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 7822203199355556839452) (lf 909835983628353606) (lf 122606218076303)) (node (lf 112713432342661) (lf 9372026971011221946454) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 135250735710316) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 107759387836436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624369291) (lf 3359067) (lf 9224110711864247484442) (lf 13624369291)) (node (lf 846773498580074636) (lf 9371864810638310735902) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967755) (lf 1157536164438687758) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 7305658325498614562824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 981891933230809140) (lf 8781541981979301953572) (lf 114908697059465)) (node (lf 101717107859607) (lf 9372026949020989390894) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 1157515274522755098) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 9224119711366920847372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 87421711769747) (lf 9371720692151699734552) (lf 9224480013630762303526) (lf 87421711769747)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 130852689133618) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243728991) (lf 8781559984283183562766) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1319057) (lf 9371765730346996776988) (lf 9076897073632771997770) (lf 1319057)) (node (lf 40136939708425) (lf 137449759055994) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 7231754255613330292744) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 1126015363751493652) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9463472261) (lf 3309875) (lf 9002749780780306956310) (lf 9463472261)) (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 1157555955245629448) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810649) (lf 693629111150739464) (lf 1810649) (lf 1810649))) (node (node (lf 95118293049477) (lf 3211639) (lf 7748524308352129875994) (lf 95118293049477)) (node (lf 7583703085) (lf 9372080988917983051816) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 10804936724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242032) (lf 882780301003620360) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 30238650343447) (lf 1144034165206794330) (lf 9076870031144286797860) (lf 30238650343447)) (node (lf 12416639145) (lf 9150539922645040398388) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 90170758414372) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114393) (lf 9002686725987477143566) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944730714125) (lf 9298275989428408090648) (lf 134148204101682) (lf 15944730714125)) (node (lf 499761) (lf 9150666036628746534988) (lf 499761) (lf 499761)) (node (lf 138003676356763) (lf 108862456561734) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 891797393312530452) (lf 2105599) (lf 2105599)))) (node (node (node (lf 581671) (lf 3178821) (lf 1071939182068645910) (lf 581671)) (node (lf 11342749833) (lf 8043555122140730982430) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921869) (lf 1157516373094875148) (lf 44535388921869) (lf 44535388921869)) (node (lf 892965) (lf 7453160220494521352200) (lf 892965) (lf 892965))) (node (node (lf 43433863667727) (lf 3342715) (lf 7305658340891777351716) (lf 43433863667727)) (node (lf 168229171789875) (lf 9371864818334892130348) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 141304022384660) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 9224281838754483224584) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003801809042) (lf 7822230214356251344912) (lf 9002893904764476096550) (lf 819742003801809042)) (node (lf 16845873339) (lf 8043708257722201391158) (lf 16845873339) (lf 16845873339)) (node (lf 135804116066455) (lf 1157562554194542628) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578660539) (lf 9224110705267177717774) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 9150296715071022415900) (lf 8781596042767016542276) (lf 52228882915343)) (node (lf 2105521) (lf 9372026966613175435342) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 1107996569813041226) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 891803990382395412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900803498022609028) (lf 3359055) (lf 1107967979624955926) (lf 900803498022609028)) (node (lf 128655344107658) (lf 7896044219945569435678) (lf 128655344107658) (lf 128655344107658)) (node (lf 8117504253868195217548) (lf 725164211931660302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250187) (lf 738665109035188232) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 878288799225069596) (lf 1125990074983792676) (lf 26939175854089)) (node (lf 134153036562613) (lf 9297996778346138517550) (lf 134153036562613) (lf 134153036562613)) (node (lf 8043744303020015894674) (lf 1157540563022135318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513849524) (lf 6125057699778824273932) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878685320454294) (lf 6641530511643681980440) (lf 945847188461338662) (lf 972878685320454294)) (node (lf 12685107373) (lf 9372080996614564446262) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 1157560355305472038) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 7305793436785970806798) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191075032088930599054) (lf 7527082315773431414812) (lf 9224317901636362715206) (lf 8191075032088930599054)) (node (lf 918844288368394372) (lf 9298239996915272777818) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6376087631) (lf 1157559260625666158) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 108858899480596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 7748380193164053757978) (lf 42333143965709)) (node (lf 11879702671) (lf 8043735266125826129950) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967695) (lf 141296774512654) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740299874350) (lf 8781397851398063046664) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850316) (lf 963877534855512118) (lf 7748542328248197529636) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 7822239241346715402292) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 141297579343898) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 891789699281633292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407060603027) (lf 8043591147639215128600) (lf 107759387836466) (lf 120407060603027)) (node (lf 4228243487) (lf 9371927876426256826426) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 141304022384690) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634747998) (lf 9076743918260092289038) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1315079681447624741) (lf 7822257242551085383708) (lf 9224444009022999085138) (lf 1315079681447624741)) (node (lf 13490512069) (lf 88519813005320) (lf 13490512069) (lf 13490512069)) (node (lf 14966972575) (lf 9002641686692668473352) (lf 14966972575) (lf 14966972575)) (node (lf 3490079) (lf 137447141638164) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13221601413) (lf 3359031) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 97318121824421) (lf 8855419025868775440412) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455051) (lf 1125988426656464904) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 882780298318872584) (lf 1777873) (lf 1777873))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 9224263834251578359834) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 9371729710346070769708) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 108862456250388) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 9224254817156718952456) (lf 16174948529) (lf 16174948529))) (node (node (lf 3691241495) (lf 7822104113566684741648) (lf 891803990382493734) (lf 3691241495)) (node (lf 12416622745) (lf 9298239976024551850036) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 1157533966891794468) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 693632415188598798) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736230924) (lf 6346391615862070296604) (lf 7748524331441874059332) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 9372062994310682837068) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 1098987171535028294) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 747687700647411732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3260743) (lf 882787997585014806) (lf 40133852274697)) (node (lf 11745468555) (lf 7822230222052832739358) (lf 11745468555) (lf 11745468555)) (node (lf 59928551710733) (lf 1157536164304470028) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081609) (lf 6051225685288554807304) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198713999) (lf 3441021) (lf 8781397866791225835556) (lf 113811198713999)) (node (lf 31339638579221) (lf 8043735273822407524396) (lf 31339638579221) (lf 31339638579221)) (node (lf 185823237144659) (lf 1157515274254319638) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329169461) (lf 9076743914961557405704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419851410) (lf 7896125277042280857616) (lf 7748524314949199642662) (lf 963870386419851410)) (node (lf 138001528610971) (lf 9371900852629469298742) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076770979996205891734) (lf 1157532867514368038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501134010) (lf 7453232281387094294542) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664234464075638292494) (lf 8043537106642709839900) (lf 1071964470836559940) (lf 86441664234464075638292494)) (node (lf 1630403) (lf 9150566961834990714964) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 141301337915474) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 1071947978161569812) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597722763) (lf 3277139) (lf 7231862351899992031258) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 9297996769550045495326) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989720716) (lf 747686058359308302) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930637) (lf 7748371176069194350600) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907356971112272592904) (lf 878304192522305566) (lf 882795694166409252) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 9298077843139431333934) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1157555956185153558) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 738667311950757900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 9371648634557661675544) (lf 9224317884044176670758) (lf 32437673631771)) (node (lf 12685058205) (lf 9371864826031473524794) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 108862456250418) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245789) (lf 8781532962685419290638) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 8855247889082935050268) (lf 1126008766681940038) (lf 1318945)) (node (lf 5839118407) (lf 9372063014101892137072) (lf 5839118407) (lf 5839118407)) (node (lf 6376054815) (lf 1108019659557224564) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 1126008766681628692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1207006484530069517) (lf 3539297) (lf 9076545766473557393434) (lf 1207006484530069517)) (node (lf 12819226791) (lf 9150566932148176764958) (lf 12819226791) (lf 12819226791)) (node (lf 131406606491851) (lf 1107974028549603342) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 882780298319118344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 981894683016511560) (lf 9076707901557701165092) (lf 14161207443)) (node (lf 1107989974287310998) (lf 9371765743541136310324) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 990910679573217476) (lf 1157536165243994138) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371592886) (lf 747675606019375118) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407194820755) (lf 9371765728147973521432) (lf 1126007667169984562) (lf 120407194820755)) (node (lf 12819325103) (lf 9372081006510169096264) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 945863684692525124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711701987074490430) (lf 1125977980356362254) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 99517413499013) (lf 9150422815860589019164) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125705) (lf 725164211529007112) (lf 119310502125705) (lf 119310502125705)) (node (lf 778321) (lf 6051171642093026263048) (lf 778321) (lf 778321)) (node (lf 3326247) (lf 6125012669280108625942) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 188425) (lf 3350935) (lf 8781397859094644441110) (lf 188425)) (node (lf 11879653543) (lf 9372026939125384740892) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478226456770) (lf 141296639574028) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1712289) (lf 74774038609928) (lf 1712289) (lf 1712289))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 945840591391571994) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 7527091331768779194412) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 10805411860) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 9002902895471056437256) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 6862891436130552741904) (lf 1098969576328544294) (lf 118207768879251)) (node (lf 16711622809) (lf 8043618185729653817398) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 90170758889508) (lf 122609976631495) (lf 122609976631495)) (node (lf 13946306041455445753914) (lf 7231862345302922264590) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 990895282853224602) (lf 6862900449926877265948) (lf 9076689904751377694788) (lf 990895282853224602)) (node (lf 1548473) (lf 9150548944137946316878) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029609626) (lf 1126008769299300422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 909817289648668692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325701) (lf 3195211) (lf 891795196839772182) (lf 92919001325701)) (node (lf 15772000395) (lf 8043600158137004769310) (lf 15772000395) (lf 15772000395)) (node (lf 114912724082885) (lf 1098966829160628236) (lf 114912724082885) (lf 114912724082885)) (node (lf 16644964552) (lf 7305604282303086018568) (lf 16644964552) (lf 16644964552))) (node (node (lf 783713206245908618) (lf 3359103) (lf 882795691481907236) (lf 783713206245908618)) (node (lf 64324987412501) (lf 9298140892434703007788) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605092925651) (lf 141297310908438) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576181) (lf 1125974681821478920) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210772) (lf 9150512881256066826256) (lf 9076689888258703278118) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 9371909859828724056118) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 1157536166049300518) (lf 5973401625) (lf 5973401625)) (node (lf 9372076526007534436538) (lf 9002758783581515202574) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 87421577519247) (lf 8855211860285916020764) (lf 9224444001326417690692) (lf 87421577519247)) (node (lf 5167980613) (lf 9372081013107238862932) (lf 5167980613) (lf 5167980613)) (node (lf 14832853149) (lf 1157562557281550418) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 108856349179924) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403045515) (lf 3424597) (lf 738675008532152346) (lf 10403045515)) (node (lf 11611185293) (lf 7822338308443889827870) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556239) (lf 882794047180668942) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389500973) (lf 9076536749378697986056) (lf 8389500973) (lf 8389500973))) (node (node (lf 79724190736521) (lf 954870334929666092) (lf 9224254832549881741348) (lf 79724190736521)) (node (lf 65424633258007) (lf 9298086850338686091310) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1157560354231730198) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537855774774) (lf 7305658327697637818380) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1270046982769180699) (lf 7822131139562495524888) (lf 1125991174495895590) (lf 1270046982769180699)) (node (lf 16980091037) (lf 9371873833230728282170) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 115459526115378) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 7748524301755060109326) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270353) (lf 7527091322972686172188) (lf 1098989367538319434) (lf 270353)) (node (lf 113263121064130) (lf 141301337702433) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070935) (lf 1157562559697469558) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 1107996566926999572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 95118293049483) (lf 3285391) (lf 84669643505690) (lf 95118293049483)) (node (lf 16040583343) (lf 9372026940224896368670) (lf 16040583343) (lf 16040583343)) (node (lf 122609439662223) (lf 88520752545812) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 74774038855688) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190542357) (lf 981897981551394894) (lf 9002956954059747770404) (lf 46731190542357)) (node (lf 3825655833) (lf 7822338320538517733428) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 1157555956453589018) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440393785) (lf 6051207674188580175886) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073868947) (lf 8855355973274968883224) (lf 1071965570347876402) (lf 120409073868947)) (node (lf 12819292319) (lf 7896161338824648720460) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 1098986072023400516) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 882787994900283412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98967590576260) (lf 7600977378459460927516) (lf 98967590576260) (lf 98967590576260)) (node (lf 14564270277) (lf 1157516372826439688) (lf 14564270277) (lf 14564270277)) (node (lf 1056857) (lf 7305550239107557474312) (lf 1056857) (lf 1056857)) (node (lf 3375405) (lf 6125057705276382412822) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p39645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x329a972d25911314b8e30983b1074a068a970c2bb1ad54b7e032800ca5bb0e941ce879906754b6e6d0845b1ba94b6602f818aa5af06fc0c152d58a4e4b2a969c0f900be0032968c56f09714b3e3c785ed0c4105e61bc817903a54b363c5853d0b9a180a965c3b707c54ae625392b8a547182c3c792a2a5930e7430581d282db05c40b6800ca58f016404d52c583c6067a94cc603253221ba961c6030ee622fc43552c183c605bc0cf52bf877614ca95ec1e306a20dd41d952bb8d3a18a295cc3c5080d061e2a984f8830b061c0038184986b0ed425085e1256a4a9c31084130aa60f4a619cc33186a0eca95bc6a105ed4ad62dc85bb07a532266448c8707654ace3268682a563208c1c952a789424a9c31052af8826114a956c3b507a14a5e94b8392a5570ed41e952a98d361bca953c3ed090d4a961db800ca547121c246864b0d054a8610f82faa53f1a84378529d8f4a21da94dc20505e54a6638188738f3e226a426c8b510b91e8e3d188730c0520162d9866104ae10f4402887510994a5e41088bf918222fa94ac4130b354a4e881857121f14a4625c928f82ca30ae42a87d591221f52614c29f06aa07c46158c29076534b66968d2f07654a360f281510c320eca40ac63d0d911f860cb82c50fc2227440a528b8d4218a2944c69d24a54a1e0f883550599052e0f2814a839b07840e65285a22618ac88552838c5643c20a8c1e502a14a061da8628a4ff103c93ec84110a949ee3ec927990d222b293bc6530c5149d63268628a4e70ee432984268f2f20cc3cb9271907e1032937c6490c510f761db83dc8eef1e1c2ec8776a4bb1e1c3bb5259916a1f7a92bc78d0d220e4c4438889104d491645a8882a4872154454c891115148fe02d825f012d21864608860909f230442752078f2a1e443c78bb30cce2eb28fdc6130c160ec41ce81770b3a03dc0e84cef8c3a184c006801318eb003c22b4b47875e0e9400c801704cd2d1630e83b1075e02340774b358d46490a565c05724891fde0d281648f371e6c3fb4a41804e31aa42cc527026d1e663cc86490f2a1e3c34087990c921e543c8878f10b21cd434e86830502009c452cc750c5631ba42cc79910b211ec239923690b31e6432486130c1649242cd4841912221023ccc7910f1e194491f873b0e6a189c34e86a10d4a229493786130c3213d41ce820107560bd41918a4115961e643188d828f331e4c3c789e505ba203c3cc88590c562cd46bd4acb84020e741d582f51bb20b745654a419af218c46dd48a5914a47ec6dd48a58646229442c8799101e29043158dc913ca3592520cd6b1bb2279616e82b0914b27944528d6b05ba3762452c8a505ba495a4f2c32324e20e7410083ab05ea49644f284b7159629044524acba4ba3712564cd5d0ae233ba520c2b110121e5c44786b10db927961d282010c260ec45658069084a109c22281a1148227949038d0294831e4c3c78b410daa2d124f2c7950f260ebc1ce84b524e61b545a389e50cce05645648a41017a0a22939c78f0c32184c27c8b3695971e543c8878f24e6498436a8b4516922ccc5a78669159608d455086591b4e15c467e52738a0218743059275090949c6100839d07560bd46b48db91b9e374416e82b11012203c3cb8799111e216493892730a02141c6ca927587de0f82939cdb91ba21e543c987910c32182c36e84b70d5a2cf431f83ef0a6149c66dc8dcf0f261e3c30c861309ea35f459ac4db096e2cd436a8b36a4df35ac3188d54a47f1944309860b2496166c1dc923f0c521a74936c8a51ad549ae1dc8017088a0f4a417c82f10a122963158d648f7f22943df5269831e058a933c2dd24cb141c92852638d5e1ab492fc2af249e12e292ac86910b1215e43f8856a47f492c92a869d0d4248fc6dd925f005e3632930c7950f261e3c5a68b470cca2cc292fc7950f2618c46bc925b87de18fa91fd25b247e3714100839d07560bd492ecdd90f2a1e4c3c886190c1618b46c0863f07de14c46cc85071672195459e523f8f2a1e4c31586311af618fc1f7923ea4b70b7492ccdd924af18ac6e45255a496184c305859b0772494e3288628a4a312ec158924f90b221a4407524d9bb2136c6c1524b8ca249261dd92478d4a18a2922c0170019490e3c9878f07560e7437886f30a520bca920c62b1ad52bce0808ca695db1e543c88aed15e6195c57a523f805e485a91ec62b19b548ee30c8613003213fa91cc18f021148de013802f18c548d616d8cdea467201c3f9c8a50fe548c63c9879107560e94917c2cb0d9548b615f82aea4571f4c3d4c8a50f51203643f880c976300bc6c44ae58db22ec254ac7950f222b9454a522990d22112913c431081d20be452882ea44b18b46be52238f261e3c29286f0a443015c06f80c2a43f1e543c9863ea43b0f142264ae58f2a1e4432d866115c9486e10782029aeb18b46ba4a95952a195c54952198c5637628ffd1ff1b9d485e56e8d98a42b0954909c4372423063c03c520f801e483602b800ca4171e543c983af075618b43178d130c7e19042018232a413229c41952078c5633f256fccff1b5615c46dc4add8c563642563c7930f222b1c56e86af15bd48165d586671749480e31286232403149c26a51ff8c5637028fec65b0cc22f3a8fdc62b1b6d47e6015802f198d1fd645387f4a3ef1e543c7827b0d05) (q (ReplayFast.packedGroup 6 0x1e7440081b3160a07c455786590692095a0d9c78f0586012c4c1804912761e4c5cb879117321abc0d942c38f1e1e4c5cb879117320eac1d282c30d521abc1678b04858724cc00a806b03d21e4c3c78b970f222e6430e861907620ebc1d582c3127603c402b83271412027c2db834b03e22c1418285f301fa2d322f9c1db0fc10c9e30e83af076203c4051893300d607a43c7879117321e545c987850c32184c1d583a501122abc147865906922f8460682570ffe200c3d387a10fce22e40a98ca1033e1d544c1813b02aa17cc66981b7037e299a161c933002a184c1d883a501920b0c0f880a1013601640cf42c38f1e18641d883ab160a2d340d9c7930f1e2e5c182879117320d143ca8b93052a077c499801503d21e1430983b1074a15240d980fd1412067c984879d102622cc1618327072620943cf889b0e090c9e3c7879117321e1447e8a6702d205ac5ab8b8d064e16ac3a848fd8f1e23f41b2816d16ad4c263c9878f172e0c1497ec785058b226438241b38f261e3c5cb8549060a1e445cc83450f2a2e4c24e829503be24cc03581e90f0a182c1d8839d058a204c3ce87b50f92208c06c813f0726028c08581b303aa299a8fbc64d23ed4bee30e83b1075e012407949338f1e184c1d883a525ea24cc0d18a08a5eb1e543c98640969b054c4c149338f1e2d34582879117321e545c9861d07620ebc0f881f5045e2abc079893312754bce3ca8793043a19025a6c7930f1e2e5c3c88b990f2a0eac1ce82b30d5e2d346e286cb1aca1a6c3208dc9043a2d265a48d46969b1e3c3c88b990f2a19545c94b4985ea2cfe16e838e966f1f7c45a87c896671e844434b2b87560e9435482d495ef152497d4a85875e0e9454281f71543003c1334a858c3a0ec41d7800d148a07c4028807b00c203ba522c3af074a279e02d826692670634129865900da028461e48f38f2a1e4c320804b0c7d212e3c9878f0de51a3e08080ff13b516be007800c878307a416a438fa43e1e3c3c98b4d0f2a2d243c88b4f11e616bc5958657071e2cdc3568dc5087a0f046bd443d8f261e441d583a50da20f4c00c82ca871f279c1de878f0f2a2d242d78b2b092a1e445a786570b661e4c5a6878507560e94347806b087a2124425879d0f42220c45c8693071e0a3c149875515422a1435486af15ee07c416a468f8f1e16bc595868f006218741d883af01e64c2449949e78d1e00c430c861d080e1e3c3ca8b490f222d3c2d78b2b0cae184c1d883ab1942054c27b89770276334c07b8527026516be2d789e71b8a29143c787930f2218643058b370d921a6c34f8dc91b6e2ccc6bd83ef1b2214c42838b3e966713746504a458b5e279c6e2868f00621e3c479861d0c32184c1d883ab078a4ae42268ca102a613dc4bb869f027618a4669841525a9279e3c78793169a1e445a786190c261aa43568b37078a13fa2d7c68f00621e3c3ca8b490f222d3c30e86190c26196498a8aa125e624cc2d7845700d602544f392fd166e4bd45998a44a5eb1a3c018878f0f262d3430c83b10756152497a4a458f221e3c5a7834b0b6e1e545a4849d052a077c3c98b4d0f0a0ec452252fd8f221e3c5a7834b0b6e1e545a4849d052a077c3c98b4d0f0a0ec43568541148b1c1444c889b0f3a1e7c3ef87b710de065406c860302aa06bc05192c9148916be3c7879516921e445a7865915424c5434780310f262d343c286190c260ec41d583a5077a0f1459b86ad0a8216bc38288990f3a2174272815312ee03fc97e53098f1e1e545a48791169e195c61e806f25c6279a982c06700191a3e3c78793169a1e545a48791169e23cc30e86190c261a3c32c865715422cac98a930f2616113422b805d00d6023404a893313ce077c14a85b706964c143da879d0fbe06540cb930909ee14f42a48b3f12ee1304677930ca62b1e3c3c98b4d0c320ec41d5830b262a4bd2987c78f0f262d3459b85410f222d3c356879516921a3c32b8b2b0cb22a843c283af074a1c1444d879f0f6e4c3c9798c1312660a54368930526274bac133530f8f1e1e4c5a68b370a821e445a786ad0f0a1c1444d879f0f6e1e545a4868f0cae2cac32c8aa10c3a184c98793050806115a982c06b011a24cc0ef93048d1f1e3c3c98b4d0f2a2d243c88b4f0f0a30341fc8403261e1a3c442879f11364c549898b370d5a150438253138f1e1e4c5a68c0d262a0fe4201879516924c3c34788850f3e1fe46bd93130a9225dc0258a850c6a085298ac30906162a140258976a62730341fc84030f1e1e545a4930f0d1e22143cf889b0f262d343c286190c264c463828b338d5213fa347c78f0f2a2d243c2861d0c26182c349868f092a124424e866316562ccc499845701be1232987c293052a2a140248932a61b18641d883ab02a54c2e3c7879516921e445a783c51656195c2018c0ca61305543c78793169a1e545a48791169e1e1430e86190c260ec41d284ff033e1aa44f3870525f6063c44d86590cae1e7c5508b2b0f6e115c0468933260f0a54982c49d01b94c0e2ba8da4a6030a5424e8692a5ff0d143aa52fd93ce02540d152fb869616dc382875525f3226497bc8b511654bd60a98976a5e718741d883af011a03ca978c69f0c511f463d287d0a5df0254971404380860032976c3a507560b3a975c1f10c814ba63ca863ea5cf1abc970cd2725c2) (ReplayFast.packedGroup 6 0x2f5c1d583a5073a0b6449d82f7024e003400a801705962c6435782c325c124ee16c930d04221e3c3ca932d131a244430583b107560e941ce82f103aa24ec0068acb002a003c16591930d46488c53352e5a64a36628c9c7930f221864309868f09ee1b4249dc78f0f2a0e7430583b105b2084417881d102aa1b4c3c98bd7265a2634185854903ba01ac3c88bd90f0a212c07c8a1f0d1e16dc1a586a9032a4b9438042d98f1e1e54996898d0f260b64379869b0d461a3e3c8878f0f2a2f643c98bd70c32184c1d583a5059e13e449d42d9871e4c343c787930f2a2f5c996898d061615240ee806b0f222f64488861307620eac1d2868f001a0054007801705962c64357933702160b640cf8817943e16dc07e8197166e04fa16cc10b0f221e3c3ca8bd9074a4c34488868f001a0eac00a82cb16320d1440b800f0f262f5c996898d061615240ee87850c3a0ec41d781bf01e2251c8c9813f192231245f887cb05b2033c3cf933d904a0e4a8c9c7950f1e1e4c5eb930d12221a3c00688170db22f1c1d283ab002a0b2c58c8017265a26343c88bd90c32184c07e8101143e2eec047809102d205ac27b84bf03662dc45e88739155e1c6c1559192a66f0b0c66d8c130276329a347c78f0f261e545eb86190c160ec41ce868f0db22f1c094853501f20742986c3b100ae4c32347c78f0f2a4cb44c686190c161a3c07a80f919be14d49a0468f8c160ec41ce868f03a1212e30983b1074a059c0cf48179ada1e543c783ab074a00541658d2b19560aec58c468f82160844100878f0f261e545eb932d131a0c2c2a4879117b21e1430983b1074a0e74347819f0d52287c38085b70696225c44c87a70f3a205c45982e50ea20d8438a880386762dc2108c7950f1e24443c98bd7267a084402d800d01ea200c53f812702520e3c5e386f70db2341c6a78d6d0f324b746ef832b16e1200e3c7879504224cf4488805b001a4cb44c6868f0d521e4c5eb830b0a921e1440182c58f3a0b12401c7910f1e1e545ec83a504224cf4488805b001a03d430983b1033e287c1a585b7265a263434786a901ee077403587850c161f7c45981950ea2056438a859d17a11a3e3c8878f0f2a2f643c98bd70c32184c1d883ab074a03dc07a82cf09f2067c58c8bbb0d1e1abc6534211a67a1e3c3ca932d131a24441d583a50422016c0068803059e0bee3ca87930f221e3c30c860b07560e7417d82f30d920e3c08a8bc70982212c29a48038f2a1e4c3c8878f16324cdc3c8878f0f2a2f643c98bd70d5e200a99bc6cb05f71e543c786190c160eac1ce869b0d3e0bec29a9336a68304545e3533f87560e9416a533d8f2a1e4c1d783ab002a003c1198640a3f313fc16a893b977624ec58c4211997608440138c4c97eb0fe431f421197ea4cb4108800f01be0fe4027421197ea016c65d87950f1e24443c98211002a097c006933d049e18fc1f791f925ba11d40bf9272a67b1e543c9865324b647e2959c7950f1e4aca8fccccb19a618743098cc3089a10c40d94bf5a3f232ea108cbf519761e543c783af075608cc65b821115194a8e3ca878f0c3a4a8c343533b83ba050c06e93398f9622743db5337978e04541c753358aea2f42996c44f266a207608587950f1e1e445ec879317ae1e1408d932d023e047407b80f514fe287c5e3838f0dee14f436c830106d6341c6de8d6d02b2055c9318b710e024b7445182e50f4a207299ad32f0f2a1e3c488933380b60032998c8c1102d4cbe30c83b10756003c0a9532d8c260ec41d2844f01ea067a227c3b1075618640a7441b8f2a1e3c30e861307620ebc1d2844f0836018c033841717a203bc0d092c9175e251c50f8a7f01520564628532b86161c040a1932991424c9e43a87cea64b304c1f38d80a647018c00641978696065a97fc6af25fd200e6b58d4d07560e7466d82f310051ee63e5889d10dd1e863d087b8a64323043f346b18f221e3c6e2879317b61ac45df531f82862cdc0cb531d8dbe4c6e404888f914e223a98cc7930f221e3c34d86f10de61b2c28082d705664c5e25b924f05594c566698d6507560e7417b8dc9261f0b7c1c74b578c32182c29a8b5716994c3602c92c897271e4c3c783ab073a0bcc17a869b0a5e1bc2522c3af074a099c522809896af1e543c9878f172501ee03d800c955f1e543c8878f155e2d5c5ec530b8c461b22984c6351a412d266b28dc907560e745a4524581e6251a91acd83086236c25f0c9910db2261a5cbc5330de12e4e5c6865717ae1b645e34b8d8f261e443c78bdb0db22f325abc65b15892abe3ca878f155d2d366b692351a9d2bce3ca87930c8d2abe32b86611581299e3ca87930c3a1864203863e94130eac1d2839d05ee081407a89838676094249dc6af15e506ce3ca878f17261e445cc86551aca06cc690878f12662c1415d8ca092670eac1d282ca91fb100c1e748138f2a1e4c112864090070b6c1c745f38f1e1e545c9879117320e941d781b304ce2abc32c8d21075632842f98d64900300ec01e86468fff1e943de47e18d5e03f465343278f26083c19345f385960aec58241b383664bd2193c7950c8106ce3c98795036618fa161c7930f22186430986cb0da21a7c27b4257851e19641a482570d26491440041b3926601ac0f4878f0f222e643ca8b93058600c4024893b03be0a5424e80dd0f6a))) (q (ReplayFast.packedGroup 6 0x2ee37686288173048c05c879d03721e543c789110c3a184c22b845302f201a405d8cef019a046c5dd83c516e902ee3c8878f0f2a2f6405c879d0fbe06e461180bb07560e9440e898d05964d0c58c417982f21e3c3ca81b9074a0ebc05d82671582184c30e812308a624441d8806d04aa251c65b80ef01e6194c0348cef049a093c07a827925ba34320bcc78f0f2a02ec05c879d11661e445ec834b0b6e1e4c5eb878525fe1d545958b18824702ec0dc87950f1e0ebc1d281b304ce2b045578073187902ee09180bb01721e7442e87910f1e1e545ec85b7037224443c98bd70c3a184c16c845708a60ef41e28bbb0d5a150427280ff131a05e40348cee85b3048c05d801101721e7430c861303660b6420b849706d213dc07b80f91902063c6594497882e02e43ce80bb02460b640d980110f1e1e540dc89110c32184c1d783ab074a0e746118c33187a10c427b8c3701ee106e034800c86d306e43ca878f122218741d883af00de0da220bc0bb0806048a1b4c94701de0c16030800c85b306cc00888b30f221e3c3ca8bd9069616dc488879317ae1e145dd86ad0a821d5418283d305b10c1642e87df0b6e076c0cb843909c90b660dc87950f1e24441d783ab074a0e7407f898d02f2011c006894700d201bc61b8431186505ee55781b282f30ec41d58619103a053a091c0bb045e2bca05dc7950f1e02e43ce80cd17761f7c09180bb0f1e1e541d883ab0c32054c4c680fd163218741d781b901e6251c5ba8af3023607c40368ac082471e3c3ca861d075e0ec40dc80f3128e1e445ec85b703b6184c0cb806f0be6115c1e28b7502431e3c3ca861d075e0ec40dc80f3128e18641d5815317e200dc4c640cd8f1e1e5430e83af076206e4079894710ba1f7c3c88bd90b6e076c3c98bd70c261ab42a080cf032e139403783bd0199033e3ca878f0c320ec41d580ff019d046e3c787950c3a0ebc1d881b901e6251c30c83ab17d600dc067c153131902ee979878f0f2a18741d783b1037203cc4a380b90f3a21243ef879117b20d2c2db81db0c26182c05d83bd078a06cc0378497032a30bc21d81550f321024622859f266902ee979878f0f2a18741d783b1037203cc4a386190c26101c05d806f019b115c2f940bb8c32184c1d883ab1846054c27b84ff01ee149c5c9813281731e443c7879517b20d2c0ed81b90f262f5c3c2861d0c32184c1d883af0f9222640668b19017226342a4830b028204fc01880ff01e62eec4a38035006e2a345ba80bb03d207c4560806d26220a341de83c50366125c40240bb8f0a0eac1d280ba817318641d883ab029e06e43c787930f2a18741d883af0172251c0798045008e191a05cc78f0f261e545eb80cf178e033458c812301720c2408d8a8c81731e3c3ca80cd1632033c5e3882303b61e443c7879517b20d2c3c288990f262f5c29e8123072621b430c83b107560e940a9811b0172004405dc2d50d521c1205cc3b1075618640a980c90f1e1e4c3ca8bd70a7a24443c283a500a202e400682d9059e1aa438040b98f1e1e4c3ca8bd70a7a1e445ec85b703b606e43c2861d0c1602e453f85d706de180c5738497092617cc5d7841b0176105c1f8848681731e543c7860b076204841c7836106d22dc457380b902f1046e1d883ab0c32054c018878f0f261e545eb853d10da1ed43c88bd90b6e076c4888785009600fc5ba849b0c064b3406d85d717a2028c53f811b259205ec00641238f2a1e3c1d583a505220a345468ac103e20b2a067c78f0f2a208c3c88bd90696076c3c98bd70f0a048c08f812514fe0e3c180836b07261e3c3ca87930c320ec41d58153019e0c144a380450c8d0c163ca878f12220a44146828b151a2b04573803f046e0032067c7950f1e011c025894705222a32066c8230fd21f243c8878f0f2a2f641a581db03721e4c5eb87850c3a0ec41d78305042226343d385f50a7a15145e38b75089e048c0928a7f071e0dac1c981bd014603bc4a380cf0f2a1e3c30c83ab071a0a440668a8d037a012c53f812302a1033e3c787950f262f5c3d3854516ea14f45e385f50f9208444c6830510461fa43c88bd90696076c0dc87851846048c0928a7f071e0dac1c981bd0522033c546804b17d51e9e3c787950f262f5c182879117b21abc97e468f8f0a1c1216cc78f0f261e545eb811f023a2f1c36c838e84230c140ed854901fa04fa0dcc7910f1e1e545ec879317ae01ac996898d03ba1524185821116321a3c40b868f12761e3c3ca82d914fe4cb44c681dd1222184c1d883a5033e055402c816d268200345b888b102de0d943d38bd10fce174c0dc53418f221e3c3ca8bd90f262f5c1088b190d5e0d1449d89110f0a01640b6800d16e205bc5e885ab0e361d42347c7910f1e1e545ec879317ae084458c86af12760b6453f932d131a0c2c2a4806b12221e141d5839d021604440878bc7071e0bdc36986ed0e0222643ce87df2686287c9a08059001a03e4365868ea68707742db80fd032d4d0630983b1074a067a3fdc8890ff54c7e0ee931e842308441d583a525e60b2a954c7930f1e4aa299bc7930f2213bc34f86c8a64b03d48fcc05900191f2e44e87ca92771e3c3ca932d131a0eac1d28015002e24ec8c9c2cb058524ee3c8878f0f2a2f643c98bd70c32184c1d583a523f10b6698687950f1e1e445ec89110f26) (q (ReplayFast.packedGroup 6 0x3d407c84170a6a17cc22b92eb0e651e7e1f880528e9f1e4c3c78be08e670edc3c987910da20f141f045b383ee0064161441781ea03e45ab42fba5e605e211ec11519bd048e1d2839d02460cec09183b70d3a1ccc34e87150d520edc11e80b90366125430983a5076206843c8878f0f0a2abc20b8a25138216cc3a7828f05f51cce30e861324ee114a11ec23d0c510b161628a1d13f605744d94123876e06e43ce87330f4a188c0918251049e187430983af074a0e74229826724e61a3c23992f305110b161628a5902b22dba091c613074a0ec40d080b90f221e3c0d984250f4e105c32b879f02451e9e05c87910f1e289450e89fb0e36195c6e647a58f3a1ccc30983a5076206843c7861d0d82194c22981b30f4a2abc67e84171b9a369c2ba8a1c8f4b1e4c3c886cb074a1e541d793128f3f2f540ad8b728f3b1e443c7869d0ca21cda399c6130c16167c329859d0e031a7c360c3b70c511a3e1db87930f22187430984750842109c31183df0d9215061e28456892f0edc07b869f240106e603081b8889f1e943f841b980ca06e4034861d075e0ec40778613074a06843c7845303662abc20b8c3d00e2249220bccfd187a063c65042fb91661e744418692837318743058069046e4acc24581b885b30fc402842c582b6055c53d41b9876e1e543c9864107be0fbc0bc81f1058505e61d783a504cd0336038892500e624aa038c06f00e2270205dc3b707de0f4205cc7950f1e184c1d883a5037202e40d18a1e817306e43c787950c3a0ec41d783ab074a0e7405c810b019a03cc9468947131a02ec0d9806f17d604ec60f40d3955e30f2067c3af074a07c413340bb8c3a06e405d861308a5033605d81b90c3a184c06684530be5033616281db0f221e3c3ca8bd90b6e0d2c01880cd1776033c0bc819505b226343c98bd70a920c2c06980fd163202e408581b9122218741d883af074a01bc0398947158203bc1338061002207c400682fb06d309e410442c58f221e3c3ca8bd90b6e0d2c01880cd1776033c16c898d0f262f5c2a4830b058a034a0bcc7910f1e1e545ec85b7069600c40668bbb019e0b644c6879317ae152418580d302f21aa4162c0fd25da2c620bcc7df0f3a22643c7879505b226343c98bd70a920c2c347412399ee10dc61340d383b6034a067c0bb0172042c3ca878f0c32184c30583b107560e740aa81d114fe055c0ac8b7117a2167c3998178819b02ec05c810b0f221e3c3ca8bd9069616dc3c98bd70f0a1864309860b07620eac1ce86ad0a8203340aa81d114fe05645e8859f0b361c542598751116e1e7c42f84e301fe048a066c78f0f261e545eb879117b202e4085834b0b6e18641d883ab058902ee05c810b0f221e3c3ca8bd9069616dc3c98bd70c320ec41d580bb02aa033401880cf17760b16091854103b60c2c07f80d382862cdc0c940cf819a02ec3ca878f019e2f442c980670172186430980d309ee1e543c789110237004c00640d38b26165c08587950f1e244430c86130c160ec41d5839d000647ec0a784f714fe26340878111071e2f1c17b85330dda18a41f88419079d033605d87950f1e033c5e885970172042c48883af07560e941ce928d131a03348fd8a7f021e04441c78bc705ee1bb493b40d1815231ba066c7950f1e03340688bba819b1e3c3c9879517ae0ebc1ce83a5075602e4085928d131a0c2c2a4879117b21e1435682c5019903463c787950176019c488800d0f1e1e541d7839d074a0eac05c810b251a263430e83b1037203cc4a380bb019e2f442c980d116ea2bcc01b8beb00da01bc56085f303e6046c5fd86351809034630c8613079213da067c7950f1e033c2e68bc70172042c30c860b0b9e2ebc1ce83b10ba629fc0ea84750a6602ec2af80f90ca602ec03381b90f2a1e3c488861d0c26109422b811b0019033e05d81550ca6034405c810b03721e543c7861907620eac0a78c1f019e2632068c0b902161e543c789110c320ec41d583a5029e263407e80ff16322eec16786c10c5102ee05c810b0f2a1e443c7860b07620eac1ce81d114fe02ec5e8815905b22634087838f01a2342432792b70e6903463c8878f0f2a2f641d2839d0e2a1c6c40140cf8f1e1e4c3ca8bd7061615243c88bd9069616dc0ed81b90f0a18741d883af03261f7c3ce87c910da050c301803101a6491205dc0b902161e3c3ca861907620eac091878f0f2a033c32980bb177603fc64240cf8f1e1e5448880d100d2033c00642d98172042c22741798176048e0a7898c81771e3c3ca839d0c1602e408583b103a229fc48886190222043c5e3838f097a02ec29a4121a5f21c02068c78f0f2a0e7430580b902160ec40e88a7f02ae2dc41d2833b0b2203ea067c78f0f2a0e7430580b902160ec40e88a7f0352076c3c88bd90f262f5c3c28619075603440908bbb0d5a15040a780cf131a00c408780ff26560e3c36982f682431e3c3ca839d0c16042c1d881d114fe1e4c3c886190c260eac1d2814f131a04445e384bd0b3a14d427c86a1245d034605c810b0f2a1e3c30c861307620eac0088019029e26340888bc7019e2eec25e84f6819f1e3c3c9879517ae0ec41d580b9021618640a7898d061618741d781b901e6251c3c88bd90696076c3c280cd019e1e7460f8bf1104603441c9411b8f2a1e3c00983c707962dd45dd80cf0241) (ReplayFast.packedGroup 6 0xec4078894b1226184c30583ab074a0e740a98bf1189232640cf8993006a10f49928a8f1946075464092a31502043c94d8b4e82f301043c8878f12260ec430c861307560e940a9819f1326016400680f9030e0b3c5df81011639048e07c91f8824301043c8878f07560e9451280ff01fa2efc58e83c505aa07c4050408b8f221e3c3c98bdb243e048c90f8293080612543c787910116252c0ef8031024221d43dd80db01ba05e44438889113e1e4c5ed8785064e2a3c025822f13261524147870482f301ac05c87910f1e1e1430e86130d221a4c21e81791ae104863c787910116252c90f8403092a0a4c018879317b602e43c287fd11161a4433181210402089454783090425022e90f8403052600c402087910f1e1e4c5ed83b10c3a0ebc0778049008e01ac5478993061207742a4808b03722efc1a38ac50112289407f849902860d0c3e78b1d10ea4cfc3fe81e904290d1e3c787911732010405c865b0d6106e602086190c2613fa045c7910f1e1e4c5ed854900d6010430c8613011a022c5628a25068e06e424cc0ff0b624c7a24ac03100821e443c7879317b602e41d8861d0c32184c1d785fd0bf6127424a894b173203bc0248047011a022c0358a8f13262b145128309068e4c7c07f81b8852702e43c8878f05260a545478049129510f63c8878f0c3a182c3318461091a2eca21dc0410f221e3c30c8613077a13840dc41218c3a182c1d7839d02410a3e02087910f1e1e4c5ed86190c260eac1d282d509fe2c743598bbe8423371469082c1194106e627f8bbe8243123414487910f1e2ecc05c8aeb0cd21e443c78bb30f2a2bac34380ab18e1033e43a87ba80e30a5424e80d880831aa43c8878f0f262f6c3ca87850762184c1d280710082487c09081a3144a06e44c9830b0a921c1444d889d0f6e033c97d8640819f076c01880b90f221e3c1d783a51296013414a849d045e033a0dcc8f300e1048603887910f1e04844798992824301ac03880310d521e443c7879317b602e43c281dd06161524382889b113a1edc0909307129504863c98071243e1e540248640808301c401886a90f221e3c3c98bdb122602e43ca87850762184c1d280030026003c16181a3144a076c0208b770c8e12642a2803f0076264c4a5830b052a1c1444d889d0f6e03740368a85158901063c8878f074a184c1d8800f034628940ed801100621aa43c98bdb01721e141d78041007a264c4a5830b0a920a5424e8705113622743db80cf81ba01b41338ac480e31aa43c8878f0f262f6c3c283b10c3a18641d583a502a6264c90f81b902161e9c06782c3080e01c40908015059504863c787911326244c1d886190c260e94992819f144a03fc5df84f701ee149c006930d0261033e3c8878f0f262f6c1d883ab0c32054c4c9854906161aa43c28705114221d43e781dd0372042c0a0921f113622744378899116a2124489861d0c260ebc1d283bd266e08f409083c517320a3c0d180f3144a252c108803500de2c7454780cf01a50a3e05c84950f221e3c48987850762184c30583a500d64c940cf8a250b6a180c21d84090b362f542b3856b19f104863c8878f1226487c11e87850d520ec41d5861902a6264c3c98bdb0372042c3d38613074a2efc1e980ff144a067c0d1808101ea048211ec3c7079210f20dcd21f0f221e3c3c98bdb0d520ec41d5861902a6264c18587850a921c1444d889d110a08f41f792f503720f6c5d980b909220b0c3c8878f12261e1430e86190c26182c1d583a5073a0b2c10e81f105e62b14954828f0a6a1a4c34f8aaf0c522e64329844c83731e3c3c883b1075618640a989930f2606e211ed21f0f221e3c1d883ab0c32054c4c9861d080e4cdc11e46d98f261e3c378423d8c32182c29987930f1e06e6039869b0de101ce3c8878f07560e7403941798872115c5cc412386120c2c547804b132501ce17b8072819b1a7c91840738e662d3a038c179024606e41db878f0c3a184c1d883af074a068c03880f5047a06cc06980cd01de03cc0df800d0f1e0334009803900e60c062938130847b048411e40d381a606ca090c7930f220eac1d2800d0796006416586d080e3184c0bc83a50762068c180807102420e3c1d5839d047a0bdc34d87930f221b241e292e880e30ec41d58619029e0e9430981a30f1e18741d781b3155e32846698c3d00e201cc34780f3181a04ec48c468f876e004c1f883ce80e72abc6db8ca10f1e186430984f71af61374508807315710c060bc81230372182c1d8839d01f24cdc11e81b3155e30f46bd84331b4e164c0c1868f03a904860bc82d72552048499b823d03662abc98a423d8c3a184c22b412185ae4aa41d883ab0c32053c1d28613034605e435480b90f261e3c305853502421ccc36c86590602288c11e8a148db31e4c3c78ac3157608f636c823c86030b5c95486190c1614d43548179074a184c1d881a30756053c09087330f261e3c1808bcb022a334a399c7910f1e2e3411e8bcc86031e14399412181721e4c3c8878f0f0a259c4ab89911326261c3a783490b6e0c0432c853d02421d523dac69b2632135c36447a783ba0c2c2a4813f26521c123d2c8750fc91cce1858af68be7347431a8d78882f35b49288dbc85f71a6c3144179824606e41db87950f26187430c86130c1605e417d8b93071e4aa45a485b3001a)))) (q (q (ReplayFast.packedGroup 6 0x26ce2b88b9a92cf1e543c78dd11b6236f422d856f12cd264e0208655017126461d783ab074a0e7469686351b0926363b2872282f736c46d3876502f5261e2ba841092cf481456d47cf8f221e3c3e78b6292af18ac6dd4039a65e0ec430e83af0071252e99792e2928f0e741d582f50f2237546a48dd11ad236e416e8507071e2cf438c871724a124ee1ce83ab05ea36546d08d9d1a76217c6ac492d873a0eac17a892b871e226c3b28925805e3542488c17d018d23f66e8850f19ad22d645a89111b3922d647e88b490071e543c7880315b1246659686d7173d244e3ca8793178a1b5c59c49119b1a142c66348fd8a0e143c66748b789ee1b22424c84919762d3416f8d32916b36f42848cde91671c8c92184ba913700bc6a74885805a32ea440c02f1a9121e61ce83ab05ea31c462c8c7918ba217e3b28b3e90bb03d40df8136909703d40df818a807300e40794849969a0b741708cbe90770ec430c83ab025e00e40a948239b6236243c786190c161fc466585390a1e2b8240ec7650cdd205e6d086190c1614e4671850f05be2cb2402c765261d200e5d1866717391fc60df80c68fcf229c43c47e588b210423efcd4305ba35823e7cbc10e322f0a3e4c791071e2c7c38b8b208f8f1c7438d80408f7b1eec5d5871917511eee3c8878f16b62d7c38b8b5c8f731e440d98b550e2e2d4a3d9ca930cca2a423d3caa30e322afa3a9cc45086e3732334c66b0cd202e23a7ccff0aea3752399cda11b9a117421b8b7913fe056452e46d9875e0eac1d2839d1b423734696845d086e095455246bd8c3a184c229860b0b3e1e543c88c1d18ce314463e8c6f0aea10dc33646b18d2624a4057892c8d2702a40558a328d2302e43348ae28cdb2e2c5c48659155117f60d987950f222dec3328aa50cb22df22fdc1db01fe0c1c0a145b58d7a18a22a2c35b0875131615080ee896b19b420692291101126625385bb0c4112563c68690887b1e4418c86c50e2510ee0f181a2868f0d2c3a94293a6421f1a147c01311f906e6302860908a5067e2a685e709421882090c2bd05823efa03fc30b0a92180c3dc813e80e70174210404185260a3c03f805701461e443c7891301720ec430983a5008200c406f800d129604840ef8295093a036c51287b3033e05b4425816f118205545b98a8117aa1f9c1b285d30375010602083ab074a1e3c3c8861900e6184c27f8bbf0f262f6c0dc878f0f220ec41d5861902a6264c02080730c2613fc5df828f12260e946098ca701fe04ec5128cdb264a067a147c073001e005414742938f221e3c9718121144905e63508736824301cc02087910f1e186430983ab074a13fc5df8179020604820bcc7910f1e010430c80730c2613fc5df879317b60eac1d281b9194d01ce03f817900c201ca0bcc0410f221e3c3c98bdb0762187430c8613075e0eac1d28013002e00640d180f305aa054c512894b163a264c07e8ca717e21acc01b8bbf07922dda039c7910f1e244c006817900821e443c7879317b60ec430c83ab074a487c653840302a6264c039829282f31e443c783b10c32184c1d583a5243e100c0a9899300e62efc07f8a2502f2068a039c0410c32184c27c84c5098203dc36c8072811709e4128407f811601fc90f83f907de0a3e02087910f1e0ec430c861307560e9416a8153051e13fc58e8993194e04045df4327825e01940e9430987de487a069c6a30db103461848214811701fc3c8878f0f261e541d8861d075e022c4a58bf501e1022e03f808b07f2022c00880c9045e0142045c07f00821e443c7879317b6186430983ab074a022c035801501a22ddc0698ca707de13fc149cbbf03731acc09041878d46488a069c7910f1e01ac0688b7707620eac30c8153132601fc020861302f2289407f8bbf07de13fa068c78f0f220ec41d5861902a6264c020879317b602e401b8187182610ec5f8408b8f1e1e441d883ab0c32054c4c981e90082184c1d281a301a2289407f80fd177e2c7427f808b00da2b140f892f481170ef43c8878f0f262f6c05c83ab073a2fac0c3803516ee2a3c1e28c2901a501fe02087910f1e0ec430e86190c260ebc1d583a5011603c44a5807f02a6068c4c98a2501a203f4090c2cf1639034660f8bf101963122040c44500ba026203fc7910f1e01fc512806b0c3a0ebc1d8808b01e2252c3c98bdb017218641d581531326020406883bd030e2ddc0dc8035151e04846248c99087a00bc65191f7191906e6045878f0f2218741d783b101e2252c03f8a2501a2186405c879317b601ac1d5815313260ef40c38b7701021e545f881210c81061e2a4849d052a077c01b80dd07d21ef4416883a81a31e3c3c883b1075618640a9899300821874309840709fe2ddc5df803701fe2fc2040c0410f221e3c30e8619002e0054203828f25ca2dda03fc0410f221e3c48986190c2602040c38a8100fe0344006418780821e443c7891307621864309860b073a07540e9932501a3005c048808f09fe0d1c56240818f221e3c0c38b770c3a0ebc1d8808b01e2252c00180410f221e3c48983b10c32184c30583ab074a054c0cf8993264a03e40b7803709f214cc5ea8c0b177e12d45e6407f8f1e1e4430e83af0762022c078894b0172182c02e807f0102121c5628b991766196c06841878116186430e8407002e05e43c78791075e) (q (ReplayFast.packedGroup 6 0x201613c820900c22dd4061817515964bea01cc9250a0a00e41dc82fb00d229fc30e86130c160ebc1d5839d100a12341448423084e09441268b450abe1674191817d25ea4a1c40b882308c22292411c793005e350c62c8d331a9a2b1c9039263127d205e1dc82fb14fe47fa402c0390772141457283b10c320eac40280f5037e18a4479890290031e543c983b10c3a0ebc12680bf010a200407948058a0a00e41dc82fb0f261e44309860b074a0e742ce833b005e350c6998d4d15c233aa01cc92514fe0e741d780390512184c30585990c3a12142828ae50f2a1e4c1d583a511022dbc5ab833b1202019407a824d0c7e1904021823303e600323e7c2d7056100e6492850515ca018430e8a7f0c1612143ca87930c320e941ce88810f7a0cec0df80c1007218a41da863f0c8201242034039837e03d431380388a0b29fc30e86130c160eac1ce87cf091a251c0f683b900d2108c213859d0a1a0bdc2828dd51ade377c63e8461102d14363ca879301ea2caa282ca7f25e6182c30e848d0a0a186429883ab073a0bdc45a8b3116aa118462e8c79100a3132282cd230c5e37020f6c1ed005231f20f6ca7f14ba2d5c309860b0b324bcc30e848d0c3214c41d2839d10461eec48088b516f60cec03280f5001a2b0454085051b7a34ac4b3856f046a081455881ed151514163c787850c3a184c3b285070a1a141402080b9175625045ef8563093a180c4388889110e4c0432c8657156a06cc5a3844c95032b0448c820b026636f463c8225265e15bc60a8c43019624f252ec6130c16166430c85311ba22974638494794fe1f3c42fc87915022a3a3e7c6190c1614c4030885f0772288c20bc925073a0eac17a8a7f0c32182c29889470c260e9420b885d0b3a0cec3e78a81805e2a0220bc39d07560bd430c860b0a621e4442488b5071e2cf43b287190e2e105a595d2f515e7003431f89c18c3a18640218af290bf29fc30e860b074a0e74242885f01162d0c19d485f8c26182c2cc861d14fe121430c8531128e24941ce83ab05ea2cac4e0845b1b62217c6ae49c18c32182c29889c10f7622d442e92dc96f736c42838da496f336846c6878f0c26182c6c4859914b215bc5d54b77882235725bac06104f2031a5b9c02d00523132045c06101152dc63c88d611ad635746b2856f0e862ea25b7c7bd16cf01a41284911877224442134b658e6218a2511c27904a20e941ce8a2306752d06328924694f7182c309859b0c3214c41d5839d05ee22d448c8b9b1b7a36c42b88d069367187453f860b090a1e443c783b10c260ebc1d5839d00c209e450e8af701862d0c10482f7024e166c4d986510e6a09343138b409367187430584851b664b6c30586130b3618642988db31b7e29ec4d98d08944b29fc3288a2516bf00a46384a258c3a29fc305848500c209e450e8b4304a20b5c56f832314492b0e30e8a7f0c16121430c83ab073a35246a78d3f1aa2116c32882f512324924298491995861e4c3c7891896bb0eec265862896b3049c17b48458e4649e44224b5794b2116c6334b558f221e3c5d08b590e322e8a5a6c4c70c512d0e1d5839d143a2cb417b4b41801a021401d80f2966301a41dc86190c1614c438a8a7f0c3a0e941ce83230676288c24684270abe2cc43b28b39805231e2598c78f174611844598c6a94470eac1ce8279143a082417b8a09037e288c0064b2d80ca09e43f848238c3a29fc30584850e2a0e941ce89c10f9e2964334845b0676319c6d8806504f21d944114b2b8c26182c38a85990c3214c45408d3f08b6270250ec279041927ee53f8880807300340608039120704bc376813082f31e443c7817890970c8c92847bd8c26182c38a85990c3a29fc24287bb14b2116c6ae8c6700c2212c309860b0e2a16643c78a1d19ee27ec195866516dd1eee3dd87c70f7924063c8878f11fe240438b89028f7b1e443c787bc964335a416e8dd095ef01840634af3878e101a575c00f26492b9e17d921695cb1e4c3c786190c160eac1ce82f30a661bda571c7910f1e0ce4549873a95c30cac2b98b6b24c62db253fc78f0f2a1934341828123ee2b8453f8c5891e723cc0a94ae18f1e1e543268683050248da56cc57309712b161dc862894db15cc25d4a6b94da029c4a0493f94d6029c49f4ac38f261e3c5618ae5071d2b0e36a86db16612b061d8861d075e03c400780ee9573164c2134aaf81ee04da455c87f11552a961d8860b073a074c07a81d49527165c3cc4a919ba235a416f8cd6923324645d14a8f81460e741d782890c16187424686190a6224ec4a38461100529ee6d08a7b1bbd2a065408d4e94ff00a469d4a5994fe29646ca4a8d876218641d58011150b054c0984a819a76141c6a14a7f88be11846c44a7b8a0e36fa52ec60b0c3a028c2468dd51b2a36ac52e845d138129766ca85071b71296622e8daa944b37446ca8d6924ca36e2511c131007202fa50fc08504cd20ee0df883b0181287650e930319f128762b9856f19ed2856309860b0b3e284607c859890f321e463e47c98f921f1c3c8838f0f921c645a149ff873a0eac17a83a51baa35246e88d691b560b744ff8db901f20cec67f832b0f9127fe1c787930f2215bc5a18b410e321b5492849fb8f2a1e4405c8bcf0e322da24e0c7910f1e2e845d1871717351f3e3c8878f0f9e1f1c5b3871716c9) (ReplayFast.packedGroup 6 0x12143f8859e82f3287413c8061144604b4400404394fe24ec01c83bb14fe187430583af074a0e740bc80690ca6010c24682891572260a021c1790ca601a401c83bb0086109c5a6803902f201a44fd80430776194c55c83a5073a0cec127850d07560bd41d7838f10924bd4099800d007e07cc119438f873a0eac17a838f24c2226c36a89190cca244a286c39d07560bd407b88491255010e4fd839d07560bd40bc865300d200e41dd83a50086164c19d8251017a2d742868b4d026d1436424892c808705e4329806900720eec3ca87930c32182c21280430a7203dc595404382f201a401c83bb0ca610943ca87930c320e941ce850d067603e4267863f0c82010c95c450d873a0eac17a81790ca601a401c8251017a2abc1ce83ab05ea21243e4892483db36cc68487331889068e03087930f2a190431f862300720eec30e861909a6010c00683c9080d05e653f8179005221e20bcc61d14fe182c24280390776186430983ab073a018417a81790b3e28540d185390d2222020bcc39d07560bd4030861d14fe182c2428039077618640bc850d01f207b4348c39d07560bd442e889b109224641c7845b0eca36ca286c61d14fe182c24281790a1a0e741d2833b0d7224b416e8d510d2234fa35ccddf1b621a4622d87ba8a1b00bc6994179873a0eac17a80610c3a29fc305848500720eec30c83a51a92375459089ff0f920cec0bc81ed8a72068e41d800c82f30eec3c9879109aa217434f88fd1b9e2cec3558b3c80731e443c786130c1600e432881a30d4205e439a8339158a166a0d1c039034607b43288add1026299c6cc826b876a4aea0f6c1a325e609ac28681ed08c231543178c6e83db07b401c8651077201a4305861d14fe1434246842703461a445b286510f2a1e4c12882050c811a46286860b0c3a29fc24686190a62246459c450d83da01a41dc80390ca2068c13c808b041209345b2822507724bcc1d783a5084a299c282c44504cd09ae0d18a7f16be09e410482250046303a0f6c1a325e6186430585310072194438a8a7f0f2a1e4c30e8613090a26cc0f68b5704d6166c03283390f3a094432082051232105a135ca7f034600e438a8651136607b45ab861d0c16121497986190a621e543c987910f1e0ec41ce873b0e6a0ce434e81d314f61904409826b040a200c4438507082f37643198d2a84d70ec430c83ab02a604d20f6c1a3144a00e20d1c6190c1614c401c865114fe18741d5839d05ea068c6ca8d591b3a34ec16e8799071e2b8c242891924c2199436a8912834700e4328839d07560bd430c860b0a6229fc30e81a3077201a40f6848d084e2a4c6a48d4f18b2118448c41ed83da068c1dc80390ca20e741d582f50c32182c29887950f2621743cc86410c521a746a680230c662ffc1178d0c83db068c01c839d07560bd430c860b0a621e4c3c888b510922cec59e81ed152622120f6c6510f221e3c39d873506721a743cc86ab1a99068e01c8715005e2b0a01cca7f0f2a1e4430e860b07560e9401c8d951b4207b46ac81a325e6345c1358417091a0ee432982fb1b320b346c882bd0e86010458b86651615105e01c826b18c636340f68d591b4229fc6ca87950f261e4430e86130c1612146c485990ade105c52c8b790f762e945d38ba90646199c9318adb1b32090c17d426b834607b43c9878f0c32182c50e880505e2188c5cb41a3807207b40d183b90ca62b9a0d1c1ed15ca00e469d8da11b1a29fc6ca861d0c26182c1d7839d090a36242cc856f0346318c1448a5904d62b6a0d1ca7f1b2a368420b8d590f261e3c57386230de21bcc280812d02560b5c92881a325b20cac67a44178f2a1e3c480890f0cca242a0f6c0391b4229fc6ca878f0762187430c86130c160e746ce85310eca010405c81ed082e0ee40348653144612346318423084e16746c8850d0cb222d40ea8abb174629cc5a280a91285105e0f680391b4229fc6ca8d9d0eca36343c7861d0c26182c2428d890b322de42b78c63175609e434841ed807229fc49d40398f261e3c30c86130c1600e431186530b3207b437886f30a6604b409582f10346249453f87bd1101068e3c987950c8218fc31283b10c3a186430983a5073a091c19d8043001a060c2038017034507b620b80390ca607b453f885f082f187453f860b0072194c24287930f2a190431f86250c461e3c30c8061082e1bc43798533025a04ac02180c1001a101c00b92fa882f018430e8a7f0c1600e432984850f261e54320863f0c4a0eac1ce8417102609e450e8b7514ce030c97d8b59159500e653f87950f261874309860b0a0a00e4402848d0d720ee40348423084e167441182f101ea2bcc105482380d24bcc3ca87930f1e186430583af07560e941ce85330dee19044098a672536111440bc26704991ae62828039100a205c178820b044a1ae460c801d18f91ae63c987950a0a1e3c01c881705e218fc1f292f30dee140495486130c16166430e8a7f100a12344118b570f7a0f641918833114e2dc440488530d72221e68e86331b751ae625b82af0d724b82411c3a507560b346b48db91b5631c46e78d230ade117415e8b08902f141401c8b73100b4bcc53f87950f261e3c30e86190c160ebc1d2839d00c209e450e808b04120934178833b044a14cc37886270c7e299c402848504ce1114565817f0849))) (q (ReplayFast.packedGroup 6 0xf62069c0d3081d23f63168f1e90ef116443b48f38042394a460c3ef07c122d631590b8914f005c95683cf0a96170431048a58c8618fc18e889d8a9e1c4a44dc01d1cc922661918180912318bc85748898c5a42b2123c571048d221e107820a910b06fc05f45cb841a08240e28337861e0bda198c331066e0eca1afc5cb06be10ea440c89925ee1d4243fc2170411112e22592aa90f7032c03b48798a0e142c80248778ec61a2243ac41110e3140422c92ca90df15c41ef83e108b21404436c41124fa2062435c57124fe2062434c2850411219e1ae875a90c7137c15f931690bf11641ef483b80b2005c1da800c9073192441ac3b7257520ce3d188c6905b0064955481f876e207a415c01903fd20a602f80f50019209e1f8804e904b10dc2064823856220864088846903f005499248198ae212ea40bc067122101fe0ee807e84af1e2412b481380ce2ae22fdc5430bf51e7e48980b8868f004c3cf42d980260b620edc789068d065e0ed81968e0b1e2c38247038f161c0a0cac1db0329064e0ed81928ee71e1c3b947758f0e1dd23b7c7870edd1dc63c3877081af077c06b40dd83be037206cc1df01b1050e0ee8142827f077409f414183ba05023a8c7890ea11d563c487548fdf21d43f74811903e20423edc81f0fb51f1640f87c48f63207c3d847d990d21f623e1c8690f851ebe43487ae900b22744314803913a20e2400c89d10311fe646088668faf21fc3eb47ab91221eaa301c8770c051fc643886028f7b21bc30147bb90da180a3cec86b0c050e4e41483928f07209c1c94781876a2b2a0dbc1d9036d06ee0ec81ba836b07640da40db83be036a0dec1d9037915160478544898b079c2624081802e02021e8c01907a101ce1dc8072847b0ed411e407183be01c23bfc78d26011df61da92b48ec3154c95c475f802a48fa3aec315250d03ce0f380f281db079c07640eb83ce03aa078c1e701e10f3e1da83ce81df079c077419d83c60672211c3b9084507560f081d483a307840e846998f2a1a62268c3bb09a1133e1dd84ce899b0eec26643cd876a0f321f0c3b707c10f7e1db83de89a70eec26944d58776135220fc3b9083d109e1dc842682a707940a9414d83ca05320a7c1e5029d10861dc8420884b0ee4212475b8f221d823a7c78f0f051c4e3c987128e6703dc90141cf83c2073a0e9c1e103a51b663c787808d7b1e3c3bf46b98f1e1df2348c7910ebd14363c8875c897f1e443ad428f876a0a3a247c06924e5084e1098393104a122644e87f8882f0e4c301929d10550f8e31791da87a720841c943b1872620b4415438f837e0302166c3b705990c9e07a81bf25b10b3624083e2848f0ed420784b90852135c1e9423f81be02fa11cc05f0fe10686283817b8ade05e620880d3a4fa12ea021c48f0c12122201cc0390776010c35192530072010c35183bb24ee06846d080390086034c29487930f1e1a8c3798a7f0f2a1e4430e860b07560e94242817925e6345c6ac864110260e3c0668d91040a3664166817b057a1d0c6318a591615068602180390d460eec93b81a083db1e446ea8d231b8235f46e78ca30e8613841608b1083431e4c021878f00721a8c37980d30a5229fc3ca861d0c1612140bc864110260e3c1028b7302f70eec1d8861d0c160ebc1ce806116ea030c0e880f301f22b2a0bcc043166a00e2021c03907762d0401c8a7f008605e46ca8da11b3a1d94020838f266e36643a18d9082f3182c30e8a7f02f2123402180390f2a1e4c1d88613074a0c9c31186530c7e0e3c28680f702f608e4096841700ca016c123823f0b3e1af40d0845314b21eec0f6441780720c9c31186530f261e5431f8043071e143407b82390a0219040bd820505ae0f9453f8179077600341e48b470d72134c1248b570abe0c8c1ec8833114e202441f82b116ed08e61dd86130c161354268859f07924b7a0bdc0430a1a00e407b87930f2a0c9c31f83e5071e204c32086530c46182c30e8a7f02f2123497983bb041a091411c800d13820f2400b869109a61b64280855f0d722d5c0bd83d91066229c41f8410864f010c193806900720eec305861d14fe05e42468423075e4bcc1d2839d15720cec1278267088a0e3e4098a66864f010c305861d14fe05e424683ab073a0c9c17b841716ae1ccc280803907761e543c983a5073a18fc409862914ce0e3c1f284c7097e000403283d907a60cec41984290f76229c9388db28e6700e407b83b10c32182c1d5839d10260e3c03281d31509105e305861d14fe12346388a5914fe4bcc6918dab1ad200e4309860b07560e94066838f059a373c03282bd0b3e1d3c584438f80720eec07b800d25e61e543c983af074a19044098a67040a005c40b43278c1605e402183b10c320eac1ce838f0a1a082c112841702a60c9a20bca7f02f2010c286820b00720eec1c7800d25e6089434885010d722d5c10682690c16187424687950f2618fc0668a6707ca270400b83d9106a224443d86d9103a105a36cc3af074a099c6d98c7d0db2311235cc17914fe2d7a348c3b10c320eac0a981328a1b05e45b9438f8c16187453f8179091a00e430c83a5073a03dc07c8a150a720cec1c78b5712321ae21c7cdd515221f220d1c59f00ca06020bcc04300720eec53f861d0c26182c1d5839d00c209e450e82f701ee00340bc86530346) (q (ReplayFast.packedGroup 6 0x6ec6bd81d925e64c220ecc039037610ac3ca87930c7e0fe432083af075608cc0ec82579b921d945a441d9837600e40c38db704ae1ed46b241bb885618743098039061211343ca87930c7e0fe41d783ab0c821c545d8860b03661d945548233037648d461981870b3234642b7825f0f7106ee215861d0c2600e4184844d03661d9438a860b037619b42cc81870c5a360a0ddcaa9085618743098039061211340d9876b0ed2198c3ca87930c7e2ec43c88785075e0e742b185750e2e2e445ca86670d1a199456b8b7d051202f41ed80a314ca2e1c0ec81bb0a7a31aa554c03906124bcc55b41b3817206ca3dcc7950f222e045548abf0cae2af2336c795036619b43dc8b89046a199c5694b8184a61e543c891fd0cd910ae01c842b181a0c2455bcab70c5e344a215cc0d08562ca6316803906122c9e3158d80956f18b4606442b981a00e4184922500720edc2158a9f8d3e49d23efcc33164e2ca432c8a9e885700e49798b93255218743098309089a1c545d887910c161664215856f1a3236f40d987df0e2e2ca2215c03925e62e4c954861d0c260c242268bb108561ee43e48431246a34dc16e8d54885718743098039061211343ca87930c7e0fe4320871517620ebc1d2839d06764acc140823501e219b41618c3303ea4b1a12bc1e9176236dc2b786130e2a182c2cc8039061235ec30e844d0f2a1e4430c8dc509ea136c5c08bb9176a10cc2158c3304ae097c55b4c0d80720c243ca87930c7e0fe46068d7b0c6a348497980211a8d348e3188dc48f6b1e4c3c887b49a3336dc2188d789a2f003c0914d0d8c5e34ba5d8cbb125e634643178da6871f017c1c74cfd8ca2308a5d8cd3f1762369c1848d7499f314bc17a4cf78c3a184c048845299eb2db40ab8a1a98df149c26a4c3d98de37325c5c65915351ee63c881b317161c643dc466d8f2a1e443364c33875e0eac1d2839d187a10dc6198431187b35ec2198c3c99df016c04d4ce380c20932669c571097102e605c86570081332e3b288b29477019c2c98424822b293c51d811512b5331e034824e996f0174222842299671d3420b4ca384be00540fd4ca188521a3c6374c998d4214d263cc61d0c1647dc13c848a98c700446314c6f9b6610c46c24c6b889e180a633c013079d1fb63d087ec98c7086c0fd4ad5983a360456a8d7909be325262ec6130c1612f42cc416d800600e41db8613074a05b49624c5981fa4c7a62ad2cb098e123a340c7950f1e11cc3404c5185ee082a626c3b90c3a184c30583af00c6109c2ce8829037e30ec0604c49824e0742621c04901e130ee01e80f298734bdc3dd4c3780be060404180be985f4bcc6934c298852135c4164b3f8d3630a459f8d8298531a7434d8d850eca360a59fcd3707560e7417a8b3f1aa9308e032833904a1307e2098598983b2b546dd84dd194d2b5626d84e119392ad61d583a523252ace2b780d28f671e543c787b2918b2ccc4624aa78436082254bc66515a91ece55387b3152d2a9e33487950f1e2acc3338ab4926f01ac553806d126e4bec1f08038872319fc3a741df83be1fc43de87a10f96036c1c88142982b16e42cf4c1380320f3a607c3f507c2153c31f429d853a1a62605c38303a5012e025831b02a52fc60108bf097ff1a942ca80f909a52fee06380c117eb0a6c0794bf1805638aa5f5c0211d192f86010802b1c592f7e22d840c97b7008474d4bd9804639aa5ebc0211cf12f5610e8b5d041607f4186837d05ed2f465e8802d003e399a5e8c903202d2f3e780802d1e692f366fc80231e692f2e2f6848480f301e45e3c7b1108d2f0e83580231c712f063a892f725610a8e11783f9167207ec1ef82a314b92efe16f82b082470eec0914bbb87764b4a5d9c1d1018d2ebe1aa829707652eae61d8c3907652ea60118e64974f008c7384ba580423a4a101c2dd04052e8e16e82ac974314c40984b9f89b63ee25cec43708623b725cdc3171733155c0a74b9785461a625c6c62d22512dee016901e96f304bc2a8853096ef00b48104b7380423a225b8c30f03f92dbe3a685ab082d2d9634c8b5f89460f7a5aec21d04112d6694b877496af08b45aac2c703f92d3625584c49687007c80b4b3b802a483259cc22f07f2190a59ac50107c12cc617a812e965710a49554b21805a3ffa58bc4ef15852c2e00f900295e7008c72b491188062442573c52725aa0f842508ae694ff008c53f4ae787c22a4c1fa8aba81430284000809c95cb1a9426984d10a262aea235c46b12552b8e39f873506a61d6a570c3130e252b762358acb87e60f7a17ec02f21c50be617e839705f12b1e315900e958b13bc9554ac3955e134a55dc57b0b0e188255cc4ef15631344557c00325552a4e35284d4951f038404b4a8b84460822542c02d20052a0611182e7041529fe00e8f2094f712a434c4a73804638da533c01f20092976251869894b31044512d27d0971288e3158f2a942b008c72d49ff8c9209aa489c913081909d613a89fb843e08224e0c01d1e0926ce0c181e3033618824c1c4df096d259e40682ae90db15c44364947a4fa10424a1c01300a125060108e50927f18b486c493b88064ab2496c01307e24ab2495c3eb07bd24961f783cc8e770fbc1ef47398e76188c39c4919894a1212489c84310ae12da488c0132559242e0118de49207008c713490188b6) (ReplayFast.packedGroup 6 0x353a248cc79041907d630e861308a612420b9ca0514c2055c5a9416782ce0274085805b02e600e41db87910f1e187430c86130c16019492980610d4a1a842cd85350e724b2c12092b3091505ce30e861308a630340dd8bb10f2a1e4430580651a12167c3a9806118fa069c4d18a6114c629940ad8659149208ec5164171932e28bc0ad8a2a82cf184c1d2816703ea05c40b992c48cd319a454a866c82e31e443c78613074a1ce40b892c48cdb1e543348a9683eb059c01c83b70f221e3c0fa873902da00320fac039076e184c1d292c10019059e30983a5258a059c606865f25c607d404a8491981a06ec01c801f18321a3c1a441f582ce18641d5810b029e06ec65784910072187430981f50aef0c242264491981a06ec01c87950cae32843b4896483eb30343ca816b8caa2aaa0b3c5630376059c032899282cf1e4430c861307560e9407c8caf1b7e35bc0b387b51bb60b3c27c82bf09be2c420b3cdbf02161e4430c860b07560e7429a8ddf05ee142c36b8b3c813b042c01c83b70f221e3c305839d03aa074402f809d03ea059c0b4816b0e7200340dd87910c260e9467b894b092230f44c0843b195e04ec0078c188923184c1d28017087507d601c830903e907de06f804e83eb07d404e810b0c160e740e881d500be06ec3c8861d0c32184c1d5844d03ee264c07c866d029e32bc27b8c3d130203fc5c243498c5a36121a2c6510672093a0fbc6190756042c0a7861d0c26113404e87950f261e440fb8981068a0d243b58b0286931e4430c8613056603f41618ca709fe1acc5c243458f220ebc1d583a5073a0d14644893305862c0c64882bd194d0d163c883ab074a03f41658b0283ef18641d5810b029e30345d88791074a10c46198c95002a003c6898c0502762ad46aa82cf057625c20fac09d0216182c1ce81d103aa017c60681bb00720edc5d887910c3a186430983ab032a11345038c3d086230cc336800d029e32540078955027630120cac30900710276085860b073a07440ea805f181a06ec3ca809d068a0d241a581950922264c3ee868d03ea2d1c4dd8657137d07d60dd8bb103ea30f44dd89cf03ee2ad20fac7930f220eac1d2869d0d960b2c00a85b3186626ea04ec10b0c160e740e881d500be158c0dd803917621e4c3c886190c260eac1d2809d032a264c34684910fba15dc34e86cb0d920c2427b818705ee0b2c00a81f51866082c42489de8aef1aa401c87e1061205540dd86190c2630f46c28a050ba216ac3a888b10ff215dc2598caf09ee137450047e1837600e43c987910c26182c2cc8187266e1a7c6ef8c3d0d921b5462e8a028fbb042c305839d03aa074402f89930d1a30340dd87950f221e3c30983a5129605a40b5843b0e721e04007808f195e30f460c813b12fe19644b144918216182c1ce81d10f221e3c3d2849102d205ac39c44918f4a042c305839d03aa06ec0ca81d100be264c34683ab074a1f7426b86ad17fe30746c08b47002e006462082d509211f765d887dd25ce1f82346c61d0c261a3422947e1981a2ec43ca83ab074a1f7416a89d70cae273a3eec015003248ec6198a008f4b06ec60684638c56376a0cac10b0c160e740e883ab074a059c07c866d1b7e35bc23187b5059e0652231cd6f1b7e042c30c860b07560e7417b85351bbe0b7c28589e0832b186430984f91bb61ab435789d2813b042c30c83ab029e16dc085860b073a07440aa8c0d03762ec43ca87930c3a184c1d783a5013a114c23186ad0ea222ec3d28193032a03fc081843712fe25ac32c931312c5118e085860b073a07440ea809d0c3a184c2298bb10c32118c3ee87e300320b0c61984ff15fe1f844bd47e38c3a184c229805f037600e41db8bb1001a2eec33687530fc60c2416147e38c32184c6ed84f90d5e2bfa3eec4630216182c1ce81d103aa017c04e861d0c26114c3ca87930fc64bac3ee47e3837600e41db87950f263114336876b00191f763ca87930ed62ec460684370216182c1ce81d103aa017c0dd8039076e18641d583a5001a2eec0fd866d1b7e0b3c6b787b50a6a377c28589368ed707d4320466d8f221e3c0bb81750e71118e085860b073a074404e861d0c26114c2db8155181a06ec1d783ab074a099c231875111761e940ca82cb092330340dd87930f221244365869d1a1912465d88c0d086e349c12a92e11531118e3ca83ab074a1aa435782d508c62a743308b0088c7195c32c8a98813b16dc0c6810b0c160e740e881550ac606ec03581950fba1f8c3d2884f0f4222ec3a886a90d5a1abc085860b073a07440ea805f181a00e41ea87950c3a184c1d583a50cda02742268017012e02d41ef83c5059e2e2c586409d81461e5430c861307560e9404f809d002e005405a84ff05aa2c1c58685d909221994231466d8216182c1ce81d103aa017c60681bb0f2a186430983ab074a19b43b58993002e005427f82d515fe195c5864993a54a00e23b5c10b0c160e740e881d500be1e443c786190c260eac1d2800302ee05d407c80990e720b3c27c80df195e25b43b4c13b183119b603580a30f2a186430983ab074a02343b480f90cda0b3c27c807116191da630e86130d1b1e04226466d8c32184c1d583a501f20b3c27c892e8ac7264c606453d8a1621b2215c42b25e634820ecc63103b110ae31a81d9861235ea0ddc0390612))))) (q (q (q (ReplayFast.packedGroup 6 0x3e41678dd91ada32ac19d8d070e860afc1958afc80832a940a881110f220eac1ce804118e236e407b80f9086a335c54882f719fe1d0c0d38a42808304443b280410e8610d497983090be510d6161811107560e941ce869f099603dc07c8d6b19b60bdc19d82df0f9110b6979826688572d1c30e86130126115a1a4c42b00710b0e04e81f5877249da0ddcacf15a21c5c5664195918a12520b5c62f185d054604e864b0d0104460888dcc8247111414740b588ea109a04ec19500720edc04e8123168202d2091c61d0c26114c00b844c816b027405a80170c32184c27b8015181a2ec43ca879112660b0c56a8123086232546c08d55057e2c3432b8b1082471e4c3c88b8517064b9c57f40b5813a1e543c983af074a02d413381f30c8102d604e8123181a000401c83b7176202d40a8825524a6194412783390e621ee40b58ce70ae234720b5cc0d00720edc929869d013a00640664151981a1e543c8816b155902d61d783ab074a0e745d5809d0002303401c83b71762494c328824f06721cc405a8c26824700e45d88309186502d62b887b8813b303405a81b3013a00e41db87950f221e3c30e86130c162d04006806100ca166c39c823b04821ee49598adf091619a43d985fd0cc2196c5d640b5807218743098576813b00e41db861d0c32184c05a84530246054407c809d25564a2427c409d813a30343168cc2824702d430e861308a600e41db861901ee494c34e84f92556303401c83b724a61a7406640b5800e00e41db8bb10f221e3c30e86130c160ebc1d280b5024603dc07a859b0f324b1492986510e721a7419181f507be4b2c095812924da06ec5ba820d041608d411ecc43012d07d660692410c32184c07b84f901ea182c2cd80071762303430e81bb23ee31e4248848b049a049c05f808d255603320ddc6190c2613e43c88d431a9a33ac646857109be498c5dc4123813a00e41db86190c260eac1d2839d197e05440918ccf1902494c328823d18461a8434e92cb18f20bdc66d84f9059e212426f82bf15dd054604e803907560e743cc834919764b2c23182f7092102d605a809d181a00e41db92530d3a48f401c83b724a61a745a08c0d0c32184c30583ab074a03d42cd92c509f20b3c0a8895707560e941678bb10f2615c45648c851a06137c15f8b0e82a31e4c5db8a1916261adc33640b580720edc5d887930f221864309860b07560e945a092530d3a02d407a859b258a13e41678bd314422ef458d8103190a15c464e40b580720edc92986a1008202743c9879107560e7411e8cdf05ee2f2436d8b4a813b00e41db87930f22042c04e80b502a206ec11e8bc88377054405a8c0d03ea02740858039076e1e543c98657047a2f120c3c5dd06e64b0a0a8c1f5013a042c60681bb007218641d58ca102a230640c3813b195d061e3ca87930f22061a05ac1f5013a042c60681bb00721e543c987910c320eac05a8ca102a23064657813b030f262c32b898e816b07d405a850b00722ec40c383091a31061e01c80b9876e2d0205ac50103ea30340dd8039016a140c05c8187061248d205ccdbf08c636f205ac1bb0a02132401c92cb181a07d405c85d5176210d421b842d013a1e4c3c887850c3a182c3d187f1118e1e843b787730cc60e341b983710916028c06c80b50cae2ba405b8948816b1e543c98a7d016a2512264cbe508c62f8a0fac0390c3a184c2bb81f488c71e4c3c7929e869300e41db823d8c32182c5a08c9924a507d604e87950f262e3c60687910caa2e520cacc0d037604460ca8348819b18b4593409d8222158c08581bb0c3a1864309860b07560e74066809d047a1134231869b0d3a14d417b8ddf187a07d2231c7930f22186430988b6847b00e43c987910c32182c1d583a5003208f416583e10d961a6c29a409d80720274066846300720edc29e446383761e4430e86190c260eac1d28ddb1b7e065422684f51b0a30f426d8b850d5e0b3c57f409d86120e741d5810b05ee033404e85631762303430e8613089a118c2188b2688c7184c30c84f50216182c29a81f51b7a493452f8b7f02322c8a0fac6d50dae2c92066cc0d03760334352869f08c503361ce83ab021600e40c382f7022230345d887950f22187430981f51092132499b80cd089a00542d987de8993042c01c818703ea21241ce83ab05ee04446068bb10c3a184c1d282cf0992005400c923b08a610ec6198b2315da277c359866d8206329a264c1f5241630320fac039061206ec979899100720edc929416785ae1404431411182ce158c0858c0d037600e41db87930f22187430983ab073a0034088818705ee2d046ef86d50dae007c60c8ca103ea1e9436493370982113459241f59ade32bc1d583a50d3e13246ed82cf057e2bc2088c039076e04440fa853d8d42494a0fac111181a06ec6df8d6f0f6a118a088c10b07560e7417b810b0c16186429a8563181a06ec3c881111b7e377c28586d7167a19543cf41118072042c30586190a6a4b2c2488167076e04442b18c0d0f220eac1d292530ca2212434e853d06720b3c127825f24321b5459e92e715e1044604e810b00720edc5d8861d0c32184c30583ab073a114c0fa92530d3a1a94350853505ee4b2c2488849029e13e49558c3312ea28f40888b248a7b00e4085860b0c3214d4965845917621e646758d430a7a) (q (ReplayFast.packedGroup 6 0x280e10e83130415262611a8b5c92c70874126824f114e07e413b830d13110e7612f839c85470044151439d849a093c1ce89629403097c22b472f8bc61cbc35e49e18ca60e141bd8b6693bf15642aa83d093b3194c1be837516cd275e1c28390939f1ce439f869d0eb5259600c80690ca625540ff81fb049e0d344b249bf86a6093a4ddc5ed07021af24d9c0690ca626464c8884e932f177c0b6854d0a960f424c9c19f0bce0f442a5816c9323006495584251826154c2f085b9094205b24c7c653109e123c4c5c3df25961ee62ef87b892c7005412f8ca3128a258c0ff4989869a03324c0c56f14b125fe61c875092f7004411782a303f6014456e84810989258e1a6896292e31934126496b867206224b2c6530ed609341bb8963853203324abc5c9087525560ff831503f5252e008822b03f52526008822b03f9251612f801519460c540ff49378fb6211a499c011043622c2462c285041922de2e0816c916307ec1aa81fc914f0874105484f80d2108a424c56f0975115624f848a88a311543088450903709743af801506ae07fa3fcc04502a51fbe2f686d8872317b41c847e3863604ba3ccc06104f219343cc808a8fc3141c43647df8b222a4a3eec251069e09323e4c4d1182a13523e3c22504111f1632686888f7315340f647b588be10423d9c32f049d1e56104879504a11e9622183ed02d91e7e034865316ce1e661048795849a0dd43c9c30f0ed11e46128876904991e3e1bf812d0bd607523c2c37f0bde010c24581d5094204b41f0476f8bde17c4344476b8ca6331a3b4c29f069e03323a9c5750e451b5e10e86448dab12e435fc7c510b51ace65a8bf30d1b079c0f2801104360132340c1e703c219d613c80be8cdb18bc68746698c6a343a330c4290131196e011802f1cd1188613d820c8c3b17ac0e746198a96179c0b646138b221092305c3790bca05f40e846018542287a2fec35b258903b607980ed0536338a2f9c6e915c116ce32492ba8aef17e42ff86010e320d9c5e0456381ee14a435184d08abb03f429f813e8a0717a41c086ef0d7913d63298251049a0d3c150826689930d7434844998aba0c7c0a94491855203ca231c55d029d10b633a869888571a641e3c6910c920ece95d875a875f14bc96543ab8d7e0d6431486490d210e961ff8644873b016c1268377049d0d262dd85c109a50cc604f8099054203c2184c22305d2082a01cc039175d0b4e01c8ae685a300e445342c3807226ca12bc03915c908f601c8aba842300e419841ed807212620cfc039033d076601c8c34836700e495e416f80724a9a0b6c0390c41033601c83b2813b0b4c1cf82d08083141c1ec403982da010404e83b924a61a7401c80cd1b8905b6020809d0772494c34e862b02dd0546046805082231fbc40d40418082044401c8151058605b46e082570d3605be6e281d9007105b6020816d09660b0c0b786a7036600e4184862d167d06ce01c8151061248920b7c2c30d362ca2066c309019905b604e806900720b0c31183b90c26182c0b68475091e108c1ef8c550b3a05bc41481bf189a021c060416f807202740b684750586315496586190c1614d434d895682db010401c8151013a01a41618623075e0e941ce8289049a094419d816d02de28ec21592a482df01045208d4282db03d407c8d430056333a020c09d00d20b0c3118041049a0e940b683af085905b6020820d0586082404e80690c4609441dc816d001a28241ce83a5067605fc212869b088a03346918d7a82db027403482c30c460104128839d074a0cec191824d04120ebc5a3842b03e6109451d82670abe02140b78ad5019a3594108925f1b6d010601c830900820d24161869b01990106020834907560e740b682f7041608f401c809d00d20b0c1dc800d0612054408887950f26186430983ab074a1a9c62a82cf09fe0f1c00a81ed0c7e0f6c267841303661d9490c43c780720c241618623013a187430983af074a0e7422b8a3b0676331c0f9826682db00e404e806905860ee4020800d04f2188c30c8613074a0e740b6824f067608f435385930a4e28ec1f084cf078e13fa11ec03925e60c2455a416d813a01a416183b9001a2b0431183af074a10ac212816d14761a9c0b785b304cd05be047846282db0b0c309860b075e0e941ce81d30b3a131c5468131265e099a0b5ccf514f101060b580410966000c13c80390586188c04e86190c26182c1d5839d02da16740bf80f502de331c29a82f725960f841058413047a4bcc522423d8c3a0ebc621416d82d60104259800304f200e404e80690586188c30e86190c160ebc1d583a5073a10942488235067605b407a853505ee0f84105823d0c3a184c184845689230b0c311809d00d21094020816b09661a9c13c83af074a331c5a292ef085a118e04e808104be2ad20b5c34905861a6c23181110e8605aa231c2c30d36010425987910c32184c1d583a508c6124407a814f194e0b3c27c84c902de132c97992e089972c444b880ff13b113261d582c30d360e941678ca702221e4426487c725e64b84588897115fa03fc0b689d889932ee458a8101131112466b584b302221e44309860b074a0e7419d8d030b3a15cc1958b6c88c718ac1a4404184f20d2401c82c300821a6c3518956886b05644fc4041858604443c883ab074a0e740208dbd0d3e) (ReplayFast.packedGroup 6 0x2a435e86d901ae1b8437386e501aa045408c815711aa49d208cc1e111b249d208ac1e103ca04d430a83a30e2a1a445288b6d16c62c7c08c8cd10e861c1c66c40d58e2a18341cd86bd0da61b6430a83a30d2207840eb81e50aca15cc2b682e3064a10d43c480d502b20ca408a8a4f0a7e1ef4402851081ab1e240f081e5026a079c0eb81e3133e247c4ee89f1021e0bfc1b5853f0a22334443288610e921f441e9879d01aa0502171c1e103c61aaa06bc0a90c2a0e8c38a869103c2078c06b82e30d5705740ad871b13610b8e38a860d07361af436986d903ce078c2eb82e30652056448f849d092627d433b89ec85c70b8c192466783ce0784493829514a5175e0f081e314aa05644fb443583c2078c21a432983ce0784493849d0926294c33b8a4a864b07840f181e512a205644ad42e38ada1594109c1d7027904fe038818f027d035e38a860d073602a435e86d30db218541d1869103c2078c06b832b064a0ca410982e31432055c53b42e382d61b4c0f381d703c61e2c18585490e06225c44f88a326622ccc1d88667027a1aac0ab85db0bae06ac4918a0d14260b8c145867f0dde270a355c66303ce07844948a95051629d433c8a328ccf198c0f381e10cce055c4948a95092629d433b8a688ccf198c0f381e312462a542498a170cee2832109c61507461c5434881e103c606ec46a8a1b0e8a1d1c6e181df8c9a0bea0ddc1570b6e29e20b5c1e103c607944b0815712a504f63c5830b0a924a6206bc66303ce07840eb81e303ca294449a8b6d13e625e45b587890b6e0c2c2a48703113e22845998a9516d219dc5ad85db09261e8a054c61507461c5434881e703c2075c0f1861f03ca0b143c3816b1782294449a8b6d13e625e42ee85b7027a084c146829505220a2c3d38b69150e06ec5cb86390c7619ec5b58b5116b6152401b849b01521fc40ef87a1031e035a109c1e313e618541d187150d222db42db834b03c229442ee837303ca25e40f389350f0e075c10983b11146199c5b486ab16d618dc5a8849b0a8e105a355c61507461c543488b6d03ca25e42a486ab0e09199e0eb83b1111a079c54a89348427078452885dd03ca25e40f389350f0e075c183830b150e2dac31c8b69093a18f424a8b511116151c3d1413d8c2a0e8c38a869103c2078c162816b178227cc5b685b7069629442ee837303ca25e40f389350f0e18340eb861f075a198c34c8b690cce0a5424e866503762d6c10984850916028c3c187f10f3a105c3d0932101b604f40de47838a7e151c5b183db16a11c7606d87a10f05084e30a83a30e2a1a440b58bc10c3e0eb4331869916d219940f38935052a1d940f08a5103c627cc5b6834b06e607944bc878703ae0e6c38e82890402084c5438205163e043c17f83d326620b92109c295006a0c1c109471d96b6198c5de861f075a1a645b48ad104f219546c7802f1a8905ae0f081e30e3a1c640b54bc183c2078c38b8435886a295a5dec60d0c3e0184034848a9773079c0f183a3075a099c02d801701312ede1f7886e976b111400b8cb7084a29640ec83ce9307141c4c14845865615d44c3876510892ec6112820b00a6191418884628f2f116c95692ab07ca10a43cb8900975f298c0b64bad852e099a5d5cbab1f4a137486d45fd8b7e17f25d5c4db09be3e6a5cac3170aae054a342c64d0d092e4e35e85b30e9d2e460968b8f8bd60742427c653109d2e2e15080f2971313c4279816c970f19341408250970b0bc44624b8387c212849654b8186aa0b2a5bfca6d0ae64a3a5bec425093e109a5a9c5bb08a52d2e1dd92f09693000c00092d6968f17c435e4b4580220c1259fc3b901f2204c2c98b3d8c461352594c27d04de0332225c01708952c9e36483190d9d2c96222842095c7193c571479386ea07fc3c981fc8c33127c35283490d4a2a4c30c84d29647139c9564b1b89ba12e258ac64b084d0f461da83d0962715bc588c4b924861c824f0c653072a0cd44f089ce961b0fbc3214b0380060262580c1e703c6005404c488785ae221c0f74afd875207841cd81e5025e33e40984af18c5a31b2576c50b24a12ba6280813095cf18d46294ae583c2079407a82f1025d2b7e2848add85b6218a56bc50905b6494256ac63119812b4e0f381e101812b265648d8a95a3079c0f0847501812b3e6348593189d2b262c98cf2958318d43168d1e860307840f280f706012afe38386ca957b18d468d4abb996a2ade31a8cc0956b1f2c99e4aad86961d42541c63517f125ce38386449263079c0f28a8312e600d44984aab8622082a554c315061a082a552c05f037e0c9c07a8a9d830216fc21d4a9987f20f7a35dc64106321aec1674a9780a601342a684af02d92a5614a849d09292a4631386c90d9a0d6418a80cc8a770c2c2a481412672036a29bc53b0c0e14da546c3bb076e15342984a7d8be20752532c027003a399a531c5530a960f82530c51f2595099630286110915098e13182650199297e02b8283017e0dfc1064a5980c611d42114687a5961a1434386490a052916325847b0845290e176820c9483142425b4a2f89520a72516c21b00222d740fe8c631457082c1be830d007128862a68534943f0e1c2f881d2941316f43484963894a03ca11bc23704da08d44b14a07849e094412e8259140b09dc0664237843a00040fd823716b9))) (q (ReplayFast.packedGroup 6 0x79432a832913ba04d44f8810f05fe334429f87070eb633645b7843482d7078c46883a30c2a16ac2d389f913de16d43ad41438f46222c24a40d783ce078c0388159123e234419281e1071a0dcc0d681a906de0dac16289c513ba176432a89f50bae1274019853a80e307840f180d714a201c45b4814306e60dbc16285d91599050e0f180d713e6078452888f50c3e0eb40388b690d3201fc67a834b0b6e198c0f2897902862dac2a4830b02d6079c49a80a903ae061c16285dd0eea231c46487a30762124c1458b5b0cf62b320c3c61f075a1a640f3893503c229440eb85d90cee2b345ad828b0bb6124c20b413f91021c1203fc3a30c2a0f1a038c1e501ae25e40a18b6b02d623d40f189f303ce24d40f08a5103ae0e8c30a807119ea1a44944875a80e30a542a4830b069601c40d881af03560e4c0679327027d01c61a585b7093a0a542a4830b082e180c0d681a90ffe01c40c7807e828705ac06b88f503ca25e40f189f303ce24d40f08a510152186c1d481d7074618541b28143060e0bfc1818a87163e2bec31c865516d20b1424e85dd067e1d6c389863d19ea1b4c5a885b70a8e061a19fc1e512f2078c4f981e114a2075c35486c70d8a2d8467a85b10a8625fa0b5c0d711ea078452880a903c60e8c30a87870f122f9c1628cf50e4e0eca0a1c0d707160d940a181e512f2078c4f981e7126a078452880a903ae0e8c30a83ad07264ac499e80cf264e06ec97b848916a20cfc54380350bf62d840b5875b19ea18dc2db81db042a2da40f4849d0cb20374551806b04cd0cfe06b838b06ca050c19f438b91ea078452881e306e60dac1628655163d0d960f180d713e6078452883a30c2a0d0c1a58afb0dc233d219fc1e512f2078c4f981e7126a075c1c981bb0c7a2d420ddd327019e151c288416b8d521b0c67a85b70ea1050e0f3893505220a54543863916d1035e05481e703c2075c0f1816b01ae055c19f88d91252050c2fa85ff0bf2150c29f85470a9229bc5388a5b14ee06ec19482c506ca0e2c1d88291052a28a431d8a7487170784183863d14510d9630d83a903c2232445e87730da61c4c35486c30ad90ca630d860d07520e6c372828d97261c4a0ddc1e111b2078c1b08367147e1954162414383c2035c0ab81e71252236419f816b01520ea40eb81e3074606ec514803505220c1c19482c5071629d43c6849d051a0d8451f865514ee050c99d80dd01fa1edc51c887309121c1406886a90781050e1838291006a07840f183a3075a01ac036818f02e2050c13387cd03d21fec068428d860e0a4401a8393051a033c1b2438b83ce078449481d70c3e0eb434c86770bb229a40628a3309261a4c1b18bdd0e390ca60b5830703ce07840ab8929052200d419f81d70c3e0eb43c38367051a0ec41c9818f1192033c06e85f7093a1dd453a86630d3106ee0f080d702ae079c49488d902d602a40eb81e307461854194856507160bfc1858303147e29dc51c863914ea127432a82c5087a1b4c3748a710baa1dcc46387a303761b86362875a887b07840f1815711b2195416281e71252127419f861b03ae10f457081bb14f21ce43548ddd0ea222e445d8b330f461db454a46558c3618341cd86e717262b822b2c0d702ae078446c80a903c615941b1836106ce28cc51f82c5040a176453a86e114f21aac32a83a907360bd232ac7790caa372a355c60d07361aaa370c3a30c2a1a4408cc1190eb51aae3a786d90d4203522ecc61f075a19e434c456581ae055c19481e703c224a405481d703c60e8c30f8615075a15941458295146629d421686990c76198c33d867914b629a416289cf093617643488775037620ca2b2c0d702ae0ca40f381e112520cfc0b581d7267a0e4c3e580cf0a22296c2b2863d14ed15b63a88a788acb035c0ab81e102d6079c49481d706520cfc99e87cb0726033c2888a5b0c7629d41d888bd11460e8c30a85650eb61aa4382456581ae0cfc0ab80a903c2078c0dd8a7903b61d4435786590d5228e43ae81708a2300dc24d83d382860d960c780dc865307843c6878b14ea18e453b428d806a0a4455a814281af078c06b8a1b03c618541d186910eb61a7446a811902e7194439f41198c1a0e6c39382fb1725035e0f081e313560d940f3892302d6187c3a0834101ae2864185854902321ce40b9828d05160a544de89c9142e19e45cb41738a920c2c3c481e30752075c1d183b111461c1435486af059e275208cc1e303c202a4306839b1b96046435e82c503c2078c4d585dd0f12079c49181d702e6285c14a849d0762105c451874b0e0905ce0f081e3135617743c481e71246075c30f83ad0d32198c3ba88c3118e232443983b10e0a0a2c3a589c90f4619ec2498a0c82331e240f181e7124602a40f081d70c3e1b4c3818897114622fc1d8828d05160a544de89c9142e2e5c33c86630ee20b1206bc74102d6035c39c80a91b96078c0f3892303c2046450b86570cb205cc4de82e3182e00dc01a89fd0c7a26da171c1e70c3e18540f282e30c7a100c63a804c85c7079c1d183ad03ca0154027822f154104660f181e71246079431c8637136e045602a8035182d035e3a0861b0c1a0ea41cd80d70e9e1af438986490d3a1cf206bc74103c2078c4d5816b0152079437086e70dca278c09a810f19c20356328873c815318340f1839b0e2a) (q (ReplayFast.packedGroup 6 0x18540678341067a26c44cd83ab0eb5033e055807102ba056c0f081e30ba20b142e789a50cfe26641b1866303ca253446785cd13520ca44d7830b03ce246c03f89ad093a0a540eb925680ff01c4055815b02ba07840f1861f075a1a6403f85d10b9e0b1433b89a480ff01c4055815d02b6035c06781e103c6233c30f83ad0d3201fc4d883410b561e240f3891b03ca2534054861b0752075c3d187bd11761ff440187510d5203444d0803707d20ef406c89af0c721c4c02a8c170ef21ce206cc6a903c2078c30d86150d5a13fc4d340d18d5207840f188cf0c3e0eb434c807f1362079c48d81e5129a0ea41d186370c7626bc4ca86af006a0a4406883c11335035e0f081e503c625342a38549134218dc4d740cf81560784038815d02b6078c467861f075a1a6403f89b106821e2433181e7123607944a680a903ae17dc249849b134a2684087867b0c6e0b144cc89af06ce0a2c1858b58815701c405481e703c2075c0f183a30c3e18541d6832501ae235c4cf8927023203742eb830b015617dc24e849314a6292c34c810f0cf610ac33182c5146210d41b8828b06962d62055c071064a03742eb8549061604640f081e301ae267c2d681e7124e02a40eb861f075a02ac16285d10f46180c46387ff0fa2033c34c86630eea0e34288813f148e00d431d8a26819f01c419280dd0bae15240eb81e103c6035c4cf85ad023202ac16285d10f46222c450830b03ce249c52987050c561dfa055c071064a03742eb81e103c6035c4cf85ad0c1a075c1cd80cf01561d3c369813c81570464038832501ba175c2a481e103c6035c4cf85ad03ae033c30187d10ffe1e8c450830b03ce249c46b8171149605ac2ec807f14621c1421a828b01561ab428880d9149a0654523416b83c2035c331811900e20c9406e85d70a92078c4cf85ad03ae033c3d1888b02d505c6331811900e20c9406e85d70a9207840f180d7133e16b40eb80cf0f46222c087816b94a6199c24a413f8fa21ffc1e941158e9e1b6437581150c9e18a208ac60d0c3e12142928da2819f035c0f080710b9e292c08786670b9a293c19280dd0bae152418581e7124e078c4cf88d70c1a0e8c30f86150736033c3a786d90da61bac38188a10376291c1ed8bcb0c9e0bec3ad873c819f035c33381e114a601c419280dd0bae152418581e3133e16b40f3892711ae02a4331807f152a10d444588830696033c97b813f03b61aa435686af0cae19645268a35149205ac0b8410f8c3e0eb433b869881bb04640f080d711ae01c40f1811501ba043c2e685d1149e0ca4162411983c2035c46b80a903c60e8c30a87870f122f9c162811914ad03760f080d703c6235c03883250152150c29f8547149a293c5238329058a065431b866703c2294c46b8329022a079c493860d0746187c30a83ad03ca18f45138035060e03743db80cf0912222c10a849503d2198c3328a4b07b62ef424286530ed6273c2128267182e024c026419583c2079c49381e3133e187c30a806b00de1504524411583c2079c493849d0936294c31b8a46821f01c40f081e301ae267c2d681e7124e0c940eb87a30f76180c45d87fd24b221343ff87d1021e294c31c8637144e291c14883070a21043e03881e103c6035c4cf85ad03ce249c19280a90746187c30a868b052a043c354875b086a076c32b8659149205c408a8a4d02d628d418193430a2201ac2a08a4682d707840f3892707520e8c0b5806b01ba00d416a81f1144d05ae1d1861f0c2a0eb4133845703e20f14321411583c2079c49381e3133e0e8c1d680ff0d6e065c51a806b04ce07a40f88a27006a0c1c10a410f83c2078c4cf83a30c2a2ab452b875b0d86293407f84e50c5a327a06bc071064a079c0f081d703c60e8c30a81590ba6247c08782c50f0e04544fa849d01ae1a443ad89cf0d52193c0b585d70d861b144f789cb0b4e150c08087bb193621342b884e282d7078c0388159022a174c0f0810f058a1e1c30a83a301ae1d6c3548691139e193c192830b0a921bec0f381e3123e27d424e81d70c3e185431f870511421e8c2d485a713d648744f740d783ce078c0388159123e04544fa849d052a078408782c50f0e035c2e983250152075c21a87390b56372c32c8657137227ac0b585d70616152420b87a30e9a061e450870482d7079c0f1891f05c6305c01b803513d218f44da4143832a1dd208ac1e103c6043c162878701ae079c0388159123e23442e983250152187c1d681e50d32198c03f8775086a1ce446188c7119216ac6e588730286175c31c8637022a26d20a1c1e703c6247c0eb830b0a921c143d1874d09260ec44f6828b0cf62712087c0d703ce078c0388159123e23442e980a90c360ea40f081d70c3e0eb408789f50d32176433b867100fe27144f680c502d610d414580a7092631b463d87890ef216cc63b871318e6175c37e86ff1965043e0f1807102b2234419280a90c3618341d481e1073607940c381430bae195419489dd026a043c67087790519050e33181e703c6056448f849d052a1e342e9832503ae15240a181e311a216ac03f89f8830f01c40ac81e301ae18341cd874f0db21b4c0c385d7035216ac4fc872702d506a6038832503ce078c0ac891f093a174c10941878c1a0e6c3a781e703c6056448f849d052a1e3446885d3064a07840eb83a30c2a) (ReplayFast.packedGroup 6 0x1f4619f8281090205d457b47cd87f221ba3e2d255112517ee21385fb08490fde1fb83e08f7b069c9484795867a1e523ddc475067a263a3dbc00708e6159421187b38c2a187c0f181e70ebe115a3d3c00709020cfc1668281018e0de45c7468b800e11ec345460b8c162bda3d2c6f50f430e043f7479f8826262a3cec2df01ad1e661fa851907c11e5652c847507be1244965478d8ae2489a3c4c4df09711e1e21b9215178e103a3c1d02701ea41ea3bfc77f01f203dc7fa477fa0ba03d48044775866a09423b9c0f520c51dc680180f520ad1db680380f520b51d767be80f71f651d6e003825115ee0c8c3fb47519fb203dc7c1474d87ae20623a5c4db19a51d26191833e8e8f17bc0e847458f7e48e239fc7bf100d06760ce83510e7b0d6c127472f867e0a0423d88168e4b137426d8fea8e3b137c520471b84f60652382c1650fb2203a381c597084d1bfe0178bd88dfb0c341654677804619da377c029005e3cca375c86305ba4372345c68b084d1b9e1958b7e8dcb037c04b46e18abe494236fc2e904191aae35590548d8b3e4407a8f86827304e408346ab81ea4002349c27903291a2e19f82810c16031a340d00d01ea418233bc02d1c5119d616f931c8ccf204445741db83b60142332c6050c2212120a7c14f009919661c181d0829f052c0a7855b00a119562a584f68c73181430785328b93025c04d85c9258918de2f08c148c33149c1f0461380ba11040b684650845180e21384230bbe16ec2ce45ff9e7e136c79c45fb88e211022fcc00307f2014a2fbc1e303ce025a2fac21f019917ce1aa834d0ed5176e1cc83a7043e31422ecc3850de5111e1ba80cc8883110422345d788e229822e9c20d066e08220aec2250415056e1ba85d28287175c0a1899b02b628e20a1c15d0285175e4e58afb02b228d22eac2e70fc6082a2e9c37704191746302860709fd0886110820a8b5b13442d684d48b9f116c42245b5829a25b22d8c38303a916b62dc84fe8b57144c1fa83e089cb016c27245a9870a1b622d3c18d013d168e13d87dc8b431d8c37945778ef21bca2b6c571081d15ae13d82088ad30894029456588e61576213898b084515161fa85438a360f822a0c297051114fe2dc85c1084914ee2c883670c32109a288c3f907c113f629783e089f713f430784fa89eb0ac439182d70ec61be2272c261035d138e28484c9865615cc9284447888e05b224dc59d00e1125615e8493865615cc92f44918f72109a244c25b04e20932231c37505ed10f64bd8a9885870164161443580ba2ed211bc243046d10b61da899688570ed44c9441787d61e9220ac06909e90fa63ca820c835b127c0d641ab8d3e06aa1e9c64925150f1e181855c878309dc10440ed971603b21d9c79f04190ec6136887e83ef003c0fb43ab805229921c9c3ff16450e4607b8c6e871b0174592438b8f3223121b8c29708590d9e327861286cb0184340436380c219d21a5c27b0f890d161dd881283af194c0eb434186fe2e4219fc061170d0cf60318ad086530e1c5a34325870e29f2183c68d14590bfe1da89de85c7153c2f942d589621242162c06506890a4618f8462851b0dec397428b8b8e132210bc65316cd012e2ad804a842b17142a242138416083410c8217140907c6006804f01ea076e18d814e83af01a421241bb86ba170c34841b1859207e20d7c6510f6506b625083ce835713bc26881a980064ab20cbc5a30c0a16820cac2f1041905c62f186d882d7116c3f0414382ae275209fc1e103ca000c098413d8e7a1ce4350839082331c9494041158d3e2c5a087c1e703c229a449e80a715b503763198ce481b311ec58a40d78eca1b7a068c0cb189d033e117804c80ff08bc0fd407183c2078c0c2807119f601fc316862f19e2339400c83cf051e0fbc5fb802319e502ae383863e81531c1c320407f83c2078c0c2807119f601fc0f3861f0c2a02a4229407f83c2078c0c28071015633ec3298b67019e33a413c8c4f00fe1a3400e8bf6819f0eb43298b6700d20e6c100828915a200bc67940ab8ca62d9c24781e103c60614038847304f633cc0178ce881531d7c03fc62f19c901c60f381e103c602a403880ab02ba056c48d807f135a0a5424e80cf01a2198c06b82c506ce050a06bc0d10cc6033c0f18071015605740f381e102b6246c03f89ad093a1e3446781d70746185406b8a9511161e8c2d585a71362269c348875b0e4e16d2068c0cf03c601c4055815d03ce07840ad891b00fe26b424e82950f1a233c0f2894d0152186c1d483a30c3e1854068875b136216ac1a080d9058a1ce41b38dcb1ba6195c33289a3134a03742a1853f0a8e15244d389a9134226bc1e287130dc6113420a862881bb07840f281e3129a186c0eb879d082e22fc17f830b0ee626744d786d315c1036630a83a30eb61aaa06bc1e303c2233c0f2894d0a7e15244d48329135d034606781e300e202ac0ae81e703c2056c48d807f135a127414a878d119e07944a680a903ae1aa406889b10b560d043a888bb0f46150c29f8549134e26a44d786c70652266c16283030aed034630a83a30d2201c4055815d02b6034432889ce81a3078c0f0861507461a4434e88cf0e4e18a2067c071015605740f181e102b6233c306839b0b9a17442b585690b9e26a416289a5022a078c03880ab02b605740f088cf0746)))) (q (q (ReplayFast.packedGroup 6 0x18b421e8e1e8e4b18b47da45f98ae221144388cca85230a44288822f0b6b047c2fc4235820e000c10d80f511762d7410e86150c1a07ec2cd82348437000c5ea41078436041c392862d148d086e083862d0436285a083c10700161e644bd862d11a216d431a86311cb226d488348d18c5a001c2b286351a3d233e00f8eba820f27c446787250f322344005897b0c5a28a409d81070c6200ac8ad48d1877a1eda467c63500161e644bd87250c5a001c4678d1f0aca2342467c10b077a000c46787b78c961eda468c9330b6a39623ccc8d112b61e643928635005642ca4d6c69b135923464ad87990e4a042c00188d10c6a007c72b4a498c5a285a523c02b229d1e663cc895b0c6a290631690f0900718c487a47998c6a28b44ad880313e213743928799153211644c089ef805642f2401c7250216000c31a88d10f331e644f884dd0e4a0ef44f78e610ade2c6c318885110b639743df88110d3626b415988028b6b1e644f884dd0e4a18b41de813b020e13ec04e85b505760afc88345b5821600c409d85b4947f18c479f4a398c623caa35fc63122250dc60158e74820f1e644f884dd077a1a6c38389ad0f420acc28081070d7e12da10dc7250016086c17d800311762d7410e861f03f60dc40544a35843a07f210dc01f0006086c3188c111175256e3928a2b0216256a519c635216928c600f8e589267000c499473f8e7e041a516c00b0a7928ae00f8a29821618b4148802b1cd9289e3198eb4944b18d48774a1b9cae00747924a19902227da50bc63521f5284e2b88a250ad9283600f8ec0940b00ac0128f3a93fb00ac4fcc01f1cd927de158811702c927c64f787250c6a042c01589f11f2e0a4470949f1800623447088bef117527be00f872492b7000c45e47258c6a1c92376c6ed0a21125626d84948ff740743a5c0f520e11c96392895b09fa1d2c316802107f23ac2392c95b075e11643a5862d001627bc31486a10d361c943fd802713d718c47b9472581ea18b439289eb13ee2b642498855108227c44c382bf23bd27de31891f293df188c0fa89ee93e7009c77d49ef8e96256c4f784fd075e03d44f984590c5a002c32689f7100a267c31891de93ef18b4005899f0c623faa4fac0211c9527ce31683f9139127c67f789871fb527be31189ed8016494a4f5c631214927a60108ea69393008472249c58c5a18c4826495b8e9618b4805888b85220084719474b8c5a256c4e489e9138a453c27e83af0c5a002c3a584750ca618a434d888b09ba27ac24982bf22b527ae7a183f9003a39d2445c6311f711d2e22c800b111618a434d874a91171164311874b1f6a1374402914d065615cc249870716220acc44549e993922776316901c939327744e449df82aa03ea24dc39b0c2a0e8c19d849a93bb03d443049c98c5a27224eac57122991d2e3a584dd100a45348a489cf857e124a3a5cfbd1f623ee42b9841124fa1d2a4adc62d001625ec4e28155139e453c8a28fb5203a256c40249cf8c5a21844e4c0032016334445d49c58c5a270c07a886120e1270e001900b137b22f480e49b98aaa13da4dbc51b07b926d6005899f153126c62f486d8935f0bc407d49ad8e0e25e436585c309ed267e4cf82fa9353407c07a9072934b0cac3e7c7cf143921ce4398fe293473f9407b8f8c918f001c1f488c70c4126861fa870f0c7d267e311899d0e0e0f6c3d2c7a50de1267638380ab0c8a0a9c52e43318b8a0cc23d9c98f0f66213a4cdc64f084d266616b85a0932f007471346bb917608741d186bb03f908d611a807084371a3410d4995a1761a6c85c43e984f619341f44993a02603d4833498b8d3625e24bfc32b056123261ed8b74889f49740de844f119125ee327928a92f31c1c3664491867a11d42488a5892c311cc3258565259618a4301860d0c3632624adc459075d17de2fb88b892a3097c0ff494d8e0e1bc249ec65104a124d677f80f51e2124ce1fc82250412190c02884b105390a4611783f9052217e2494c575081d10f611783f9194610f2493c12b041522f645e88ce83771b340dd86ca923f1b34365875709ed246e0668b290666092247ac32d04c2092246bc00b251123461fc8bb085230a4432248cf843a22ec10581fd03f622c41cd861f07520b3c5cb80a905ed086e4998aa70436318c10581fd052e0df455480cc918f0e6c1d482f68ce72a643398b38917f120454c48bd843a15aa45dcb5d043a07f451581fa8f431bd437887a1259522e6326839c915f0dec3a748a38b8e115a450c39d0bef097c2fb468789020a1434388c490ff001c1b2886584f20fa23d3c8650f4d1f8e32787e290c321840ca887f075e17bc60545658c961592446c7411119227e134921b03f9225e3279246911b0acc367488b8e821b2a441cf8101ee3f32440c2bf21d121fe1d78861017a065233fc3850cfe1fba3b9c773201d0886173822090e703dc7c4486185e214bc43084fc90cb120414082cd02522bda0d7c25d035d2186105804b026921361a682ce8fa30afc15647a78fa21e9a419c13b020d17ce2f98aa90595169e21485a6902f1494965447f88fe11b40b648138a5611fc96547058e0a0ac20f8c1f100a1201e2b8885b108e21d440c48058ae2104493e8b1a9007041c08982ac8fff165c21247fd803e37da3fdc0070f291fc606f80988fc717ec2c5857f0c25) (q (ReplayFast.packedGroup 6 0x25ee0c8864f12f51fa610092bb0fd125ee005928a8ff71b3c36482b30df60ab498d86dc832322f40c88b170c6a18b400187b712f622ec01787fa964b416407a9004964700bc80e4b17917a064453b8aa38c5a29a2543cf0701ea3c52534d03f01ea424245ec02d117928d632990f0917b18d401588bc85070bbc141820c917b042c3168a77000644e445e90e49187194c8e348018016474c17d91d48fd344f48748d9711751d5625487548f8b083437986f50bd216a23bbc6450eab0a9c34c46e79f1e03d47c045a3804639820c8c62d0b4606447f786e70ca619348f88a8723c51b9e0aa81910c6a18b42d18003000e00bc37380290eaa372c45d4755955a3cba373c1910d1718b48af45a3832229dc31691d68643192c17d41918c6a168c10081910c5a0c822d1c62d03222a8c1b6c02f22390ae601790aa856f194c34541918eaa168c316832b0ae62c6c42d881105622154454872306da2a8c01487d509ba124c15c8b110d5229a40c8832b0ae62c6c42d881105622154454872306da1f5493484dd16221d0424982b7056629a431a86e704022a8c3e282e5100a200422d88c30eed168e3aa86e7154618b4195857302aa168c7f487e9113f141c66547e982aa168c7f4832b0ae6001c44f802908b6261c4c0884309ae2234311869b155a3bf23aac7670c5a137424982bf056618d43aa86e68ecf18c43168fea8eab000c51a91068dcf18d459187250c5a0cac2b98b1b10b62044158885511521c8c1b687d524d22a8c01484dd16221d0424982b905662c8c58b8a690d522c948ae81918a0e1d9c19585730dce058c0de81910fd24bdc3aa4b259546002c36981df0f8a2a1c8ac4b23805e2a8a55fc69b157d1f163e286230ca61b2c38391e08f8b001c59187c522112c8e00582fa913f002c44f82fb1fd92c7e34d81f4962f2a8c318802f162b18b48ad4a6982aa12cc5344afb89ae2232577c69b0e0e1b22576c02b2279168e32680070b4609ec1288aa704192b86316917c95b7135c34d888d901a22ac44682ae95a312cc07d4aa394ee2a8c3168fce911b22343904acd8c5a40fa556c2790fba2ab24fbc80d13ed21e6875887905be132255ac2df15d92ab60458a1d154f0dd419d4aa38ae62c6c42a87d509ba29dc00186350c5a43948be832b092649a415989511ddd2a861959268952b00ac89c4a8788b6201253ec22506d129e62838a6c94ef12cc2da49f18a1627c253acf73003a3aea538c635218529be0108e4e94d3042c07d4a658c6218d48654a618c6a431a52dc571082103c615280f094af17a435c4a558d361c1c3d049f185c217da49ac56f16351fd60138f1c8fcb009c0108dfa8f673c743adc01d1c9d16d608386350c5a0c84010862d218e0a4473f43218006358c88e88bb218d041e31a81068407199c39141078406041a11ac0271e49041e31a862d020e43ec3168107229e18b408380031b6a22ea101c1070c5a43ec14880211d6104ae316914e8253007479c41078b6a00ac31a81068213055407d84dd077a1aa415f87d109f602744078aef0f86495409381091636056451b411f86462792083c7b309ba16d411a81070c5a002c00389b905ba18c43f2815501f627c449a802714a61eec87885711426201458d843308b2214c42a885b25961fd444787d51022140408f812902561d6c5d189e50dba030413482b306461bec0f38203049e083c1908b2904c23b5a49ac65122151f96318800b0ee64a244c98a550d021f943b687bb12691f9616e856f0bee2c6c2808855259621043f24a558f4e24d6013893494a73cbc9448f2a948f10a450949b98c5a4422463c3870e9d227e3298fda8b6b18d42da8235113d21fe36786cb0a7e26e22dac235020e18b42da810b118e18d4523887f004a29463168f26948f194c3289109220a43c488582df0a1617da4f9c2df0a1613222dac235020e1ecc26e8635148e27cc0aa80fb14a20cac2b98ad910aa216c454881105620b5c3108a1d14a62634794801d0b6a396a529c6351e5a00742da8e5e94a318d4527c62d2215293600e8e6093e718d411a89f29497007471b4a47846a002c929869d0c6a18b43189106945718c43b945b5844a16d428849f38c5a1eda44fc62d216920c67ff80f520a51ede80580f520bd1ece11a862d0c6a3e8a3cdc57313191aee6159268846b041c11a86bb0f76194c316800313e620c43cd88110f660b744f28ba306460acc44f82168f67009c7ba46bb877a08d43db87bb0c5a1aec79d801d052239b235dc3bd0f6607d400183b114ba1aea514c4712595270e19589c2942f008470f49c38ae6332a418c4dd000e216c4188b1b096e157c280842507c210a41f283c292f7334407a8cfa9117410c07a909a8f8b371c1ce8ef28bef15bc06b87c5097508d611a8a2b0bed1e662198ee28bef08d42fb862d12f645122fbc79909ba08d4083862d000617dc445857114262c6c219802110b620444e18ba3056607fc12f82911bd9270e31682911d79222e3cc8107046a17dc316843d111603d44e445f9a14e03d482745f789ba270c3188a13086618b40058003000e456c8ae8ee3251217dc8af9159065617e24e1c1e90c5a1d2c4e149f186562b6492789e4936b0084756497b8c5a0a444f4495b80423902499c62d2289222e316888a91a341dc07a90228f3318b411a8fb50042) (ReplayFast.packedGroup 6 0x2cce59981968e7b019439e818096bf2d7c894912f09be3eb25afcb5f173e3eca5afc4e109ba454a3bec77d0b392d6629b85350a9a0f7a599c59d0b76213a58bc2a10112099a3a3c0bf0e8e030a576c5c525890aa615480ee95731a7c26946738ce60a8a556c51b02a604ba54ac69f09de134253bc5b90a96177c0b649f393e64ab2529c433081d28c65be92cf084d2866363864493e74aac3dc84d293df179c24543198632191245bd2ad079e152c45b497b87e62d7c31f4383888a0f3a14bc297070525863168e04923718b477748f580be246a2fdc0590bf5233e0018c369173018459948a180b6228244bc3b9112d1246031849090f3016c45c472f8c961cba29dc64f0a750dc6030837090cb016447a448980b61222413c013104d1ffe34f8ab88e07019c3ff461380ce1c0a1c5c36507150e0e0c58383051117ee309858d0bf520e63168e588c2717ec2c0861288370ee420d433780c200343128336900b0edc9064337943a0da4045837106ea0cda3dec62d1ec118063168e9c8b4318b4872427184e2033224ac36500c221921b8c27906ca1b7c402421b805a12541b887bd0b420edc944810b09662d8c31a821b1432009453b421b843618d4084810b0c0227f40128f228f7b0dc424a85a1076e233c2d9897b120221e22d0c96106e312541b887bd076e4a242d0802b003e21bc50c83f91ce9168610d802b229627cc8a64371892a1ef41b8862d003e00ac41c43718b421c1c31a801f13de0dc41178a0d87f21912467c5a1076e18b40ef8901003e3afa43cc62d0c6a28c23dec62d1529125610d86310c5a18d408484950f7a21e41db810b0c02233c38a8a5313fb08745ae820b06fa09ec17b8aa9140607e436b864107e62e5a467cb17143247ca43cc4950c6218d4874830710f11ef624a821b0c6218d43de83b70a7a233c1838b6714322832467d113143243d23dec6310ccf18b48e94495843618c43338aec843700b43de88cf16a212544fe862d02aa194c10d8b590a160b7c01284c91eed294e0128a5293fb00b424a83b90f7a18b431a88cf05f6192c4b0897b146125863168635003e2ab2467c4950c6218b44674879803e3a7a3dec02d092a18b44fe45a18ae6168224ac495077218c431a810b096601a44b087bd16c607d443c869d21d12586084801100191ef60348495077218c431a8109077a1ef42d786530772055408584b3257621e454c851108e2119429a860f0b3a115c0eb46ed895a2e5a2ffc02b215d12561dc86310c6a194c29e81f505f61254183815d0dda43a224ac63115da14442808069077218c431a8155021612cc3dd89610bfe0a8c24a91128beb0da41b28283044617d25b3c21d06d200947b445ff804a12cc2ff8f7905b613225b1ca990a220fe411285e70c8a153c29a4b59804a007c7044601876e0da413c8a1d00c20874111800d05ee0e540ad837f0492180405f4b5187722d1e32792ba966719445a3439d80b60e72333c02b0cce452258bd1e713e647a243cc10b10f243b2556d0e5060e3a7241cce6d1072240253bc01f1cc2382c515c21d06d128662b8832b100e1f6c50c46678056007c3e68e708b43168426b832b0ccd25ee3838b5d043a1b5c05483f3053925e6117801103f9240654c83f9133922f6030824e9117001445d480586d209e414187908f7b00ac85c471f85ae13222d0c7070d360cac2b98ad90926215442d82b31152204455f82b10e820b5c2d0871e892b0cac56c87bd10b6204415882db1e36125479f47bd865615cc3de46678d3625e457782b30e820abc33387208f2b0ee4991474b88ea4b2a10dc061155906460318794821318c43168635162e28ac08488bd0322000c4028b5109ba1d2c2fc8507096e214c42a92091082008c1df888b043622ec18380f517ed222e00587730b661a021dfc45b12020efc20648058c5a201408488bd111520160c8880512f621fc3a5c62d021229dc3a58a770c5a22f480e4a77805e28ae53b88bd02122a8a43fc64f0016000c43f821a900b06443278109117a002c31a92bb14550426316810890030b54061436d805e3ffa084c10903222004328800302aa002c259887f01f5042653b810906da45f2400c10914c11fa631990408213064432887e9021212cc0aa80fb0322002c001887e8fd318b400581910c6220044028b51005e45143f4915a900318b440048a18ca22282400c1910ca229dc3188801100a2d440c88a7716c6495458d8571238d2016316800300160644259815501f60424327880510ff22ec10e8a81074607f495d82ce900b18c40c88805005e235c8ad4805801606443278805021207a453b8b32900b18c431681910c9e04245a884dd14ee000c00384b3077a22844028b6323a61f0c92a8b1b0abe10945be887f056648e4777487f8d3a193c0ff8b5910fd2526163894896c7203c89c82dd0fa2235c8e9480580164a2c8ea47e9900a16cc22d9158821318c431686350fd204245b1802900463c9c53e8e5896c7064446b90b896c33c8c53e8e548fd304240c8865114ee002c00186350c621fa48574109805e0644328800b0c6a4a2c0c88b5114ee12cc87582dd0212235c8744b518c5a2d425acc75714012d460c8800b0c624a247f54b4786ca09e40458369049a0cd411187689667000c31887e88fff193c3ff47038c9e1c0a58bca2d0321))) (q (ReplayFast.packedGroup 6 0x18340f0861503ca14c406e813f026a0b5c08180f509f2010422c80a7021203446eb8d7f0a0e4ab41f283d9106e203442b82b118460402068c0a70c2a186c27c860d01a20ac43e88323192601c494a92aa81a30f5430681e703c2187c407925506c6123413d8b5d1095029e0f381e106c6029a020c03707aa0784081800703ce030402080a7805231a2020c03707aa03740f281e10c3618342988135020603d424d800705ae24c40378109008221fc3278423084e18a42af87310202216c40882ad01a208ec3b54041806e0f540f281e10c36183429881350206042406e81e7000e030430a806f09f203d424d82d7126204fc2cd925300e21cac191834b05622024407920924aa040405392ad07ca235c0208d050ae236ba020c3d50082260c6198c4691af375c6808dad0a0e2062425c633190e260c6944101897612e42838dd709be32a2037c03707aa040407a810302022b9401b806f0dc300bc6a0406f83c2079407a812f0262140416b806500dd059e5608d34820304041da8c5c8203126c01b83d511ae040c24d88d703c2079409782f1006e00bc6158d3481bb186c30683a903c20e6c0f2853105ea04d201bc0dd01ea002c62e803681bb07840f2812f01ba0ee40808037181207840f282d7026214040378b470935040e30d860d03c207945d040dd82060b5c06e410383c2079409740dd81ba040460481e103ca2ba46c3860d0c2a01bc679859b0ae2212c0384101806e30bc004928881bb00dc60481e103ca0edc09781310a0203749448c2e81bb0b5c1db806f18b9034664982bb1a21029e67885711ae501be0f081e30302060c19186e0806f186c30a84f9006e325c652806f02b218c4649406f994a18cc6434037981207841d181e5006e03d403782bb057e34946cb881f076e2bf461f812f02621a3416b85011822034425b885b10220ac41918aa5014d03460f381e303ca137408081031afe245400c80cb105231ca037c0f51812079c0f081e500de365c57e812f02620b5c28082ad101e495425b84dd1afe209c1b28c11014f0074639406f81ea01b60f081e5025e059c098403787460ea416786150c3613e4604803719e6340415f84df01ba079c49781e313a6187c30a81e50ebe3094036806f15362bfc500882708a62fdc19e80d0806f30240f381e3006e0aec15f8d251b2e029c0c7875f187d029e15f82bb1a4a185430d84f903ce07840f183ad0736247449089a7129e157c2b88dad067a1d7c2478c73187e11cc05380cb138e30443468288929f078c0f089a703ce24843068615141e166c19e80a518e5247630a861b09f213746bf815987de0f4201bc3a307520b3c30a861b09f2079c0f181e518aa137426f8d7f1b2e209c6088159129e247401b83ef1399056630681e703c2078c30a81e501fe063c4ac8c3f02b202042cd896e98ab07840f189d3146e05640ab925e981330246c54c2f80ca126a604cc2f18aa35dc1b28c690c6a007468d868d181130be0f281e7104e302462a81e106c630ba631c3b725113176944849b8c1a126a62acafd020e35dc6a081e503ce209c0108c0898a70fbc27e4c5183ce07940098403009d313e37986710c7d313602f8182988b007c6624c438052008c5f64c339886361c6198d92988711742308da8988334e40168cb8987b11644c04c3783ce078424080c0960730dc62946b183ce078c0038b02821f079c0f086b1021d30ce22d845f18c12fe6112804c957b18340f081e30c2a060c0c083390b3124c630d860d03c207941db800b077604bc09882f10a6114160148d5687cf007462d423b87460eb428240938c3e18541de8a010476024c08483e701ee2af21f3cc35077a186c1d4861f075a0e6c61e823305e618d45fc8cb51a1e30cc68582db067a101c68a83e7126130f60f381e106c618d4619cc3317f130d600181e703ca013c0268635044a342c1fc8c349873009c0128cb8986f18cc6394c35805e3452049c3bd0c3e1854500809304760ee4034800d001e0e8c1d68266812708ec1de861f0c2a28040498413150618d403481e703c200740608c5298670074629423b877a187c30a844c812701c411d8c3301260ee40064c33877a187c30a8a01077a006c20d4c2f803a31a2615c62d1a89309e30681e703c2187c05f80c1050a1212611c55f064601c243ad255245221d425d4c1d8b8213e260cc5e70a69303603180c6980b12fc5048bbd0d212f9e15280f297cb192452e41cf86fe04cc0e74be397ba473c2ba908e97bb15c42b7909697ab0ee49824bd380ba0032044c08909892f2e15486469793082417944b185360932154c4b105512f161ad82489783016c12f8248844f096411381fa8f830ccc12847ab8f561f02576c35715d92ef62768ab8888f0c34223473f89be0afc39f87d08dab137c36a9238939f137c4e7487d903a1d9443e4bb585e2082a3d3c0610f4e00325d8c3fb0c8509fe2dc85e302d909c613f8270973f2e7c5d7cbaf0ae215cc8d54bafa36a15d48d14b9fa116421c2b7908497272e44833905d0ade416a5c8d2930aea15cc8774b8f8f0a17bc605820c970f0e2c2518369043e1a625bfcbaf09192dbe00c81fc93ab27548ab906f0aea450a4eac9d50ae615bc83649d593aa41e25b6c4a30cf60a725b5c5bb0826167a5b4c0690ca609325b3c5bb0b3d21f639188ab10f9) (q (ReplayFast.packedGroup 6 0x32f41958ce0827f03e42c9813e82af078c0f3875e806700dc0198c4b01ff00dc0f381e5003a0d82019c033006e05046668c7f0d5207840f181e5197a0afc06581b501fe25640ab8968836b00dc30681e3074618541cd81e51396029c19f8ce10a1a1b64265871913b5032e01b83ad00320a8a019c0370282333463f81e5036a032c625829312da101c1d6803300262fca203c1e1146e078c4e9803715f2055e0ab8cb101f20f9e02f8180875b0e8c1cd8bbb0676029e03080a6852700dc63f82bf1979032e01b8c7f075a0a4c0f281e7104e2fcc0da80cb1842005c05d43ad806e079c0f18081075a30821e5c59300ce060a1d6c03703ca079c63f81b501960d865f98827036f00a46624141806e31fc354861b0c2a12cc26f84f9028206d40db891117e50a4e01b8cc5014618340f1861f03ca3324243845d130a282c07e8b06836f00dc0f381e301963084319875f196906d60f381e303ca24bc49080fd122d050601b8cbd006e0a8c01b8c7f09be1854354861b096613e40f282bf12da31540f3892f03c228dc5b783d10c7a2c3c2a4830b057e137c0db885b10221f44157803306c2050414981b4836f152418584b7097217340db87eb0f9600cc0a0434b8d6630e2180c6a10de90a8e3198cb4819f00dc01080ce847718bc66840a7814e079c0f08363006e31040538167805600dc0178cc4814f19441db92bb03ca029c0f3882703c202fc14082a306c6059c01b802b19b218ac66840a783ce07841b180a7004200dc00f8cb8840b0ee4068406f8772002c1dd8abd00dd068e01b8c4481a318340f381e10c3e0d2c06040cf80562fca053c03717e6079c0f0836300562ff2037c60d0c2a0ee41dd859a808319349404037806e0104600806f0046355a049c27b091901be01b8041180201bc068404181a201a41dc80370082354c0d1800d002219a2020c0d100d2194c049824d006e186c30681e703c2079441380131aae106c02680f501ee126c0178d31014e08140204093806e079c0f28093019e343a049c0d1006e07a40498635051e354a0d1c03701ee03760848d5e8127024c11d8d5281a300dc0688c3103ce078c6b1875f0cd9034601b8d5b0c1a079c0f081e30c2a079406880f501ee323c6768d5f0b36063c2b88109124626ac4a98d53006602946008c5b104e0eb2068c03703ce07840688c5b06c62bf41d640d1806e0374676806501a22af206ec1a30c1a18540aa80dd0b35068e01b8d5b03ce07840f2836519da068c69883630262316c28083cb0602357c2b8881910aa21041ec8d6704f6043c22c8a5a87b3117c52d43cb83c200dc0d18d3103ce0d8c2828c5a875b18340f381e10c3e0184569834b817e0a0424241a3806e080457e802f1aad04fe0f081e31899037601b80d186021412037c33d07cd01062988134806f00dc0f281e101ee04c41dd860d03c618540208071098e212c93b81a28083010401b830103ca078407b81310a5220dc630812f05ae01bc30683a30c3e0e6c19180d102aa0cec158880f245203742af8591051a361c243834b1866104206ec1550e5600da068ccf30146366c259860d03ce078430f839b06ca157c5648595090e367c35e834b1b2630cc3b28a6b10f901be01b80f7075207841cd81e501ba04c2020c06f008200dc18080f703c2079427f8001027e0f2c0978501098e0344613802915e2317a068c0d1002a003c0118a83180503462c8859305ae000425981e703ca0eb4008822501a20154404880f07ca48243ec8029080e2b4c22c83d8880f157c5678c1b188e2a8463d43ad8776186c30f84070036087431486430c960eb227fc06f006e03dc1dd84ff001a183430a80650836167a1d6c61f075a1a6227fd24b006d01be020803701ee0e8c1cd807100de0cec352865109fe134a425c3bb24a513fe01b83bb0c36185495d84fe906f00dc07b83a903ce07841cd81e506c62cc2037c1e503c200dc07b81e3030604c41cd800103ce0c0402083a9025e14a417a806f009e017c621406f8c36079c30f81e517f2101a020c041080601ba395c07107760e8c1cd8b41067501be0378c4286cb07840f18065030501be01b80f70752079c0f0839b03ca04c4097852906c60bd2020c03701ee0ea40f381e1073607940208001026204bc027852905ea0d946214041806e03dc0f081e5008214a40984041808201bc01b80f7075207841cd81e516610f2e01b80f7075207841cd81e5027e0376097852905e901be01b830101ee0eec0f083a307360794097800d05ae004c00c801700de034440780dd00e20cec0eb86a502070f2c26940dd8fb2157c2c8802317ee2fbc5f48aa1182d034615682b1064601c42c880d1057632b41958c8281a30ea41d183ad073634b41958ce480df309c6214041806e03dc0f081e30c3e18540c18593008213bc956806d879a005c2294041806e07840f180f70306164c02083a903ce0e6c0f2806d027e04bc29482f506c600a4581406d806e03dc1dd800c8083079c0f1861f0c2a304c3af8452806f00dc036804100de1b82067c011019d01be57280a7093501b6020806d001603d429e849a80db01040f081e5025e0bc4037806d006e00bc645406f806e01bc02080dd15ca034206ec06f006e010406e849a82031944350928081bb029c068c02f1a95029e498853c808301bc01b83d50c36) (ReplayFast.packedGroup 6 0x187e2f092ca822704c409b85570225186e0df81308c2b4b541c8852703da15142f08291170615f40b6420b85e214bc105460d8ca2193436c4301865a1cf2105d2cb07c20834105863d060219fc37b45fb84b609b412442c18582393c72e82bf1c210b062fd8e83058238522fdc2bd057638822e6c3fb079d166e2f383cf093e13122b4c6350c5e4222148c4d10c6e1352019c69f09de00ca03dc3b7001e01fc117829100f615920f3c3cf0892079a2b2c3f900a1157684d862f20b514ee31790568a0b18b487d44ff8c9e0642019c03309a1132e00380c2806700cc4f94271806609c2262c033116d12c60198a3084ff00cc13f449b806629da223c033088d11fe0198b7e888300cc2fd44398066222a21ac03311750fa601983e8886300cc47a442d806621e21cec033073910ae019879e884700cc2ae4417806611fa203c0330fc50f9e019853a879700cc22043b3806615921d6c0331711084e0198212875300cc21a42638066098a1d1c03315210e6e0198a0686cb00cc54b436180662ca21a5c0330f710cf60198792846f00cc11b42d380661e42168c0330ed10a8e019842c852700cc215425780662592121c033136508f60198416847700cc4c7421180660eca102c033132100e6019803883db00cc16941e780660b420f2c03304ad078e019823c83c300cc10841d9806607b20cfc033033d06de01981d882df00cc0b7416d806605b2066c033019906d621f81b50002108a0dac3eb087e0f3a0d1c03300c60f7453b8426823b05742b4811d06222e6206cc06301b105fe0468b8a82cf017c0e38bfa8283003c8fc413f81de1314258411f837e217408bc13102270c440a9410d87e21862037c3b505f500de214840a806700dc0f381e50066209c037410380261e52037c03718a201ba07fc6a5099903761da83d281a3116c4c340cf8ade103a065c64b0c51029e35181f48143000c08140938a4a230201bc03701fe187c30a813f08ad00ce01981e703c200ac00f809306c62ff2049c093006500de0508037019e029c62f40a1806e029c050407f802201fa050c033004a007c0158c5717da1a345734093803e00945f6407180c62912037c033005a068c60340378c1a07840f1861f023e055403280ff006e0c8c038818102ce03e4084884f042e03440838ac90282123413d86e0806f047c01b806f019600cc0f381e1005634f41b1802518c901be049811f00ca03fc01b80a100de157c01981e703c20374086802b004a34c41b18c5a821b019455e8033156a194c30d861509ee043465482fb0c623292086c03303c2079458d84dd10b620441588113022e257a06ec03303ce07840158d4106c60372049c11f01fe00dc05080330c1a187c30a80f902fe04242cc80d1020e085c427802b0282024c6a040a180ca07840f181d7030603e40848da2806f00dc07f803303ce078409f802b185a0d8c0504037823e03fc08682d7086600dc019802503ce07841b180650066078c62d82b1101e48a400f840f17da157c3468c350305043607f8433021900de01b83a907360bcc086c03303c207940868113022e2572086c03303c2079451e810d12e903fe01980ff005634d20b3c60d03c2078c30a80711422060207fc03303ce07841b180fe823f00cc30681e703c20e8c30a839b067601c42cf811f004a317c1b1833d02ce34d208fc39b07460cec306861500e2167c24d811f02af1a7c0fa41418066079c0f083630c5a00ac6a2413f82ae2b0208fc03303ce0784318802518e600ac1b18d4a81ff009462f40dd804a31a2068c0dd1aa5033e01280328143009460d40818e822afa019c03701a210a404086b11842000c0198cd9014203ec562813e814300dc04080f9199a0424660803703ce07840f280ff18960d8c65c80cf104e059a040c0a1006e020466480d1198210c466840a1806e020466480d10852079c0f180a119a22ee421b811e814300dc068842903ce078c0508c21086e3342040c1f5010200dc1dc803319b2079c0f0869f0d3a30bc07f800d1896004c1b18140810300dc0408c2101a204fe660843919a102060688429006e079c0f1805d1602020455d40cb81f2032a087c27b12e1034601b80d1189603fc55b813e81a300dc0688cc9067a08ec0da40d1806e0344625810f036d047e3af8c20821f00dc087829319c200dc0198c6319b1043e1db80d1006e00cc66c840f107e210c3f3880d251200dc6708c4b081200cc66c860d0c3e0e6c08f8cd509161b64087845f040a3372087c3b70c1a185434d8629259614942cc80710486043a102c1e703c21d94535881c823f0edc01b803319b218341d486150736193417d8cdd0c521a7c65e82f70b321884038811f1971034601b803319b2079c0f080a700c20814670829301a230dc06080bf19aa1164134840b107e1f9c40e899f19b90346030840901a1081603083b704090a4e01b855f0aea15bc6588ccd01f20d920dac037198a059c01181b48283033c65c413f806e00741a5403380661aa41d483a3059d032e0f081e3079500ce01b8ad5006e00cc6108157047632d2019c03701fe312c0198141199a183430a813f019601c42618293014e167a149c1e103c60f9a065c03701fe312c0a080cb199906d63598cb8827f0a4c01b8c7f01fe312c0a08ccd027e32c40c780cb006e078c03889cb0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45225f6c0c109062fb260fc51902d9306e118836498333ccc31a8f1a824322048c081212181305e866863522e924fe49f91049823438c31a919698132fbc88047918f22302489f850922a93026285850f226d301e7ff8c038c5e4072440c88105760af47e9488191023e72600d1890c5e43125fec62f20592fe6813863520012fde3178fec97e718bc8ae4bef8c6a46ca549c1e315252fb6237816c915f17a445747fb85be1fea1e8c3d105952fa631a90309773402431a90348aff17842bf846502d92ebe55e82ef8b1205b2151c40107a2155c0274293848610fc22182a30526123a174c2ef05d203325d5c00f10092e861018bbe8e4f193c2c8841e82331c9c08c44c5800613141f04b8989522e5a5bfc6a309a91aee2b986bb15b12dbe1478911080601fc4bc822f011a2e6c02a4b478ca60e725a0d01d076a18b480a4b3f8c6a405259bc6351ffd2cc61408061049a05fc0614b2980ae037c3a34b0f876e041c0064b07873e09843d149a187de18fc4d0870b12292c0e3ab84529603093c39c85c710cd1cc606c8731067d2a861f78aa095ff18d47684659818219640614afd800e00040194595877601942ca800c90f7095421b887a89c343fc15f90c489b7136c7c5903909ba411a26dc4db1f0a138481a4af9a01e400415f8f7a89b7137c26d8f7e8ed3181c3078c1e86df0eec00583b70ed102be1b780ae8c6f18dc0fc4af18b8e1a42394c72914112ba68cf802f22612b9e2a684a70a422bbc2e3816c95cb182430b853295ab10fc0b64ad3800217842f280c6959f000c1788a8295931c1c0558645054e08ca55cc4ef157106d623281b493631bd4379837b136122761d3889d114a0a9c3224ac180c60f9a55ec4d509a62aee28f8ab789d605b24fbc32b0aea17f620888430fae27da04dc0990bfa026a557c4a708a52a9e31186cc8943128425780c0954b4ab405584a907592a861f0859b07bd2a6e1f08c1907bd16c62f780bd0b610e0e00b838283cf005c0f340a189de1a7c1e680a125592a5e2a4832706a210ea548c4ab079d2a3e00c8434950704cc24c86f4924f249c1f04a7788ea1cea535c507096d291e2808510948b18c472e4a3d86ea0dfc0c04a378c5a3ac2518ce031be637ec10d8df49423206c2e44a0f80ae2a3a505c6a5077649ba503c6311e1d01f6112807c904f4b2c49588269403179460549f3834a140409b40b580c602d24edc00313a714944e6c4d5088f13449658b830bc216e4531816c880f017420343c7869a111a0c9c0fd06860f1c59b81929397178424f816c938f0964066837b070a09424dfc5590e250a6614c83a70732194416944c58bce13124d9c0130a2224443478a990a9617042f381ad02d92676383869b0f4a0f6c4ce49ab8e0e1a6c4c585c30d9510e621c862892b3135c523411d8c9e09aa058c52d08e20f7203ec209076a100c0098911051e047402884ab001a02c403e895890bf2154420885f0821267e2c98445087e110c03384e702da255c4c8c5eb0bde2cfa4abc18b03060d444ab447388e608ea4c7c45f086610324c2c30d042e1dac4ec80389307014c5cc83d092eb278441b496f92aa09c44b8496d817e2064063496b80d20f9a2cac06517fe16541628339042a06223d1c065049e0934199832d0f4525a619c833e87ef146c1fb496585ce03324afc0670b2e25aa3d1c26d019919ae2c884d2870f0e1c3d1444f869a2a9a057c5dd015e19ac227495d8c2e153c1f0848c92b30a6c077492387de1cec46085450bce11941d6816d08860f3248ec5e10915211e19d8377049912fe25f835d137d09d627583cd123a20b4308860508b20f6c22592ab1586000400986230d4a1a7c35184250cca121c423828104e91af6017909084eb18441ed86050c1e14e4332848704ea248c16a80f30d060e6435e492387b602fc0df892312a7416431790909247248c831894f8c5e4292491c62b005e41c213ac275118a0a14079812d017d211e0aa884704ea231414280f3068202fa423c847005e008c73886331c99211e4918847218218cc8c04847908e24be0108e98908f24bc423898712630084751492f9022008475082c11745248e89a8faf222e3b7c8a0818f065615d44c3893702c5247655784ce922f108400092aa922b496c586831d113a2302483c54d02d90b461ba82d091eb0d4c06648e987760ee42f1859891af002c2f785e702611ade18e80cc8d5f0d3c19ac33501991ab635688e50d5e241a356c6b70d5a23a245dc3ff255922de00183ce9117054c0b683110bce04da3d1c5f103a115265a48828893b129c0b6417f895605fa0eec1dd0a921e8a06dc49d01b5222624f92ae90ff0d341bb80cc90f301941f4447d88fa4b2a425c4e702d920de329861319fa165c19c813c904f49ac24d838c903312945f347eb87420e5412782490c9a0a223f1c061039206fc05e82510fba0cea1d9cb7d0a4e0ecc23a8471099e14fc23f46758cea2efa3e5c5590f7312840b647198e32432a3cfc6351ced1e4e2f585308f23405c811850720351da62f5812f0a6d1d7e866862f23211cf6808872b8c6a40ea0e7c1cf03a5198606f86608e3318c485f46e19756435487f84e11f411ace1fc84fc8d630d3c0c446a98c6a4452346c889216919b640888068cd318d45d742958c6a469206dc29501b518de1d083a7059d) (q (ReplayFast.packedGroup 6 0x338c339908d00fa008c720498b988a0b2c4c54ce58c6a416a671c673211a00bc83644978d3e03dc2238496998f331c1ef4cdf882e0f72339ccdf20b619cc8428ce180322a82339d09919be416c318909d16961a7c33983731c82007c7fc4cdfa132337c28986330c6a42748428c3909de2ae41f7873b118e0f3266fc6332132427431a908518722a5266ec02f2119336e2de859e93a71a8c4e94cd985e20572451c57b17790ff620083fc83b710945be88a2809f076c0274cd78aae154c02744b18d4a115c22984ef09ce193c2588ae299ab4a8406649dd8a4e03dc267478f93ba4052192c78f064a1bc2668c63522e5241e2ef8906999f071c0604ccd9bda3a3c2198ea6999318d47324a9d953a4b62663c513082d13a62749126998b430431a91688d7317b435c4cc38c5a385a0e7c1cf0261330621484d7081e32fe93e92d0997b230439d8cbb8a0211640bd4cb98a4e03dc08b491782a60534188891686bb0d7450481d698bb0fac23283de89a70e84144409b89a628ea02ec05d01352cf607c8b3d1475119e2338c5c996b13bc3ff819f079932ce00b809e99630cac1574c6f87f60f3220fc46918dd06d620f81b4987703dc29181cb02252a4e07b8b44922f03dc42c45798af209d448b4a29909e06dc0eb429189d62aec5498baf05220f7220fc4e7078b0fb41e641b5878a06d420f8c4d08e230ea1e2c3db0c462ac427384eb07c20fac514816c822f045c09b42ef81f232c425383c507da0bbc267484b8b82212a0f1c1e301fd32c62dd85c1099d32be0098bba810f0a942558087007603ca5d0c765174132b62738c4c86b30a2c3488359105532ae7b68f710eca3dba654c4ef0d3e1332653c4d5099e1a7c2e8484d905625544264b65888a019c07c895689a7188c2694ab78a962ada169c2d3049a1f741cc826687b72d9428f851315aa11941ed8abb07992d96495851f0a262b5455d8c4d122d107e0da8c4d083d10860cf838286630cc41d4c01707510a9e153863b16c90f2e0318c4d02da10841e5834901f22eca24ec01709de2b14225849d2559304e2248c12889713ac22541e787de079a457c6110c2e13e424847358ca2035606a88af0e6912461f583cd093e24aa058c64f036a018c05a847514b212440d185df0b2e32dc058892d1765307e2958c1e994b0fbc3bb47b9836a153c0b685e70e750ff61fe816c8e4f2b5427587270f720f3a650c0f70a71327e1f780a0955f045455780a0976719640798bf507322eca56ac44315a93276427857f03ad326e13487c6987709d40b6429b9052017c11c80c1053630ea64cca590b7602d264bc73b0a8a105a058c475016210fc1ee851b02d9325619285ea99072e0c64183e0992718b482f4c918c5a431a417c62d20590f0e25c882f078514ee29d9088991f18d48094c4d8b0a3132646c0251ea9322e00e8e8e9913009c7a24c878c5a18ac31790da990b18cc7fe4c8387ea05b2640c37d06ea0e641ca8267049131fe16480cc983b4ab460e83ce8d6f0a7c35b459d80c601c406c847b0b7608e406381cb0b3919c6861905b21de086c80344e9a26615bc894403984de09f401c887f11791016296861e82e31a8c26884d507760bec4a681710e0e13a4338827f080a18fa63ec957079926ee28189bb259531ee22e81a098f3003c1d448f586ee23d263bc3b7257d1fe618d87f898eb098402d87ea969b02345a64c7186ba2eb2619c05f018d2f4e01e84af01e5209e329868f986611a4638441d8a9a14ca1d4c3b917a50cc60018007088a49ac1c183a900e61a3c53183eb08ea11c4198816c87530ea420e882698e7008c0178e4c98e3001c9358383196e14fc2a98c6f88f205b2634c0f718d131b6017905898d700b48004c6980564012632c02f2165318e316900a98c300b4857451589d2145426649b99372437262fc0251e3d2aae1f6851307c1052e555814a98bb11dc0b64997932e00ac62e4997932e3c040108df2932f009c01289968aa315440fb4aab86362aaa62ec025003e37e262dc4df24bd251e4a3878898af0de405f4c5585d2084a3aac6450eaa18fa3bbc7770c7d31461d3839f04ce211c1274c4d8af205b20b8c707129a1bd41c08170955b2ab409b4c4986fe3122625c5bb0372167a49dc45108a6170449d4b3180ae24f42728360938f0bc409b49838026260a1d9c0f7076525763268b308ab315644ae499f84ba271a08fc0f5023d068e23a81a282cf18240b342a380260a8a30ac0f9133d0dce07b861486430ee419041bd86e606f23b4c769118d253634d894c8cd71a9433545fb80b617ea30dc0f50c3522262dd8888988f002c3144b6b8bc22daa113c011044d228600a88a083db03dc0f642d1861e0b424edc48107bd1ca61a9872893971a8c4ed48c78b76272a2f8c5f1118d12263268488923f1a7448f4c458e0e1a6c36483591315310e37a85e90de5310607a813081e312bc02480f0987f004420d4c3980062a82552c3cf154a02ac38386090eed30de8958c358c5e42b25fdd16f0c5e42fa548c003000e031c0608bfb15222fd2572c0070502031a2f5c6f90de618e457285eb0a9e05b2619c653196d2fee00384a117f530c600383e8985f18bc7aa4c2d800610d2615c4ab08a6113404392ac984f00bc78d45dd8c66381a0dec5dd03793096251848a984718cc8e44c218c66) (ReplayFast.packedGroup 6 0x151456a4d1d80563c1268dc02b2005257623d895d00e1047601784b30239344e868821b200904766898cf11a3602c44798d13051e244420186bd087e110c3bb811d0aaa13e268dcd130c9e06446788d198b424342689c02f1a25288e5118f269a2734646894c9d9672327268cccf10042009c6fb89b31e41344e6898cf1004e3c7a68acf2108e63ca2689ccf1004e2942688c63121d1327656a8c9c9a1f009c6fb4d0d8c6a342e31791ac961b009c5864d098c6a341e31790369a0b18d468241d3872e074a682c62f22dd340e31a862f2375340631791ea99ff18cc8d84cf1805e33c255bc6a5087e17042c88ab7000e12c2571c62f1fc12ade2c88ab90fbe2adc2f4c5e915c533ee26b891097972f2c0284cf98042009c6fe47b98c2e183c2398ca50f72230267bc027185d33d628d8147039d33c667884ff0c9e0ee467a8021004e177695d85dc99eb33c427f864f077226cc01392bb07bb18d43198f588163193c05a858b193211d452c80b1047a0f72679c0211bfd1af632783b90d7933c61dc864f257633b6319862f23a533ae3178eee99d3008474f4ce7805640fa672c62f19c7008474e4cdd804e3d82663c0271e8d321631a8b6c98f718bc8be4c1f8c5e3d825b6c62f23312ce6238858b091d2c363178f6a94e7009c7af49e78c5e472a2e8c0271e9d148629085d1099925ee015903092e31ef47a7495b8c6a467a4a7c6350c664672398c0271ea51c6e31791888d7b1cc4314449980c20a044b8444781ee1e021e4cb9b20f102ce38d86bd088e02cc3e4849900fa0f246638cdd19c50f264ad894f00c209e414187470bea01f462280fb066e1e041e482d50155256e58690588f9301f429588c115421cec4578001002e307c1f48c6d04c91c6e22380b316da2b0c59c4499888e1af403e80b316da0bc438d8a1d09321f14319862f1e2e007472347c58d361f1224cc6bd01660bc450e8a4a8497193413d85db0c422a2c17b839506ea09444f3824a816702cc24c87c90c5e3c5c01490908f93126405984470d7a01f453f8e36893302cc35e8b6d00f612644ad838b18f618bc85490a3213e2e6c84844998d7a12543118a1d06d2088c03082790166111c03e8b6d0f920bdc1ba837f1902092406380bf089605fc65a894f09311f2607b878112da0d040e587c8893329cc82c40b3888e1af403e8c8516da01ec46083ef18722a8439d85010002005c2f383e918da122c5c78b6f0c2e12444bd8b6b1536135c24c812f05ae292c67290a101663e4a672c62f2152428c2fb909e98f7419c82c905d18f62e6c1c5906099c738fc00e8f1498f7419c83290591e2231ec82e4b39929e2ce2642cc8520a931b61b48a1d08da2f9c1a0836296db2f945b684470d7a194413588b90c66424c0148f1897cb111c08084470ca209ac35e849516df24544608aa10e76128c00085e707d2122a5b6c4470d7a01f471b88b916d91f1638387c496db0074788495b92b6419244ec89d17c92c3650e82f116dd27ee316909087af0f5c424427384e627ea434c2250f8e0fe454c8b6d0c851a1e4ed86870c7621a2525ca4b1e21178e29485e2937726ec3414a5580b616ba506c225141927d60b683f30a7520ce2928a548d7b1af44fa45158d46183c303859f0a291af6223883318da1af45864c858c5e41fa636c833088e31b459ccb3920c531b66608c6c8d7b330435e4b0d961a314c0158c8499bb18bc0168ffa998f2dbc82c456588061592660c9b307de0462561c6a309de2d9c6228aef07fe0fec57887ff158616f44834c938e0e1a6c649869b0d820ebc297867d1299324e1d7852f0f492dbe0168ff4966b0aec1564ac99926415a0b8c52901ee05c426a4833906627d636c9052906720cc22380211c9226cc0179094906720cc2238b6f159201ec4fa8b35004200bc83e8f8f1c7e0aec5d18911101e135c92a92d0966b420484b82dd0a0e0084725891109ae02cc7ca49f593660fbc4fa80211c76383c15d8ba3101e495459a8848993f10a41474c4f922233041474ac996de20cc2238ac9193e2c325b3c4ef014206ac1e685df16cd2b264d98c4f1591327e64f802f211d327e2778911004200bc71f4c4f93662dac0108e4296d70fbc2778c9f0e762dac1e64b9b88b606825b7c447004238dc4d98c6c967318ac82f495b8c5e429a419c44710661af44d9895a929f18cc4a74b0d8c6600bc8494ac98c66008472346bd8c5e1af24e4c49103c9256e31789c89067111c1da905f0c564a24831478380561e0a36cc62f20e1157629384968a77331c1f044478a7618d464943918a4e0e4407b844680f7157436c8019086a01ea36cd0850c5a426a322c8510f7e20ca295c7070d362304339897b061214ac10f8645075a3112339c73b04122db4586464585d203342ec820c8acb004c0298147183904661da869b0e0e0bec5648645072e0c3c18a8c430de6313c55f81190db102ce15d931680f7256c836807b1366337203dd06d210a256c5b78cdd076e00443398109001a00441178a9900f62ce42b280b305512dbe672908492b7256c83645e38d460eec07b856305e22dfc2f186f88e5b25e44888b9b045e0a3c2018b6f0372212c25580548bc7178c60a872d0c511ffe65481ab0ffe25342f181d882e30eec0b882fb0e5a2532339cce719c60c1c720867300464232673cce5210a))) (q (ReplayFast.packedGroup 6 0x24c3d34521984a1cea24bc915194a29741d387128387070c24b89b307de18644cb44978a42070c293849710b31e8c319868c8f472c5489745218386148460c46bfa26618d485e4521975e009459b424b8d5242aa10ad1150c5a44720e1c4090386024c49588c10a4e092a0e1c409038602cc10a852701ee0e4496583e1092e082c288862308b218ec5c786bf10b20b5c2908f1d1e5e3cb44228f288a4314844f3463b84f615ac310863b13751afe29392cb08b2125c07b8409171e216416b87a30d7e261c421880d123a25fc532491d803a39423d1c5210c6a1e8a290c987108620344bf8cd0842b10241258521042a247478e8eff1e5e3cb4794832b0aea2e8210ac5250d46085248ec52117791afe35f90de8a431484699424b9862274c12547a38c664702290c8690a41085640b8b830429148631a8025003a38aa10ac833123a148424541c38812070c10a8bbd05dd085620481c3190634ca0e1c3bb01f2019400688790a4e0e449658b831502188c245891d0f46070c0c1821513b9320e31a80251a0d293e2938a4f2595308e3168f3a97d718bc8954bbd804a349a5d7d015004a3cca55ec635225529a600f8e648afb2ebc2be8abc949f2e0c53448fd949e437a177c8fd1e4d05be293810d15560bbc65c85ef02dd2eae00e8e4c9717149c5c192d5118203dc534c91d194e122a3fec0250ff9279e31a8f5a93832704715427581f215f45de416f82de15f413a494f91821cec277851f0922122a49ec93d1bf60094714493d803a007c781492b91821e9e39d851f04ca115424584a3196a245201ec3b70f4e12044ed806105021a14061824d095a00f40428b8a88db11b4495459581f216523f4c06112791cde6f487811d111286250829a8b870a6c5ac457b80be3562047c02f0af6023c2e1802b18721cdc07b8ce5122213bc3f447379872279a2e1c57b011e00ac328800b0c6618d44a780f7257646c22bdc02f011e15ec39b8c390b8618bc0158a68953b008470c4737811e0424005857b023a1cdc05980f50ca218cc015894fa57640e239bc10900161944319862f0e6e4aec5d247378f9a46622eec4ef1221170e010862f12b23a722c1c0211d5515ee017808f023a357c61c81e481ab17c439b408f81aa177419c833f058a15ec0478651076a4a2c2ca8d670b860fce1f7889d122a2a6c5c48a630799023e2bd80d5058a33f42ee833907e6160c02f808e87e7194434e86c107e515ee06a857b0bb9160e017894e8af70ce402f8d590ca233f451383f3805e3212054c9730dda02a205ec02f18f5023e1db800d0036023c2bd81890302160c05e8c8307be0fcc4834a2780be2a645d580bd06022a724fac51f13e922fe3c088a58a92171454b489d90760fbc1da805f037e325c2c189570a9217141e647ab804239f214dc1bf0535163e0108e8a8af7017c2c781c70305035608e85dd01aa01846ac857b0522170e0178ce48af7177461180d500c2356432883b50042289a29dd2390f5648420f2c62f238d0356017924b01aa308c31a8bea81ab308c2ee8635190a0edc45f8a9907f2144406a865119fd035623686a50a7614940f2857b177a170c06a889d1149308e08e80b318463584317802f12b200845db8e9c98473584017811d1ace308c4d98d478042351a6b4c2dd10c5359e34e8d658ca24a026b0c02f1ac1358e3178635236d35866af811d0166358431a8d630c662e926b1c6330f9a46726b0c69d0ca21b046424d5f823a0a5631782949a3b18bc8c64b31802e2a82552c021005638ba543c40300262a924e4c4e5066a2cc22eec027023a272405985dd01ea03e46af85dd0212009c08e89c9016603d40018d1d154200bc0158a869abf00ac7854d5d804238022eec11d12be009c4e480b3076a00843288065001a004c2ee4d5b8042380a67fd2bb19fd32761da8c9c99a318cc668429780ca0ce467e8297058935661da811a961b18bc7e749c993922c34013802b01ee18bc7864d5788b6296a6aac50110d927260178021004e2c3408e89c91bfe0a444b08dfc9aa73c146a8c62d1e1927260138b0d023a257c148891109de34a234bc6330c6a469a324d1710c5a4632148c6a52502024c1f78649139213bc273891505221a5c52e873a9a9f18cc81c4c6798ce45c26a6c6352065352e57091689a9318bc7584a27a576289a6a3c6331d551dd6138877501992566147895912213516315917c961b00bc5864d438c6a468a6a0c25b019934fe3188f689a7b18bc8c349f385ae27ca69dc62f208934e6758862d1d1934de31a8e8c9a6b18bc3198f729a6718d46174d2f8c6a3d422d7c3b70b5d2c36586895f004e34bc60f4d318c5e3d92697c11d13660fbc010886f1c0134b63178ea69a5718cc7b44d298c663d8a55bc6332371109e31991a6833f1a942c8864f000e000c1b38427156e110c266819f2559225e3169104823b225c08e4cf18056402208eccf1023a193c0138f2503220bf2381c02f13cd184e017917a812b165c3818613070a0ce467e82c5017a02540c24cf7805a409a048c829012215224afc63519ed0e0e381895f012a0b120dbc017036e0e0a693cc63200531c60848770947328e478f48378c5e40fa1c2c597067233f41628c71106e0e1439c4d258c6a3d12691c02700563c1a64ec0f502351ee664e864f0f7134860008aa09a3f) (q (ReplayFast.packedGroup 6 0x43421e80211c6618b4715410d8cf60534025803d07220a441ee810d2496073c05d80b3065616ac4f2467b829a012c01e8391052219ec0ad878e8cf70e440a6804b007a0a441ee924b039e02ec059832b021a1afc3e785ab901622a44079229125215d41d987210cba412a2bec06104f228745458c8105ed0536015814c8abb28d431690d2829b0b7c025803d07220a442d5857d087a056c925814d05f20f2c2ae862d13f115762ae8fad0cf6399233ac01512a115f6025803d07220a4492587850afa1afc2ebc295216115f61c881cf01661c0416f804b0b5609e44348369143a2a2c17b839506fe2bdc20b86fd09da2a9c37d863d07c2140436e889510222efc195801f1cc2131e3178ebe85230a44263415b80c209e41b48a1d060e2a2c17b815b06fe2f044b644c180960fc46ac892d09d6139c2608cde87cb11641f283de898f012c2d5846d07de23042eb86750afa131c050467d8c5e39b233dc13b12ed19d65b585d68c3318b489845d7809616ac2eb42bd803e39c20a9c15305760af22ebc46d092e1cea2aed12d0eca44ca28fc62d1cd9144e21e8a32884f007c21e8e648797295c35c92ca87671d943a943918b56012c23a81910e96200c54c86230a3e0f2a132c2f7038a062a0e7c0f90a26012a086c427200d02ee647903c8127007c73b404b821a02ec1d980f70a4e024c21e854507222e0c30c85d7189a073c4ee8b95009607f2086c10d04ca024a269c7650ce911ae810862b20390dde034865316d21dac1bb84d3108d0436049810d13f90ece2c980670e660eca0e6ca1f039a0dfc37c410d939610d404940bb8176024c086843d0cf6265a05dc46b017619f47848f510aba34fa33ec0bb08d619f40158f368cfb19ec04945ed83fa22c438682ce87b70f6c318862d23bd11ae01380930cf602ec21e801d1cd10f6e8d2862b234d024e33e87a7012619f405d8f231a560a442f64093804e024a0dac01d1ca9024e33e809307b61d0c0da4093812619f405d810d13d5024e33e87a708d619f405d809313660074756446b8cfa11ac3d3c4730f4d1d0e1f092cb08e208f225fc19f0fbd11ae369867d017628e4032859507de1864495864d07d211ac88c914d1f620be480c9149013a451425f82bb05be1d0c57a4a398da619f405d829116d62dbc610480388ca2b2a33ec67d08e6200a33ec67d05de34cc33eca390cfa009452783911a4d293e01280030176293c803467d94722c040128d090723000c000852707222e0c30c92d50c4611c41d985930cfa3132580c0250176109a55bc02721592aae40882b094e300ac81e4a3f992242fa4dfc9bf0c8128e651c8803083603dc0fa869f07b928e601282ef0c6a00946174a0794e245aa4e2cf23004e42c2401c0bb138a200c86949eb804a401a401c0bb1e460094803855d1005271605d89c5084f18d4819855d084d271605d80251a5d253e52090d291173cdc0478f2287d70fac60947198c5644aa382c0ef074e0a945cc8346857b0afc85c41539f2e0af47dc410d82a6043234ac5270a2117b6235894e88fb3a3c3158e9283870cac2ba8704817702ec34f840906e6070c38c820104cb10f44cb40bb8e32338451f80bb0d2a10245c5826481771a5451f80bb0d460e440498f050bda2712132ca071e0902ee5058695147e02ec235855d1aa502ee51f8719017604c20a9c52708fa054a098c1311eaa18ac7ac41318c5a27aa086c10d01ee149c5c192d502a62aac13285ef111604c22f6c4090bd927163518391138925367e3862b1f9111ae34f846a8177006405d49179a0626e22f6c5250bda2532235cb6b155611aa38ccab70aba28fc0e1871900563bfa38ccab7147e15740e1862f00563c321eec3dd0c6a353a1eed00f0c62400a0e9ccd10e3105be1ee8a3882a74b5430c80f70a4e0434555816f039e245c0e98152905f20bc8134ab78d2a28fc3c283ef0c323c3c3198efe947f009c0e145ed8d4614941db862925962e0c2f6497f81261e123d3c7a711811a5601581c28177245405d88c10d2a25fa3c2cc870f0a2adc86b47858c6218d4883446b88d615f233ec55b039d17b62f6867d091513d62ba89870656210c40688ab09e919ee21e867a8387070c21e8409147e19ee10e85ab114e082421a89cb13fa2a0496a855d19721c4c3c2867b0c8128fe0e18a3f087a338444d8f32947f18b40e1843d132e1574580801d147d2c0621e8e6c957711644c34a658c460e720f6c4331251070e0e18409052207b45328b01157610245328b01052218b462f4b0183da3c9c012900a94cb29943178409052218d46464abb8c5a400a532c409052207b46844a298c5a3cca4fac62d225d1c9e2738726927712a449d47a787b61e9a1aec60719e90a2e145835c93cf0c3c66a43cf94520f3a1d9c3b325a90a4661c8290939b31c43bf49bb8a5633020b8c6a302e125fe2738aba86b3171c1ac478b8b262d922acc6070ab1187e2ef861e83bb1e2c0ee49678b262cf22bcc4430af10d6e1ad8b16811f07a4047488b9116053242cc651160115f607c857c8d7f1afc0e1840910b202cc2ba832b007a25fc40b8459082217f47be88431ffe0aec4b3497f865615d44bf8fff216e2e8485d497f967e0cac2ba85fd08b22a6400f8cc890b303e442c85138d3e09d44e6851313e900f6326803c90470cac41189868f4f) (ReplayFast.packedGroup 6 0x115620480b90c5e3a3a101c765040504a60258409017204a472b80210a4a012c20480b90252395c22a8c53003e402222ac04b02521494859873b1182179c0f38aa10002102405c8e57003a3c9421dc36904f228742be812d12d90f2e196843b030504a609484090172012c1e5803d08aa356a1e5c3cb0252008410084090172012c2938eb31182387428082bb005638c46298eb705ba035c98d82ac88ab009c09443cb825200842894129809613b429283cb007a04a4206cd2107d10f2e292804b0c320f2c8a88f390cae10344dd8454881b012c8ab846d1542005c000873b08b223042808c3907de10241db9155108a02cc20683cd14c6126c4528a9a881b455c22c84290ed210344ab883f037e223c3ce901a8caf012c328883508ab18cc8a943cb9542005c460873b07de102405c804b0d721b741e58369143a11b45c38be7194a26841b182e30e0e06fc54d43cb91821cec2f383ef00963be422a852109160aec1e6925b115e1b1c38386c3079632ac58e8f6b160a195c58c46dd88121ae422c80b9009602cc3e48c6d1ede3db44228f708d730edc32888b90a7a20d45b74619803a13b2306c5990b7e06022ebc96d0411159e317914e8ac318d4894455b80963432276c409017213b2293ce6b011e3ae2289c4090172012c69b44ed809635221f0c32d04910c2e328824e831b10f41858141218605041858635136645aa0a0c9b3087a10bc185855b028206340848782831b0c2c1f04141861610bc2ad80b307c205042888a990a02116427684330c6a2acc0c690ce89db42fc047817b22ed05061db814115fe3ba21f0c04b07c245b2217c9b3087a0c2c434824a861710f40f8c9b3061602e40f8842f21a63e7c27690f70a221364280852f21ea2b7480344ed81723e7c26e83b705ba144428084ed096e4a2442990f9111e035c013860c89b30edc30c442f81720a52185c0b910d2175a0f8c04b144a468a05cc9b30171041666b81f0809f004c1f884f1009e12ac38240b9887a0c2c05c8105085e10cc31a84d8885f04142ad80b90616149c21741058ab6144c05c830b0a4e023c2b084330a222a642808459081a210c42b84b70c5a04122b0c08f0c5a3b5a293c04b020e0edc0a080b289b313645238ab289b33ea426e85111532140422c8912885f18d476c842f07f215bc42f442f9d8e24d476c430b887a149c05c41dd911e035a0c6c027067233f43288a27030f20d40b7410589ba3e8a05cc43d0172144c08281870a222a64280852f0e85061e02585110a5e1baa082c7010172144c3848733020a1ae486f41058e661d2c1db85111532140422c817b02f2470c7768fcb0abe15842b382dd0576218c0138ba3262e3d6c404880f09b2152444787c32452063436e840d020a0c2c21781dd030d1d2e2888a990a021d0e22c817b14e11cce02590d5236a46cc7e2851105ba0aec28082ad004e20247a9888f007a035c8d747098e02144c1db8aeb0e1218bc68d4709876e1c04575804b0172144c37585111532140422c817b23791bae01590348173144c21e808f0402012c1db80b90ca2144441a928b0a02436c3758f9a8dd30d843f4451390d21ba4316851281ab0ce467e82c50ca22eb4180875901a91c062ad843d01651ba6434843d186d1ae62888cbb15311a5694491328ce3117c4c045ed8a2205743748a0c838f017c025838f259603040e38b588ab726cc2ad85ed22d618d421e90c28bdb1a542f686350ce118660ef89008bdb1a5430c855b0bda18d43808511087a1ae428090f905ba1322380c55b0d2a194421e86b3906a13b234ac6190bda156c34a83b70a7a46ac38086b320651c0616d87008d2b156c2f6861923521a5416e808f23561c0652384c88df7137433dc32b0d75186630c867a8d7f18bc8a24671887a156c0aa804b0d6619c235cc43d21ed1a5621e90d28cf7156c434843d2161186631a855b10d2449a306d0f3007a3c8a2f6c9b30ab6012c8d1855b009618d421e90ee8b7b033413b8a428ab726cc2ad45ab80ae16ec2df87f08ab71f3421e852580961494293c04b1491149668590d489eb49a47d644c19aaa13d21f0c635218908d611a90b281cf117c42240b9a252023c86a404b81ce149c025874b01710dce30d821587c2156c08f40b981ce0dcc2a292d50c46085405c80e70982012a276c6310c6a43d2266c0211d2913063f18cb888af018430d885d0622320417a42158d2a039a0e7cb9d0f31039e02580e70a4a1a8c40b89cb059a0f8422b87a5039e20cc10a41cf8096039c29283e11026205c35182cd08ae1e943e583b70c52274c00381ce88af039c51689d287bb18bc85842158c7a17b20e7c97f0d461c2427684cd0b7a1b3c1658b81072a0d3430682490df209e4179415b804200ac712414d803e4092086cecf0c6a3b72073c0e719c2012c073815b021a0854015882e81cf04340a681cf01ce0f74025806108ea194c52c80b50b0a0d145d984ab0cb1039e02580610982281c0258061098211d43298a59016a32642c2834508ae039c32c43dd9a7a430a148c62f22390536025803d029a0cc414841cf809600f42048291029b04345fd862d14c1043608681cf029a00ac827862d19c240ea1c8c01100c2097c06f8a10839f0434025814d02b645746708618829b012c01e83910522245c086c04b007a0e44148814d0cf6)))) (q (q (ReplayFast.packedGroup 6 0x18ec07a80b31726008c3cc895900fa43dc87c90b10656499a0cac043032a081c3e5876919b21f32080d0fb0c560402103c1950ca60dc43758c72832b065410387c5012b209c04a4207823a42d445a86530d3a311a04ac0950ca6001c13c8b69082a1f7405f80c304ce11e414c8c49040d06560018047079e11140ca8657038203d41bb8bad04ce085c1cc833a832b1f14023c003104e022c32b80f5008e11e43be81d715aa000c45d83ff0aaa1d52023c0070ca6209c045865701ea3144427848f0c062ccc30385e51522031c060827d145e0bd409a87f9008e190a045c653000e09e40458415017e132c0ba83790bde1f8c0e84043805a010a080c2fb21fd039603082790bea0cb45e2818880870394021900301221a4c431404389c20394080885d0f9a18641d483d50086229403280b31726065c3b4819512b21e9a0cac2f1032a2cbc122824100de2d6c04e82ab161122966ac876890bb01846ac867300c235643498c728d87183c30385988c37194c94044e181ca1384048865301ca0dc44314541828e147430d44e189c21b0c3e541c18ca601a41ca83a105121f720bec1c102fa085c2a0876a8d8713840818c7289c3194c1b883b900d211a608d87688753116c2308f2286db1e042be40e5805a0394328836d21aa43741d490d308b61f8482b8339005e42b404580908753024408e8385917242b21b6c0e5070a0ea41b680b318ca217449a436d80ca1b0c1b643a981ca0e141d480b308d243bc22d84e100c21862270c3b50ca20f540068fa1002e3b540ce818f1172010c135809d09c22742234c385075202cc234885d80c22294014816b1e4511a61da811b004639540b58e5e87530ed432880650672046c0458768870b04743068069076a046c45c876887070e0c1c240e58752435442390dd2006437c01790ad01ca270c82b40e5a1ba43545cd90d30ca601a41ea802900463c7c7288279037e022c1b184690fba0ccc072896488d32cb423c885c87530ea448c846912a3440c88085cf21dd11a61da802900461e64009830508d23cb248cc919075124d66ac8c72923301a41da811b15e6008c7308e5f0b4715cc195889e87530ea405980651ab2168a31dc63b20111f7e2ef85990c1e14c231dd01120262e6c80344698fbe3c8a14dc06504f20a6c59681bf017e2b4c48c43a980d2194c014802f0046106c1d4860d0c76004c339876904f22cb40df80bf08d203b2496c84f091e163456a492ba00e173c8084771805a1dc2269c3091315026e28784d280e70eec9918073013500fe29482f1176a00fc458481d99362072489c3bb0c51240629481950fe228044e348a580523cb201fc03f0265026e03183bb0b2606fc4ab88a50135231e0148f22917f00a452840738776164c0398b4891631a8c2948ace812300a478f40738122066c4b380730a2e107a44ecf1b241e3b3a44ac62d005a402a1dfc507077d223e4f9816490a718b401790b4877f12dc4298855241221041df4863805e42b23ccce570f32398242ec1bf16f2217242fc8391ca1211e86a850721b920ce07b8700905f12ac463838e8d03008c72d810b12b21a0240bc0291e511fc62948b7e897b139c3c0829b097a047a3f4c6a305e214a454147df97363cba3e7c67300fa195a3e6c029005a3bfa3e5c029184d1f1603e87688f8700b480347a7805e42c214dc0f5076a22940df805f12ae2a5c1e686110cca0a6a3d2c80d19611e760118e548b472bcc2d180230f3339545cd8e5e8f0700a478e476980521da2279c063083e266a278c4f109e60eb420f858b13351da60118df68eb3185c1ff870f8e1e1dda3a9c32b0ae649a23a5c2f10f891d0e0118e4e8e6703e42c98ab88e132bec56c4705958e402a306c0290c191c06016900c8dd7004c201828f150e1d543858c1c8dbb1c1c4d846c3993a31ca089c113079919ce011802d1c4919b601790b68c1b008c3064657805e2c8231dcf11020638da30cc0291e49183678d81031c9917c65fa838e8a4b37c40128e0c86e737f401289c081730d7c010812906be0dcc04784090172230439d850108b205ec263449b9656103a1afc37311821cec22c850109360d7c094852502f604a446085010e7611645508017003e40946908c3907de10241db8bb7003a05e40598f430abe06fc45f8c7c8a4b0dcc1af849b003a04a43178cbd06e62a8400b88c11a42102405c843b1eed144e65e8128899b19b4658449b86be0dcc0948409093618bc00f8c39176e02cc00e8f3b113a407224dc37308121ae21afc3730c5e0d7c0948409017232f475f435f8c5e0dcc0948409017239b420483ef11822a845db8501002e02cc1af885f09750d7e319862f0abe3aec0f0cd2118720edc33985b30446087c0f0818903160d7c2f8873886e718d424d84090172133424d802109360b740478129081202e474b856f19f200f474889f10bee149c715850106e602ca24dc63517d6115631a8454880b0c9c0df84050c19115622a8129081218cc289849b0c9a21e431d886f0165126e09484550c66144c20480b90c5e149400e862f1a0646dc8de8f55143a0b5c2fb850b093640da292c129081202cc4038811003a1492293c7650656211443888b28a4b46f44d28f548a27194445c883509db00747ac449b8a8a2a0407a81bf022e2ab428082d70bed099602f832704c9) (q (ReplayFast.packedGroup 6 0x6c5878468822704ec265823d0226395401090b082fb343c7264113932e11b423881131a3e075a089c46d08e203d462e858102fa104c0b683ed0a36044a23fc0271d9d11b649683ed136d08f611e842b9caa007479143cb8bc216621e2c0650796062a11ecc5d0662084411d847108da16c411e8581085605b423f83c4847b11c462e806503ae255c11e84c488db08ec2388c5d1a3e075c2c0816d07da150a09dc4cb02761eec861413b899604ec3dd90ee827711b426584e10f763e7c72a87bb2162144c629900702760b6c39f89bb21e9144e3dd90b100ca055487b876505ba007c3b69007107606fc22b85050a0214b42af85990b7e22646654505864e115c1918501263a0ac2270c7bb21f111b6265804708da43bc7cf8b3104f2083416b8e55041201945f38363018606fc803857d02761cfc4ce90f4899701cc8708e5314fe01cc72980470983008485744bd9f2e137485643478a26041685e80211cc103be730801f2025019e2df8598809f019c1dc8c5d002632741f88331001a06a445b8105009e03bc60e82a50aae0d1a25ac0212155125e01390bc891b265c224cc5d08921cea234c91d1e3d11264918c530a8a125a20aca4d1e5d0e160158b2484b717c411c415f956e3c7a080c6a51ac901ce039804310660402096c7f716e904060398101127d020e5dd8065010606fc1b183a900760da2080c073102e01cc08040db84b601ce0218073025a0e143528651188e165420480b308b619441dd8023005200bc01684151e3631cc44e806108663e5c5ef818f107e20f442187e70f521f5c908807504a6093445e8269064612d4337815f01b61fb40de4415805222e45284385825a010c1c286a513d90e160968073008625ac520412d808604b407b86570f9a09e43e38672825b04b445f807285e318b47938027216902563298094825b01cc648812d10a601ca096c073112a018402183bb001a04b4039869304f2116c20483bd00860f54316891722161f1c422801b0106417a15cc1c9067504b60398853008e2902048c3bb01ee4c8a039c073025a02440178384825b01cc021812d00521f343b480f7002600cc511412d8f9e018407b8d59117231ca08cc27915fa03dc6ac878107522a541a0820c80e7010c039840908b6046415c90bf21be04b40598575065617f4801802f0bc642b2096c07302320ae4048807302320ae4204802d025a400a15cc04308120ae417887cd0bc61f2a178c40900c20bc43e742b985721f340328c9d0ed10ae602180f907aa102415c80651ab219ca14dc4490b990466039811921be2a14048829b217d0ea613c85d68537102422d90dd108a04b482b4083837e0eec4148b7506c6129404184850b121522096c1bf00860eec41483d5005e008c8568e5116ea0d8c0078665094a2a5c2c484848233116c2048043023204b405980291e3a3cb44228f2e825b019407c83bb08d104662048043023202cc030812d0cae03dc49a412d80c209e41b48a1d025a01f4339412d85ae03dc6ac878112da1d0c0d2812d03862a549424119808632bc20483d518e6026e07c836d17761e0414d407380e6026c86988c70086046403087c305e303dc2b187f11ab230ec60a4119808643c465780f905e218ac87a827515722a5408c834587f6241a178c2790dbe18ac87a84ef13150ae665780f9097a158a04dc043014e01ce039809b118d09f600b933281370244021809b02ae00b4382409b808601a407b88a4812b03e42c9834514762df424689910bce1e2c6534073805e01cc8618047215501ce030804300e6434c87c90f721620254059832b013624ac07b8d590f39025602183d501f22eec657883b1caa0a6c00f900680e7011c85690bd217601cc829832b01363ffc07b860c80e703e40398b208087025444b804284b700bc85b8047102d025604a88bf0085025604a8505008502560168094848309e419b85f501ca311456985b90b31065612d824c812b025402188530d26318a04ac043012a22e44294095812a065401790b121762e6c85e419586d2008c1128798812b010c42980478ca61252021c0430e02010c02390f321fa065434090d8808f010c40b80430ca6011c1b8866c808f065402190d9005e011c04a90b6832b010c40b804321b204060308d591429010e0218101217e43140ca90c3005a116c35590010fc243343c18693057106563c18827032a047404a90aa832b022c15c4101808642fc021878300c235643a14043808604040ca90df0ca20904869802d08b6435400589cd10da4a2c4234241832a437c86b862b16a2436a0cad0d521ae0654869845b005a15bc5cd89cd21ba18ac1958d5721b6081e4218adb1301065686b86530ee2002c2b9862b0656436c44f82fb21b9040602181950202081c1204245950216f2120c65121f618ac13590fe840f0404016820682e7216434e8172840f194400582070482116c3f08029005e4a2c79688b921750906878800b0c564a2487a42078ca21edc315826b0ee50406016800b040e43ec881877f21de2e444a8832b01a218ac91490ff02021c1c1204207840e00a4017824520163c9c34990b4848b081c014802f05e2008c13e862b07522564122869b1cb90ea65b090b085e3404c85e86931e5d09f605980f50dd619ca122c45b09810906311880f115a0ac44cc8722840f) (ReplayFast.packedGroup 6 0x1ae2058c095009e04a420483ef11821cec5db85010bce079c22c80b30a42122c0bc863f115e157c38381e0812b02140278651012a02c4073c83503a502c60278651092a42ac08e90c301ce431204ac085009e025432888350f09025602780850162194424a809501cf1024328883525022edc61c86a117ca0fcc16240b18ca202c40c880d7a1a6194435940b18ca2125404a80b11f3e194424a80b121620edc41a88c10a7a43d42808d6921ed02560d1811d216502160398e5314fe01cc729804f11721302027c073009e012c8608085012a035c790823d009601cc790823500e6012c79080e712020412073c07300964164876807d21a243ac073820721c108d607b810481af01cc027804b010a29f485780b500c201cc0258c691ab102560428073009e012c87680d71e42019404a90e1046a08f601390ae846b117c07c804b0776345c08d800d1da643444c7883f0fce0094802803f103a43aa0b8c0130065035e02780f9010a01cc02590ed077615ec90790d114fa42bc10390e10056401406b86a30a5215040b885ac81af42bc76990c121d6115c3b282dd0a02141406b855f112648a45294207809607d434f8d10810b01cc027804b1ca6021426041c18c564392042c073009e012c729808514fd0256032804b01290216039804f0096021468c413f94a6049e49b926881df09e443288cf0bf6071454580cc810b01cc027804b1ca643040778047010a012c876905921c215d41958f9d24d21f5400f880b200a32c408c888081df012c0398e53008e020c53340b5a1a2012c2d040859da6111c533404f810a02d40c6804f027e42ac32981910fe9013e04280b5031a013c093823d01de04fc03481c106ee081c11a82ab076e09a455b81070df6295423f4269876e3c7c08386fb14aa3b0a09fc08510d202d2077c23d1e5e125c093823d1e5e3ea48818085016a063402780690ca608ec108847108ca302c07790df020e086c26e85af2026067409f8ed906ba063c0b6853f134e0294490423d810a044c05a4127810a02d40c6804f00d2049a103c18d0ca631741988c51175a04fc16982d8824f194c2118465159203be1db83f1098a046a05ac0b50f6602d4042804f01de2e4c0d1841502fa02cc093801d1caa149c22f89f70479049e0598f230a4e1ff41038f2c81df02d450d80b5010a013c20a812701de09a40be42ab9dea009c7cb4269865615cc32980690422108c134845910fa0bc401282aa85e33c7c796821b040f218477f40ef809e021405a8415024e123419585730ca601a4108842304d2116443e820701de3842103c3b7139e1ff410382ab803a08f672f88611c49081e79582fb1e59049e02780b5149503be00e8ef4816b021402780ef024e431405a90c3197a28fa093c0ef010a013c05a80b30346049c0d4841310bd06a61958495143a0b5c1588811100e15720d1c12921dd049e0278085016a02cc5c980ef06562edc09389cf1f3d057e05a806111821f2421d40b58ca611d405a861f166504e6934927b1319049e4608bb70a0243d466589bb21ed03be042804f11fa440c83387bb176e43e2042c04f00e63e7486090ed21c641641958573010a03bc790812721a2042426e8b1b0d762154769884118f20f6487041279e42273c87485730656049c87080e70f6a117c10390ea824f004c1e78445024d03be7ce90e320b2273c87485730656018407790d11a26042426e8b1b0d76124c588885510b63b4c1598741115220440078a5518f21c8c4c682b10c4e43843b190eb05ae1b3c37c8a130a3a13dc2e2866081df438c07780611ab2438c7ce8827024f3b4c67d867a81df2564870408580e643047ce90ed21c6013c82c8e5301de43440428a7e81df273c87485730656137458d84931622215415987411152263455f90ea810b01cc72984c100e643047ce90ed009e416413c804721c20214769878101f61a4c8758845041a11640938af6810b01cc87690e3139e43a47298573065649a400f87d9200a22b43a583b321d5013e04280ef0226063443480650ca6013c178815e82271eec0c6404f876e004c02783f118ba00340d181a881df021403980ef1a310416012900481df01cc0328c9d200a01f42ff408587da02143d98a3f1c9e12d47278b31047a007c800408587da044c077808510be00741a3811307da03bc042810502720aaa209c0210d190aae00f8d26827304a407a81bf0a8a045c280852f02723e5c7d382dd0bed04e64dc884910a21efc42a88a90ade17dc4c682d705ba0aac09784bd027102160aa8065082604a447e808508d238447288df709ba19c2234c01d05dd021613c88650882217c13c8a8b10ca0da450e80650bea176c4f3843114be02145878b0a88830da410f82448827006c209417d82fa00741a34413876e2c3c0068e51003e2732077c11307da2cc4077434780423c6a077c347025232f473080ef003a3cba077c23d01dd0fb60398d1900e6394c2608e53003a3c840aa83ed0f02007c59243ed9ca600747908a67047b01940df83a88227132c089894f0ca608f422086170f0a0fd4387423d847a1eec00d899705d303d420d423d8ca6019424a85f3047a006c09d841b218a042485f423d80ca194c21182110cfe09b424a8441160e183c2ac8a630d221b4411e86a70d81088e1118646847b0ba428c86f68277))) (q (ReplayFast.packedGroup 6 0x2ee01b838b008e00ec08491a1017607440168693207900de0be81bd18f606f40be838b00760f64107856f04363f440be803b037a0f64107856f008e00dc10d832b02aa15bc1c580fb0d2608247ea88ad108a1f6422c812c806f15bc05980371619083e0be81bd0c5e230c24a41bd82fa011c10781bd1a7a0db41c58693004608d41bb82d8846b01f474241bd841e05540be803b048209a411a80fa82230cac2b98b9b01a2210c3eb880d11560594158872306d606f408882e4846b0cac11a827907161a4c1c28ff10a0e1c7c106438597362fda134c20f048205f4023803b04d205541c5803b1fba168c7ef83098d2603ea134c57302aa0e2c11e80fb101e1a4c92a84bb0a0e101c8f24241808e083c0be803b048215c41f6821b800e0aec0f78323068d083e0be80470076083c016830917f9083e107821b016615bc01b802d04d100de0018007057607bc1918175055e497c5ba880f09ae11649148037255507be15d827903dd086e10d80b2841f00b41c241ef8492094c50e836905ae083c59a923303dd0e1603d80f5066105f61c5817c8177042484580f501750db603e8676868f000c157925f101e135c914849a861303d405942698c5e1b1211ac56f05760abc407922924aa0f5c208408b811600ea10dc0f5005a18bc828420982161b9c7ea879b1fa1022e413808a82ef0a1446280d908f6192c60681770ede3122042c06104f21d1c40c8be7010a2dd20e8d1a1235646fc0b591c2810f021c3ca41a383464312021c04321c5024e049902682bf45dc8ba8b9b22d503960af81bf01c902662dd8098835317840b3415f841a174c1bf80e580be30cc05f8819041102ae141827306123114066403b871600ec05580e502be086c0d48d0d21f906a610d8279042202cc1c581d1222206a4864421b8276156c0e8cd0504f2084405984950c4608241c58207043621bc05c863d10260a0c3d081d11191086e7e1821b1f05081e13c820d05ae084459a8811100e0a52072c03b00c24a940558207102609e4108818d0bea03944328599003616ec2dc8924840f09e4545820d0afa03be17b833301dd02ae01d827904220e2c10084410d2602ac0af823504d2462c10390fc84d304ec38d835f1a8508d613c8211016608d41c5864904f208441c582070352444211ac279042204ec14a80b91a09081e13c821104020d7c14a415f807609e4108818d0f02057a055c061065a101201dc38b02fa02ac023803b0166340457182ab0e3500ee13480ab008e0e2c01d82071fa200b47c442078716081c0be82350165081e103917e84d302ac023838b02fa1a4c05982691a020cde38d82ab1f9a3f9c7ec85cf1fc90aae50e82d705760ab4317880f239647b48ed922901a109a60558a1d05ae0e2c02380b30d2605f401d8d1d046a3f447f983471fe108d650e82d707162cd4317880f23a247741c291f0815702ac1f8833706e2194c1f9417d8086013a055c047078900ee09d817d084609a419b813b00c209e411a82830e8e0da4155803b0f022064055423586da08d46424269808e02cc2098369044a287416b83690c5e1a4c030827904d245f464281c30f0206944b64269973609a2211c13b084618bc8eb802d20a1108e2098693008e02cc31791f502d6475a209c047016609042098a1d05ae18bc8c391c709c6410a209c04704821a4c02380b3080f18bc8f091870b46471a120c62f23c505f61208409078a0cdc0be83f386d2018413c838b0bea09cc11280e510ca2b4c0e9859882fb0904204817c848304ec02383c507e218cc317824123bd0fc6023817d84f20e2c0be43c580c209e41c58b2d037e199405f84a5090a181c2f085e7078a037c08f43ed8c5e3fba1ecc62f23ad0f2e0169048870b48a492a874d130d0dde3f0850708b621ac214863518ce100c8b8435da45249543a68a5a85b31f8422d82d8868f141c26443318c5e410a0a7c0df001e053a05dc02d0175099606f800f0099061e0118e2e82fb09cc1068a8b0f8e05f40d984630cca0f2c132417d80be06fc08b817d030d0bc65c2867285c71e0464242d980463a02155c6350c5e15a47e3916f0f0a0aec26984d709250a7631780231d7d09a60118ebc847b0aec6584235922e18d43179089237a168c682404f809e439a111c9bf0c85087e0118e32840f00b4817408780c611ec142808700e1079e319862f2099078630b870b07fe1dda055c309050608345e480c3010e087c5e982d501e60f3405586110c2e13e20e9c6110cca03cc06141b38b9630ca043c0c3010e08220c3c18b0366060a0bec7df0b32181c08f41178c0a183c29881168277198c02740d78c7a1bca05aca7f1ca5021630481d0809f02140258073009e02d2058c0f70fd1013e0428101009d0256560864f0d1e067a042c095010a0634027811d01621a340c68a0d0a222d44171815c816302144d9809580e634640398085012a3c8403e823c812b01cc04a90e121c602144ac807d20b242bc1c2857a812b0214039804f023a01f48574085812a1ecc04a8085009e02c4328883501ae291472840d78ca200740c340b1812a05f404280b1012a021402781d30276078406b811d175504ee06b865100d2200c108842304ee09b409d840709ca0fd42ac80cd053a088a0e9c095010a013c08281d283c3222c08e8f1a83a71ee44e241058f72) (q (ReplayFast.packedGroup 6 0x39607280ab00961c6a072c63501ca04640c680ab024a02ac00e818d028732f473d4125803a39da08cc0550156036c00e879e81b7194c401847307de230406d92810dc61dda072c0ab003604640c680e482330154072c01d1d0d036e401847300960fbc22485db15361a6460740ab81b6046431a80e5076e0804092835f0156193420682fb02dd02ae100835f1eae14ac05541259ea210347b340e58c6a198c05580e50a5630ba055c0ab02dd046e42b811a823318d408c8c2e81b718d406d411b865615cc536888f0561036e08d80db03e200741008e8b06be1b4c0a140db81b6015602585ed0a2208940ae83f916c6249c09280550c8631e415440db8236036a0bbc01f1d95050e1b9820b1d29046e08c8aa1002e230439d85e70a0207c4025840d0156122c4dd84910172135c1f184b710a2216c3f98811003a386c6f58ea704aa07ba08cc04b08e631741f788c10e7611243bb84710a9e14d437181f48223005c019410580fa3212080c62d238d03be219919881cf007474e40e5817234c206dc62f0c6a322a05ac13b1cb502ae02588c10e7622bc4f7403b9cfa042473b401b803600ec662801b00761944055826b230102ae31990c08077006c082865101cd006e00d803b015630c402740ab8006001c0258b0f187230c40de409b800e32dc22281b70849006e01d801b1a32006c04d810121c5026e00d809b21c23c841da8f9d009e09ec4ff8cfd024243a482c8571003a1b547298a551da5026e1da801b00d2046c05a401b820a026c1778105003607c400e8e108137041417781050096194400d81a303e2026c43c83e90166016c0da8571106a1b8425c801d10a2378c1608744813704ec49f401b82760e0c59c84730422106c605827704da0094806820b0baa1d3c06684e501b6006a01dc09b020a00ec05540db842209b413b8069047619441fb82210afe03340ed832f0e7102ae04d81050136194441a83b704021a5c945835e8137321403e8651013609ac694409b8ca209ac319801d1d3d021600e8e2c8107009400f8dfe807f00dc01f80f7010602146828c6a810b011c01b803f01ee0212043c62f00e502160418c6b0c5e18cc055918e810700dc925803f0106021c04d8085005a00dc07c80b30656287416b82b1101e48a407b8d4d01a205f2042c037007e03e404380b301360cac07b8003000e020c023828304f228741b482d700fa17d4158808504c2203c124922906a6113c1a88abf013e10a449481e7003e34b204dc037007e03e407b80070106011c1418279143a0da43e385f5010a09841248353089e2afc04d4087808e029c01b403f94fa00fc0418037008e00b42048087036502ae27780aa807f00b40418047006e00fc0c380878bc622c45dd403f806e1e5401f81b2810701cc14287c700e60bc4023c8b9006e012c023808318f64302041c2790f8e00dc041838b00e6011c10380da810703dc33b8047808e102401b808301f202cc07b806104f20e2c043804b041a1f1c2e982d7072a0dd41bf86fd04922dd41b18459094a0d6c24285e102860aec411829d1fad020e0418087006e012c17180da810700dc13c838b010e011c204820d0f8e0b5c04180b3053a0cac15881c3101e06949148abb16e9036e24a8623006e0e2c1398047081209e43e38083041a018402581d30afa0ea40e583410b3e135204dc6330c5e47ca043c03700960e2c11a4047808e021c3199282810f021c01b804b0c66036c0e040478136011c87a862f23bd026e072809b16a200dc02581e50c5e0a5403e811081cb026c5a8803700964384505807281370e2c04d408782ee021a041c3bb00c2003413c8a8b143a012c04180ef01c9026e1208047052a0da413c803707761a7c314804b09de026c08c8b670afa174c31e8017072a4c2c5788ac4848f10646378c4c848300dc025823580e6013a10fd1a3025245b210dc13b2209038607085c8841f04ec8644037917200da104d22924aa000c12342078f0234120f7c2bb110e2cd20e8c1e521c106ce317821e8223008c75340938b1613ca01dcb510f0900de01b803b04f208440d1871b006e00ec13c82110346022e09483e280770e2c01b8043007600dc686403b871600dc021803b006e1c6a01dc09302aa00ec18480930116042c4ef803a8117044404980370716022c021803b06560e2c50e82d70562202c45481b310e61d441d989a283670e2c1558d00812700dc1c5808b008600ec05981b3003e18bc04941b381ea34ea088c08b071600dc021803b239e04440aa830907160cdc8f74111806e00ec05980f50795024e03e8eb0806f00dc50e82d70f76044401d8109012602cc0d989af1a0a1eec0848455040e3f0a0d9d0d3217e437c0c2c80706562aaa049c0370f760634088803b021203d40c2809302121a1c0de80f5000e17d419681ef1efe007c70b4185806e044401d868701ea0da415384950c4609e45458a1d0afa0bdc0d98c0f10ca0ccc0e284171536066c31e81850b7228243648784837b04ec86c415f803e40ca088c037187200ea05dc13b222100de023803b02120e2c01b80bb22d245c467b869302bd02ee01b80470076042405d8111025b32148684111871600ec039812d022205f61c58d6282230e2c039810901460804016817d01a2044442182b50f4905f605980f51a0d04b61c5829500e5) (ReplayFast.packedGroup 6 0x32c1c682d68197137c05b825704a6090c2148d45057e14ec1698019058212cc05b80cb07520adc17482b485cb00bc20c42b784ae09741218653056e0ddc0f2cad503b708b417f83ff0c8d068e00c822b07fa014a0aec15d092e10ba065c3b90196068c353415d8c6205720dac01105d105760ae802f05c9068e12b825d0486194c13581b5045a1c341d28ad482bb02dc0178d45066e194c0d180190526090c12b8393085210fc1a0825315aa3134177848f05ba11e43e8880f0f5e106401392111e2903fe32981a300d20f9c352859102ba282c1b38b7d03b6079439a80fe871b165c4ba438588022eca0c3c585030d0d0607c85930c2a133a167c3b9012209da124cbd7039a461205bc0b709360f6a05bc38d002a0d0401780b70c5a474c0a08385061102de1c6802f068202dc01084b4816f097c100882b049225145e082cf103631d406f80b70e7633a21c6c38d08da00bc8e4818d0b0511b61c6849b0c6200bc8ca818d0b1d0e361c6849b09f60d0401780270042128423684b509ba0424316843308a223e47b98b451d7512d68ce81411d2511b677881411bdd0d0624d802f0c620d0421e846c896315bc92f44aba2d2050473b449b871a126c017802b19c21296820827b19d112868e681411d69126e1c6802f00563384315903f04f6338a24ac04b07762f8424a827c871b0e3424bc02f00960eec013802100563d8c74f8a932081125607b8304871b0e3400c862b005e1246015804b077640fc07b830508fd0e36025802f068107c600c800c83c3100c117807f051e2d344a140e7803207841f78c1c80bb017493540e3840e201202ec4e701ce07c4222841f071a32b4071805c891b0eec07b8b3a891727ec841448180ae1b92077c43701dd11fe0178cdc86c700541b1447d9d4e18b47454475805e4712238c22d03f111b6010847c88d32a5c307811e88cb009c0108df088c700bc54e4457805e24c222ac7671299113e01791ce889700bc5ed4441805e25ea21dc02f1f810f1602f83c4885f00bc8e6440b8ade4b4493e840a8857215442182f0884b00bc5f0442389be191438e4421804e25c220cc62b1ddd105e0108de8882b00bc5b940e180ae005413180e10199100695592ad08022b52209c22f015201fa206c4dd1425067e7168e3f105237fa0aec19f00661a940cf815d0cd50b36000804b0902276c16683c502ce2882203c4ef158a10161ac8aee87f31a742778033158a4ab407b819f0372129c5a98453160632a430786c907ef1c1c29c43f586b21d8436443f395aa0fc61d688ba87db006401943e78002000c1f343b38a5e0ecc27e43d788660f5a1f1c04b146d0f5e26e83cb997e033a1e2c1bf076e276c24084a087670fd408f425b84b612ac1c743a994ba29ec42741a38776068a1c4c02f14e50e1610382b084d70194138826a87070d8406681c901d90cb6032825d065a1faa033c389031606043bd806686ef01841b0826a81db018406380bf094a03b2135c25104d609321b6c02f125d0aae01382ab031a3d721b5c027004225821b1c26303f50d7e35786e886a70d04333919c868318c419bc62b23310c2601380211c090bc62b68c2919a50bbe31591d485cb473431591ca8127181c04942e384f60a7216cc2710d110b5e84982d38c564242168c929104232c2160c259045218da15bc60708f224b215ac02f1a4500e601c824c8563018495242ab804e357213ec02704f90aa61598cb0854f210c195888c853b08bc2018982852b328c12f8229086109f60178cf284f708bc2b24277856e0c12139c877116509b6138864d00ca25bc128826b84b20ccc066421f8096087a134c06309e1073e1de81ce8493006442642418c2e20ba11dcd35144508966b1893e8443012c5874083805a020a04dc68f013502e60f480b884231024217420d801e16aa103c04b0b6907d601b90b283a7028c0e9403f807e006a023c04700350506204814083e313ac2bc41078096041a0f7c1e9003500de01b801a83cb170425841d58036074c0ea87cb1e4107561ea81d300363c6c09d8d15004206346fb41d38036009c01490af027642dc239818d175507362b78c4e838718740e641c1827644320dbc32d18e906d63038477125906ce1dd864b03471a8c314418788ee123a0c2c69f008105f6328877482df1934489407da012012c802405582764032027c5e503a9006e02a804f14a2013c02a8f1f00fa01543b4801a80ab01540278d3280ab01f402a415d89d6164425f85e90e4d04960328c9c82371c1c34f86c9188a301206dc64b169502b60118df280ab015400d40ab8aea49a202ac029004618bc702404f8052006e00d80ab00aa046a00dc0ab00aa4164790801b21da430402780ad00b60fa2056c04f0c42036c16b90e1038602b4411411b80ca0fa402740558156015408d8f1d031a1d6a08dc0ab00aa11cc1074055823601540c6411b815604ec092811b02ba04a4204862110f20b5c0c280b282bb006c0558414824b02ac09284730855049609d811b9e52007472d41198fae203408d40e5876a09f2055c0ab01ca307a087c825178e21ea082c27b0ad6188408782d104a1039e222859312ce112c210838c81cb02ac082862f0156039a06dc64b00d209ec2b58a8b05a502ae05580e51a4a02ac072801b01b63d240258f4b197a3d3206dc0db1a49))))) (q (q (q (ReplayFast.packedGroup 6 0x118a077c32b0ae6215c384409181de024403b8159020e30fc3dd836a82b3024421e809100ee1eec6708cf8812301dc0ac809101fe00bc010815d02fe04240b4841a82ff02dc1c4824908950576013826b016d02460778077005e05740bf80210056246c0da862d23ae11fc74e903f0df6004404891ca836b00ac01080771c7e2a8c61f417f82ba00bc03b8155004200ac5518bd502d30044300415d82b200bc0b480770ca601a407780b72332467c77591a105ba05fc841832b004e27947a78415101e040400882c10456089c3d7919b04ba0a2c4cf80cd02ba1d944ec8b4e82ff056403b8441036a10520b4c0770ca60ee417d80b681c7095c12e8243088610fc329806900322d5c4cf80e282c71a6c30d40ef80ee03bc3dd843d0fc903be0ac80ee82bb197c32e921082b301dc05b80190486095c5ab844304b20974066815102b2162c4f04159816e01dc3298b4b04ae090c12e801916ae10fc2218069133e038c07080c504f9054621f83f281c7194c16c847707e2119a062c25704ba096400c8b57019a090c221843f01c60d84070821702fe0de4062847907e2107a0a7c361018d040632980d908f60cfc140828d0d11038e4ae810301b211ec397815d0ef901de03b8101002a05440a78fc7027206340718464829f054403b814f031a05620a7c14f02a33384080807704be01fc231410180ee04040c68a17020205440c6807702b30084661415199c2040603b81390202053e03b802f0c5a3f0209cc02f1f9d040603b80b705c6118a03bc077020204e40c6802108f904e66708076820301dc0c6815102b2053a064c42d0cea2284532810107321c1c06481391781056605b842d0cea056401086750566228402d8015076e00ac0b18169040e00320b4ce971c56207c2668e3c82c7012c69c414f804201dc05b8ce1076e06349448151029e0f8c26e862d199a3afc55988711301053e05b83b72512012c6f38e8f1d1a3a5c21b8ab3004e2fc467c85010a8a324c08f814f065638f20acc3eb02b21b1c652415180ee063401083d51cfe18b467084aa829f012c7468dfd1d2e3a5401e856f13ca080c748407780ee00bc8e3814f00ee02dc1b6822f12f224442018a18829f18b48ca413986fa1762064c69b078e1b7203bc07711420322080c01516ae098c1b181ff045231fa070c07f045e25e44888403172e0762064c02f01c2108403b8015019209f4070c02f020201dc00a80b700ae097c33a894519460acc164836117820c8c0a780e1086204e45f182af0916203c3ec9229081e169c0b14139816e19d41648139002a12520a7c0b70cea0b244a2836117820c8c09c82b300d60ef40a8829517c6008439b8347089503861b08bc104be00541cc82a5141e0384677819b02d2053a0a8cca314ca005456284ef06b22054956410182a200c40179185020245ec0e68ae109550406017815100ee02dc6638015045608bc0804151805e2f5a0a7c44d093e031209cc227128a097c2188390820312340a740c9851e01fc117840302a1016602c80df0906333a03bc02f027201dc080919480ef01dc01780c9027200bc05b8077082a004411582e50ba103be0178d4a81930324316826c819300843004077805e032403b891b0c5a475c1eb91ca819300bc03b862d00423a74008849080ef04e401780b71dd646840778297232e15bc20780270882105441e8f4f002208ac03f87a900c2094c12e921100ee0d8484180c911090a5e09c802f0776105401585d1152640c2136c0b7002208ac172847e84d710541248f4e835f1a7493a8009000a2d5c0fd81af02f9092600882d683730b1c23841b186720c9c14b419f84ba06c20cec64d16ae06e4196826a8273067c09c802f238d04e60178249033e00641da80b722fa3bbc0ce91d1005640fc010847f1d3a20a4182822b21220b942b891d7065619ec09c834709ae475415992ab0d360d64367419d833e00bc777824922fa12cc00c83b5016e19340ef91d500560b7481f802108fe3a740308499067e20a4113822b033a0974357833b21222f740cb8375031e278a124c19f005e006405b91cb006603dc673419f816e067c171836c8373126412e826c833f00bc12480b703720b8c13e8019016e2d5c1da80a3082e10dc17280210056115c0cf856f0656049e093856c85cb018417241b9816e06e422582e380320b8a0ecc6c70c8d06e600c80330d3e2b14277839301ee06e4956891103b20fe41fa83f719510b9601c81fb84b20a640fd42d7844e08ac01cc0610ca200e412e835e807300e40ff422b84562d52124c019016e0b5c017917b22f22f5c1138b5700fe08bc4bc89110806092412e86af0d8e1ba45e542e3845e25e4147891108061b1c49d864685af006405b8033158a13bc07b81b9255a129c5a984531952183c2e38aef0a7102de05b849b08a9039e5c480e685a7008471042c1844e00445b4876b129621fc0ff40cb84ae096412e82430886040c04980fb01960d7a15bc22f12f2100c18c82e2834710fc4258400819705140d140b7816e194c1ce80b7019611cc32982b70582064421e83a901ce0afe53a862d09da3a4a15bc0cb087a02dc32981910c560c22073c04b01ce24520aec5e515c9032e0178353005e057425980cb00561292065c0b704ae090c221886704a610a4017815d09be0b946a282bf0a76) (q (ReplayFast.packedGroup 6 0x2660048199033602620ccc3bb0c4e0ee40e1409f8776002c3138009077206640c08183069e027c2dd81c38b3223a42ef86f880cf0eec31383b7192a023c05782b5001600241dc833300cd02be15a81c303aa0b5c05741c38776189c1db800901be2ca405f82df070e17aa057c2b502860ee4059862703860edc1dc83bb032e1b4c1da80090c4a0c6412887dd06760dec37986f90a9e14cc2f3866911c62364478890f11fe0b6c05742b5856a05a60048625001e0d841308169049d0c6e0cc86b109010c66004862504a21f7412683751a810ad61db82b4862f239c46e81eb11c10c261da83b7051718d414543078c6a07d217fc311061e0992177c0df00120d34174887f18ae0332174c317062a099216fc00906fa0dfc05f428b80524492143c34318b109f6239818c842f1c4c36b413184322aa40fc412385163cec07181231bf2006455082168037006c611827d1e65006e143801b18463ccc4d98df9124604c213ecbcd024726cc147812304fa0ba4143801b05be10fc79d80e101c50b7e16f8f3685d3048c13e81710dd5048e1748f4302463cc2174c9b3179d09f61da85b304f9048e0b88f39002624440e684d71e6e0ba40918f131dee19ec76242df9e6a05c479c8f411e7a3bdc16f8f3312220a3c26b842914d649f45ef42df89ba0efa098c01f1e01006e16f801b1e7e0bbc098801b1e7e26cc0108e0685df00bc7b142df826201dc00c84351e7d089e1e381f882e3012c79a822701ee05c2113c04b1e6a089c1458013006609f2143c62b1e7508ee16f801b05ae012c79a802d1e020a1c37782171bf2004c07b803304750a1e14382df85ae0b7c17f82ef1e650bfe16f82d700963cd40168f0101ee0fb413ec27d1e750bbe16f82d718450b7e3528651087102b604180ad1e0d0b5e03b808f03a90b26892803d1e650b0e0ae833a855b2a3c00d42178046085a152c05f054a0a8444242ab862e0c6c0fe42a58472258c44242058c2e182456a8204820b01a40824297805e0aaa14ac01b06e2011a07fc8a101fd09568ad82551dc9047603b811c852304ec85b428d8736092e1978334841b054c12540fd8716006a04ec4fb0a6e2d7c3c889048113027401b800f04ca01340ea8089011e2d7c47288cb11a6054c07e8faa80b30c1c01b405781be015c0df838f00b22fb4237820d05850a2e5148f3a843700bc0b9c173051601dc047821b011e1944315883503690a2e0478077046a05ce03b808f03aa1c54331803d05160a343168172851b01dc04781d5007a0ed431585b321d10a2e0ea90e5007a4412143c63503a902ee01089b307de131c03b80bb13b6075213bc03d03a9082603b89e5156a203c1048b24842f007479a417380ee434404791a082c70a0419f86bd08f603642ce860a827b085c24780690c9e110c4f08173027a275c0b1886683df405c3c78ce1180d03565a081ef01aa3c020f7c2770026257206ac47301a90766317824081ab00a40ec409181aa0a1c0f783710ca607a401b924b009600fc1458ced012200da145c1e9006e012c01f8c84850f09ac148426d8d5209ae06a820f076e081c135818d0a7a07a41368c5313760a1c6108cbd02990a1e736862b1ce109f63158f3e84d709ac103426d809604a48a1426b876a035432982fb04d318cc131c62f22b508a63179138812313bc08d80030121083e06a86330c5e081c8ad9139150e090206ac1e9008e0a4410781e9008e035405c86be81ab07a402380d517e5080e11e916681ab18bc0f48047227207a402382290c5e083c0f4804701aa451208bc0f5022d03560f48047040e18bc06a820304c6203c13482ad05763ed2134c2df2039098e92a802d0046406c7138cfb14d5080e3198b7709de00b401189111c4d05c60168f0081ab07a4023820f0c5e18cc0b8915b03d218bc10380291e76116c131880f01aa03d405987e1229d0356030845b076a07a43c08d5904061a7406a80b30fc21bfa101c1170046080a131d22904c603d40598d5717be327c37f4263a452018422d83b50f023564131869d01aa02cc6ab86fe84c7045c4ea841082e307a4023820702e218bc01180f700c23564736417181ee18cc0f4804700523cfc0b88227804637e2107c20f03d2011c148420f83d2011c113820f0ca618bc0c88449140a4072113c1e9008e089c114c62f22b1089e0f48047041e2fcc11486330c5e089a114c6330c5e44e48ad802d203a08a40148f3a845301a41148241804639b2114c28f1222327421f826920e2168c8af4227a29e055c8ad420f83d2011c103c62f1579080e7098e75047a38e20ecc025202d050e0ec8635017b050c6448143017a00840898e76828702f44d987e5017a26cc05e8a77017a0764101808f0042050c7434203817a012c01089b31cf9076603b820f00ee02f4239818d14dd07060108e5a817701dc05d41b580ee0702071c62f03a902f605e80e28353073473c417f80ee02ca0b4c351090105761438c56822f06fc08b8a97035216620acc07705f90176001805d01ee03e400380d908f601c42618585087e0e1209cc5df02da14e41208c6e81c701dc01790c0812313bc56292ad1776145457387fe80ef01dc5a380908077008401d40b7805e1742048c0b7087a01dc05b87bb0122119205bc091027218b4048843b02b201dc05b824301c610fc07041598122) (ReplayFast.packedGroup 6 0x408489783b51051027604e9021012e015c0a082bc813f15c4934813f0faa1f5c215912e813b00f40259153012242e40308fb9012e015c04e9075100e15c43d887db013e459432888a11dca49a4191824f22b6094c909409fa23e012c8a9809700ae201c3ed8571007a024485c84cd06560acc93486751dc902761db803d012242e441480190f450266016913c812f025c89e87a308e6098c85c824301ce095a04bc097015e454a04bd15b13ea027c8b282632172025c149844501323ee41a08ee5013a41d204fc2632172027c07f9152813f456c2598263217218b489782b70f72027a044c08922b502be88f84b30052008c01681231ce240840b1826b217230fc084827b225d027e73880232279027688f804b227a02742af81d708524844011802d0f5a39c4810880d013d027604e804b227a49a43ea8023005a202c7389021013f08f407b8c3f21710276195911e8133094c12a82572171025e8ad8243011318bc85c4067830e004c16781a3079d016624c82810549015e35f90b100a7014c499912680a70064550805700b2014c35f90b080a70b8c8a28053056d0166009829b228a18ac3179149216210b407040578cb644d2029c3dd00a6015c02c914b0032101a02cd1190c5e42c4025913500ae006431591490d3e13bc0198ac501ee0d6480c850f0ff5015e02b804b226a00a40168123088e406202bc0570c5645241f683dc80af000c029804b07f10026004920e80a718ac8a4404f8312013c0c040098c4a0e74004404d8c5a44e2018c0290245003e007913508be44ea007c46108ba451a004c057077601641da808900ae0eec02c800902460c240ea400980120e9c0268057077601641da8627076e019c24c833f05de027c05781bb0139002602b83bb00b20edc06b8489076e0eec02c805700a6035c02683b913aa065c05980090c4a003c0358031013209843ee818b049e23d40ea8351069a243404b88d511ce0c5c2db80f1008a23dc466854706060a1a06bc091016d026606680090c4a09c4128831902420dec46c82d90d06128c11f83bb00b2002c1db83b90246121c0d385e7026e2d02029c0090c4a014c04c848904e21f04066409980ae0eec02c83b5011309b41484053877601640c581b6809b015c004809903aa013404884e5091205f2026c0d70132075402b804d01be0242026c0d7028a02640ea812f061e0c4c186800f00a60eec1da804d09f6154c48f404d801e01340748057077601641da86270d9a2d7c04488e511b607ac46f412f828a0e9c1cb80570776016400583b5076e003c099812f0f260dbc307854f0a960d941d1831516be083447240df8c4e0bac386857681af015c1dd80591682026401281228133015c06b82e9013e026405780df0462099206fc3bb00b20ed41db8149123e027204cc0d7028a026206bc0090c4a05a40ca89c88133015c1dd8059076a0edc004826501320a644e482eb01ae09b405bc073215d019e0c9828102d2037c0a2809880af050c05b8067028e086c02b80df81be189c0c9816905d6051438681830b521bca0c9c0df0012189491087e3017d062e0048625073e05a43ee40578436051c05b80df00ce002c004805709320cfc13082c280af150402b40d784ca07dc313877901ad051e05b80df00ce0eec02c83b7013205140a3818b03261e4c1dd81bf07720ed41db819904360ca40cb8b9f1212243c47886db15d1066610d83b907760edc0cb8635172623c416e802f21d5064e1dd800b076e002406081370bce14c204cc0df07760164005826503ee060c54681330132062e16f82f4830700240e588d7018102de0ea8635076a0edc05b4121801218943ee825106f2033204cc00b028a0c3c099406787760164313800f00ce0e5c1d3839f013202bc16b870d005606641868311061e062c02680e902421bc40c98183038619020c9c8e90c1e0eec1da83b9032e23a413f81550b4a066c4d584db11a6239448281931195060e16b800b00121894128824d06760d6c0c141c38cf20a22090c067001e0264057819906220c3c029804d01d21c3418682d7073e1534017812083330edc38683bb0c4e1bd4621863918ee052460d418b8c4e0c92090c3b70776140c31c890707760ed41db8655135a143409088eb11ce23b4356871723b102be1dd8627076e027c17f86f5188614cc20e8550813f0c7418f826481330eec02c83b70a6e0be404c809f01320eec02c82f9076a2ee41dd83b70a6e0ed40c54099876a1cf41dd805905f20edc29b80af0386460c87582db013223ba057c3bb076a3022033c067015e00ac0cc41c3876a142447782db182d06661da873c815f0eec033805905f20edc29b83b5013e02bc0c5c18b17d240120c5c3b50a0e23bc16e8bf8815f0eec1da8bb8813f0eec1da83b705c223bc287850b182102661dd83b501322fbc1da83b70a12256a04cc3b50e55019e1dd80590c4e0edc00482b5015e019c0ea80df244202fc0e282f30bd633f41dd805905e6037c0058009001e026404f4067815e0ad41dd80590016189c1db8009001e023c03380df244202fc0e282f3013217ac04fc31b0fde12240664067811e02bc1dd80590016189c00483b900ce0bcc51e838106ea0dfc0cd818b0b32177c37883b50e0e1e12033c08f015e0ad41dd8627076e0024312800f192a019c04f81950199))) (q (ReplayFast.packedGroup 6 0xa0c03880cc811b0f54056408780aa035404680d900ee021a06cc0030122407c21a8072811b000c00383e9011a01dc0ce809c811b0554001800701c6126419f828112d20d3c191817515ca02fc0d684830542099c04692ab09ae0eb431786ab13262be425840d580aa198c06a8cfd0436024403980d904f2359c04e40d980aa00a400184351e01035633180550c5e18ac03980d5173601dc331815507aa000c21a808911a2104c01940d580ee000c21a902480ab000c02a807700b901c612e83e080ab01c402a8277200901c60018aa1106d017621a81ee808f01c402e804708e640fc056c02f02ad01c602e800302910176023805d00ee035202ec62b008e04bc001862f03aa403c03880d900ba03ec2c68150808f04bc08a800f02a618ac023812f022a003c0a980890c5e06d2023c0ad000610d402341538006412c82686330276052603b89bc822b000c08a814900ee07bc80e83d50c560224019812f000608ac14e4149825e052480e8021005e38cc4d9903e829318bc02a40ad82a6052409780ad0096003c0d98235151e11aa056c14902a60594097800302d210d40564169a03a0ec412b816784ba3152056cb1f0139020e04180ac81ab04bc61680d482cb00dc7ff4153829207a40a9804b0c5e055e80e803f207d054e0f4803718050526097814902a6079c61c8a870849054e0a4832103cd052603b813b201a0c843824145896604420a1cff701f2406a097c12f0286051408481ef00ee051e31a807c828b050c80a80771a0e400a0a1c12f0006050c818804b0229050e0978109000e000c0a182211599050e815804b205104be001812f027300bc3c7412f886a00fa090c16303a9046e61c9128822b10d401b4111985a00da087c16b224a44ac08291330ca218ac41a80888103445461a809d065615cc08787d5010221548968a6d0642141c898410f8ae6043a082d1150ae618bc856810500ae11cc315912d01120444040c32b0faa1f6440588ad1962263439082b3010244c2088c5730656043e5a384f51db9041631790ad222a041433a82b30999041619585731dba2e742b688430fae13d2051c3d504d6021600e82c88107028c014808301090096051801d004a24f42928e351bc2388c37d8e3081ff0f1c4c240f3876201a4329821d020a0ea407988a7044e1daa079c21d0c822624501839a81e348a492a878d05e24492074c089018318ac89c40a783ea012c85740a1a236042488a409580960edc0e3816707be4b2c25785c280db003c04e404194061902019c4250241005e1538928801f005c38a869f09de012c020818502ae003c0d58a9519522ac407c8091046a0d6404a8c4a801f01b40c28041002e1c5434f84ef009600cc00786050c12177c0508091046a0d642298095902a328a019c0170e2a153428b803316cd003e34f80a700da02540c28041002e1c5457e804b0a7212740b680f71ab2127c55c83ed1896096c02380b702e2015c014800f1dbe44e40878e66812b012c3078ca1069101b60c28041014e13bc025882d008e035a020c69f008201b4017811501ee2ae410080950d3e13bc26885230abe2bf46ac80770222012c11a80170e2a2d9c059859f01e20fec3328b270d9e0b2c1d080ff01e603040d28c7b065603a4231406d8402045434f84ef01ee134428b852315722bf46ac8077014e005c38a804b04ea05b409c83fb079a12a43aa8bb10e2208cc14f83a100da0f443674115809613bc488842480db282439487ea8067029c34f84ef009603e413a873300662ae426885df0a72185c2a6806c814f005c38a84ef014e03e408d40a7802e1c540538ac281ff0d541a687ea81e3005c38a8b6701e2336c08a40f18696171c55740e981d205943e987a900420db46f492151d3903a607f805681873edc4c68fba812b1d640614017812a005c0258a8f007e03a48764095802e03c457e804b2282025407b8d59024b008c73a40c389de091c5a5409581e2005c0259141005a409200bc0f10bba005c11d82ad00960eaa00bc0c3002e04bc21a80c3076a13bc00b92ad158a129c22380950096015c2d983ff03c61404092879716f504be0618447076a04bc1e9804b0283024411a412f809604ba09fcfaf0576445a097c04717a104965a18e66824300b448140c389de1a7c02583f900062ae426888a3068a012c1fc80031572161c2af809509de2ffc00c80b311462bf41e68c2b111219642b1804700ae030c07fd1391dbe3ebc3c390ae8187012c1fc800300322bf404a84ef079a228c6158ab91112030c5ff85870cb2158c02381d9009608d41428c7281e3012c03b80f1011e282c11a40f1809600bc2778911126103a602583d881cf00b489b40df886648445e381ec815f18c438c409f840e1a3204ec62b011102664489138812f18c4044c0890246025c02b8029003a44f40a08e7081131e8c04e913d076a02648108089041e42e400c830501ee008c15b8e70811302bc83a80891dca026481080611f72025c02b809d227a447c19f8323004639c46ac80f722a615c404f8153068d026604e8098815f027489e8b77013a44f40928ba68113022404e913d012e015c8ad80af20ea037c8a9862d225e25645d340df815e41d404b8057013a44f412f849922c2116c2469021223e025c02b88a113ee4592057c09d227a456c00a802d0c5a) (q (ReplayFast.packedGroup 6 0x15c0fa8055008e03dc61c800b226e00a409186ff01ea41bc88d875d0722453c77084370072455c1958929126e02aa01cc055008e03dc0058c39226e1bfc014812304920ada00bc00b00aa011c07b85670016011c07b8c390c26002c02380f503d202cc61c8017007200bc4414039811e30e4005804701ee113c15d82d108520a3c22540178016011c07b8c3908e9002e001800b1542011c084800b002e00e43dd807712be006a01cc0f7021201dc00d808f01ea06340598b9f0076042403b801b031a023c084858f10ea203c0108e17047a3a5a00dc1d5007a06f200bc00b0212015402380f520d2005c856912b020a44cc51691310036015c27f8123087a226a00dc3d50422043c73280852259005e02a810917d5002e0848055015a005c0f48c370016011c056801701221934046805300aa03d4003801b00ae0d7440780390052048c19f8499069e18cc04489ff05f60cec1cb81c9029e11643f08203224100e605680550036015c04680530046012200dc0ad002e024402380f702c6024c0294017811a02b402a803900ae006c02981090016011400b912b225a18ac0878d57011244c4421869b01de020200bc045010e023405680550072015c2b8801b00a6005c450867505660d1c195916322be05ac31591670192022200bc08d015a015401c805700a6005c4ac890a802f011404680ad00aa00e402b85710036014c005802312b239bc736816b086e18ac7398a13011214f434d84d7002e39d2024c9591c250116056805500a600c4043842d011a02b402a803900ae15c400d8109008e0cfc19180451f5a44ac76e8b9d024d011624c8259067e0c8c326800705021f742168003068e0acc0fe833d008a08b406640458c9a001c14087dd067e000c1cb815d03920e0c0248045029e166c09a4087815a015401c8057003602340298109008e03d400580071f2e075403990ad06ba1934140833f101e18a43ee8323245a02244ca89ff0fc20cec22c81c915c900e600d8053008e03dc01c81d502c601ca01cc03900a601540568030810314f48994039800e000c056808d00a6042402a8087013644ac040913303f600e43158b570111026e02380f702c6194c1ce800700060a4c12b8243040a097412c8b9707060aac04d81350396079204dc00301fe2dc2043c04701ee194c1ce80ad0212015407a809b010e3b7204dc2c104a602b4046810900aa011c07a80f7013a44ac7da8243019610a404d915e813b02b404680530212015405080812266092404e40a1808e03dc07a80878196021a04dd21124561d4a043c0c504f5006e056808d00a6015402380f501ee002c0508fab2156021c02b865304ae090c04d825308523b6c90887ad004600a442b8e630036032c891857314f21e2489082fb0111021e056805500a6021c04640ad805e014a04dc65301350236029802f00a6042402a804701ea000c0039069011a20c483880ad00ae034c83b80d5085210dc9558ecd04be19d45768cb281ab015402380f520e2027402a80ad00ae011c07a8003021241a404688310016077c4d4845b145a41e420584d7080a4aaa069c05500a602b402b804701ea0234418907101ee141c014862b1e26022406a8ecd086e034c5e1824913a9035602a80ad00ae011c07a808d106210b445083c9135102b602a804701ea0424834808d106241c407b80930c5602246b380c481270154018408d80aa011c07a86d8810f011c07b80a100462564731405380aa011c07a805320d601dc4a94053821201540299125021201f603b812c80a7015402380f70006001c029807d00ee445c7d782570ca6090c129825f04b2081421484431dbe48443d687d7101a1d4c8a08087012600e40b1816d1712076a043c2430886001c329820504ae096412e80770006048c5a683ab054605b42c589e1027a0334191822b245a022203ec04701ee014c02a80870452011c07b805300fa021e0ea8163046901f663d8053010e15cc03e4087823a0f6203ec053161a0cac15d823d0926203c26b87d924d649a4675405380a6074403e8053001615c4043808d03aa430411a8f9d02e60cfc8768323139e082487481df21d502360478021011a06a48c2408d815a15c404682bb068d02b60478fd7039a118a046c08f0656256422b408780aa42bc88b813f01223cd43a4834680fb014c0e9807d00aa009c02b407d8c66009c2b88055222e04fc0448091068e27fc195914080a70154001800700ee014c88b8faf227203c4407807103fe0acc1578cb106460c2c8a0407180ee094c12f8edf086e48445e3856c80bb0ec4328828c80ab011c07b8110808f011c001843500ba015409c405d808e01dc001805c808f01c402a804700fa01c4084814680fb40c4025818d006e38ac01081ee80e300fc02a8071005e4052038c02f021218d47ff803f00f901560388ad1000e021c02a83e9203a01b480d4055810e0154048807307aa011c001843520361cb40194087805e0152038c15501f201c48228087028601dc317877e810f03e4088407182aa0154023800300e2410c043808d00e601dc21a8056811b011c0388330810f011c00383e9203201dc317876c80e30154003808700e20fa45914071810e01541ea800300e2414410d89bd02ad01c602a8087209605540038b9b005217e4786808d00ee40741d882790dbe) (ReplayFast.packedGroup 6 0xac47d4031800e0ed403c80308027001c026801300760ed4006403b80a600ea009c053000e017c837801300a6018c3269129060e014c0028043000e0f54024801500220bec9448029024600b408b901a80c7001c1ea805300c5017e029800707aa017c031c0d700222f6202fc0050086001c029804900ae1934018849904a6017c0fa839d2512006477080471f66037c894405f8ac2004e00986fe809b0184018404384d2022402181d500c218c4856809518e6001a021c089001602ba00bc023000d002e00383b5077a013a003c0070016005c02181d4802f01240058091007a048c0c6801d0cf9001e00581e9002e014c024804d0256001a026c0530092006404d8123003a0634735401799c2005a005d1391122017c8358065009a002c1da80190019017e029913700be011c89c804d00163ebc0248057013203c40389117101e0aa4415405f809a002c07489ff00be0244857405f8ca244e4026800b076a014c89b8faf0092015c00c839d1dbe10dc02f906b00ca003202fc04900ae15c40c7856d00be20f442182530f521f5c03a926902c20c8c05288bd0245014e029804b00c6003c0338123075609a40f090ae80cf018c007808900a60eec2598061001a006431980a680c7012c029912500960134029c02300a60eec0318a9f011218ac31990b5010e39b2031c0630d3e0224315863303aa02bc0f08e6c80c705bc029c04b01ae014c1dd804e80a7012c1dd86350c5a02dc0148123010e0902027c0290046048c0308087001a0064732404980a60124025806301ae0124027806700c6036c3c24063813a013e029804f1cda014c024804b004644e2027c053009218ac3168089001e018a001c003009d02760018c3e8137000c15840978006046204ac0031ab1024e0018102811b000c180408780062d12004c003001101e6001830480d3000c0994051800604da006c00300190126024805300d207d48a78051171901a602480530acd018e5d4800a80a7194c07982948093014c02440418432010202dc39f05ce084a029c4b301e600da028c00300d20ee40f84049800601240f4841b0022006400b805117524492028c0030092106c00880510046147a028c0030092106c0f48019002e0132024c4b300a20244239816302460a2c259809102c6048c239804880a312cc0ea81630521012632981e9052a000c02983aa8017002c8924047810e011c85e804919c24502024c047217a021c03c8124808f000c04383b5008e450401481230092004c182404980a2011e0238049010d011e04380630006011c1dc802300b60032031c04700c600c2023d141008e021e3459132809309a40f4805713760122042c03701ad01561668054810309640b3403387aa00ca03fc07702b501e603c89b3228101e600183b5002200a4182812280db000c3c0405f80f2103a02dc0131ce90156001805f2549014e0348d5880a304948a040498172448a023c9b308e639d4224814c807f000c07240178016005c01f8049008e000c1db8b3b00a23b240e784dd081a3b341628ee70ade102c1f283c280a300f4030843300a222f4126832304de014c345824b0c6206e40444053876e15bc06786311086022442b88ab05f62c6c06140518866194439284dd0c5a0f2c8af40498016010c00b403f802e00fc02140478f76015a021c03d052100fe02187bb00ae025c00182b103e60edc59d8b450e4a137401e83b70152494c01f404380060edc59d8b450c461eec02b863101120bec34e803f09ba1c9201fc1cf142618b4838915f187a025200bc1d50246007400b8057000630fc28f40178812063428f400b800e000c3dd8123001630fc44d400ba15a11cc04840078006015c025912907aa012480a8007222a0634732800b0abe15c42749069010a06c2005c0031cca012c89483b7003a048c7d6800b075e0ecc22c906914b6251c421808902321a52005c3d5009644a4732801d059244b40919131021e41a40df809508b205e428082151881001e00183b700b629540068e65002a006c05191148007010c01f801700160224001800715420302005c00b003e011c00180071542005c01f800b18c2002c00b803f0006001c550810b16ae0a740168e66808f000c0038aa1002e00fc0234007801600b40034049831a29a2003c017000e042401f8c37007e005c0038109224a109c005403f828a001e00b80068057073c5ce912a800f002c015803f005a012c0248007227201b4892404980960134003c04b0006001c1f48435046900fe31a803e808f002c01682288057011c02181110056012408390e300ee44da024c111002e046c89b40478222446c03b90c5005718d401540458762315201fc02b008a005c007804b19da003c0f4803f04d1011602581e9002e2db401f8206808700b4005402b83d200dc00b9129001607a401b8c3901cd005e015800b808e03dc0058017008601dc0228049232e087c3dd8730809300bc0214045808601dc005804701ee18d4862810705f9010e02380f70016015400b803b825644a200bc00b00aa011c07b80031872005c01d9137229e010c0fa862b01121bfc201828f045e01fc21f805112e603840808b4c8087015402380f70016159c01dc04701ee005c0058c39007301dc38181210085005e61c800b008e03dc00b8159002e002c02a804701ee)))) (q (q (ReplayFast.packedGroup 5 0x403b801503aa01840094015802a18d400080770b41005603e8000801f00340b1800a80130a04004800e801b001c00680148033018404a4015800200bc00a401784720ae406340158096000403b83bb046a43943158a9f21d1004e04a88f2801f0a0403088010d0900360258ced001e3212005c003000e194c0008077001a004c0498225001604ea009c0130c5e02d2009c1911d390036003800100ee0754317800d00223d844d98e048023009c000400d80ee257c0ea400b83223212004c7e301d9001e0178000800b18bc7e786350c5e000403b8fc7136626ec169400380420006000800d00150006003800b00220004025800306d2004c05880828007002c10e80068003005c002800b003200540248451000e00041f48011076208745ae800900260da41e08bb5046e0174022808101d6052c0fc83570006065c5cf801f02be007421b8176803b00747aa401f951224e401a897c802f0014003800b0022006410e801306d22ed41b940058026005c00380010016004400a80050a7a01140408395043a2d740fc8369176a08dc1ab8003004a28c200bc007001628ac00b4013800e00041f4800b043a00241e0800700020fa40058013114d005e003800107d2002c00e801f002e354402d820b00460bb400940238016229c0034017803a008c3de40138016001c10e83b105ee005c11180130d3100260048130802f001c00583b1043a067c12240138c2e12b410b400d886a001a005c007006e012c07e81408013010450186ed0dad001e0058013000e00a40118123001201ac0068e4d00660164048400d8016004c0328095013d002600380290246002c0098065001a002404a810c801b001c011800b1c9a379401f8cc88017002c02189490022004c0328007005200b400681230c4a2d041bb81bf0119002e00580070046147c73240138086005c0098047035e001c02480290246018402180170026011c450869d07aa014c0058249005600141728397073e0aac4aa82c716aa1adc18786cb0d9a247c3ab86550c2e181c0348485176500ae00380290246004c0238043002e0924011851f009d005e0218013008e014c00383d5010a27fc04f401380a6004c021800707aa012402b87150052048c0168061002e0214326833f05021f7419d837506f60de4344845902f614040288b4103be1e4200bc0130092015c0038029024601840168715002e1934216833f05021f7419d837506f60de43448683017e116416a817b010e14040288b40802f004c029804900ae001c0148123002e1c540cb802b1c72398c7378033012e210c068402b8092015c009856f002200c4043800908a2) (q (ReplayFast.packedGroup 4 0x33c40008077001e00748678fa920262b7c889400f800201dc0ea800f21863e7c8038adf21e90076000807703aa01cc19f83230ade00747cc8e4f2002432c26f84230d6a2c4a00ec00100ee0754039833f06462b5c7bd900f15f2316a00dc00100ee000c00d8022802b007400a800100ee1d7a00ac029002900263268061012a01b40044029803a000403b802903aa04ec01e910e8053002c0c6801d000202e44da401d80520074006800100ee3002014c02d002a007401780290002023c0188cbd1a7900c605d8000805f000403b81d50276415400790c9218619344b4803d067e0a048678013064615bc0d0850704e50076014800100ee00b400e81d5027605fc0308095005e008403f803f00260f1472d402d800200ae0058022803b000404782dd00520ed40178021007e004c00580b900f6063470d8297154a3abc00e8055166a140475481dd101100a6001800100ee00bc01080130016006c0c68029017239da014c0030b1e000200ac0230001002e239800a8007005400080770c6a075403980130226000403b80030c6a20e2013c00b031900561de800100ee18d40ea803d005e0052012c08f0175008e0178012803f023c65e80ba803b003408f86c308d1004e00a8013000218bc010801d00c2025474e401d802618bc23f80008027) (ReplayFast.packedGroup 3 0x2005c00d0002003c00580111e96018404a87aa801700340008015001600e200ac00100ee00540948022802b0034000800f00420a5c00c8ea4801f00040118003000201dc005821e8013001c009800b001218cc0038013001e063400d8015057d006e0038013002a0004001800f0f7606345d28633001100560008023002a00040078009011e000c64984d917e1003e0008023001a000400480770016003c045800d001e1c6c004400f80020024005800f00ee00540c689bb1a8d003e004801f0001002600a800100ee0754030801b012a00240098c5300fd0026006800100ee0754030809500e6193406e800900de))) (q (ReplayFast.packedGroup 2 0x25c22c884314b5001e0008023000201dc002813b03aa018404a803d038100160008003000a00b431780070042004c0c68e8e800b0004015800d0012002c0038013002218cc00780b9000a0aec266400f8c5e003c4f480008023001c00980250001003e000800f04fa008a007c001004e008a006c003017a) (q (ReplayFast.packedGroup 1 0x1c0048073002606344a04009801a00240028003000201dc003802d21a6086c86f832b001615c40ea8061007a0cfc24c828100260d3c56b9003002e) (ReplayFast.packedGroup 0 0x201dc0018005005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39645 : (runProg 6 (evenMask 217) (s39645,get4 s39645 0) p39645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h85 h89 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s39645 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R Z7309 u89 89),(R u65 Z20 65)⟩,⟨Z936,Z5158,Z936,Z936⟩,⟨Z1859,(R Z5986 u89 89),Z1859,Z1859⟩,⟨(R u48 Z2467 48),Z6740,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z282,Z3824,(R Z7443 u89 89),Z282⟩,⟨(R u85 Z1190 85),Z5312,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2022,(R Z6172 u74 74),Z2022,Z2022⟩,⟨(R Z2834 u115 115),(R Z6835 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z475,Z4644,Z7550,Z475⟩,⟨(R u32 Z1420 32),Z5621,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨Z3075,Z7055,Z3075,Z3075⟩⟩,⟨⟨Z665,Z5027,(R Z7702 u89 89),Z665⟩,⟨(R u96 Z1605 96),Z5797,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,Z6560,Z2330,Z2330⟩,⟨Z3261,(R Z7179 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3614,Z7329,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1023,Z5190,Z1023,Z1023⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R u112 Z2487 112),(R Z6761 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z299,Z3863,Z7472,Z299⟩,⟨(R u96 Z1241 96),Z5453,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z6854,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z544,Z4761,(R Z7586 u89 89),Z544⟩,⟨Z1463,Z5661,Z1463,Z1463⟩,⟨Z2227,(R Z6384 u118 118),Z2227,Z2227⟩,⟨(R (R Z3130 u53 53) u57 57),Z7086,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z721,Z5063,Z7740,Z721⟩,⟨(R u96 Z1649 96),Z5826,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2346,Z6600,Z2346,Z2346⟩,⟨Z3335,(R Z7208 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z182,Z3665,Z7367,Z182⟩,⟨(R u85 Z1082 85),Z5255,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1954,Z6092,Z1954,Z1954⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6785,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3881,(R Z7513 u89 89),(R Z348 u67 67)⟩,⟨Z1327,Z5505,Z1327,Z1327⟩,⟨Z2113,Z6254,Z2113,Z2113⟩,⟨Z2982,Z6882,Z2982,Z2982⟩⟩,⟨⟨Z590,Z4882,Z7604,Z590⟩,⟨(R u32 Z1523 32),Z5699,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),Z6422,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7105,Z3158,Z3158⟩⟩,⟨⟨Z762,Z5101,Z7767,Z762⟩,⟨(R u50 Z1729 50),Z5855,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2385 112),(R Z6676 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3415,(R Z7248 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3716,Z7407,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1129 85),Z5280,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1996,Z6134,Z1996,Z1996⟩,⟨Z2754,Z6805,Z2754,Z2754⟩⟩,⟨⟨Z382,Z4352,Z7531,Z382⟩,⟨Z1380,Z5576,Z1380,Z1380⟩,⟨Z2156,Z6290,Z2156,Z2156⟩,⟨Z3026,Z6964,Z3026,Z3026⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4932,Z7627,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5733,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2300,(R Z6508 u89 89),Z2300,Z2300⟩,⟨(R Z3210 u118 118),(R Z7140 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5132,(R Z7810 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5934 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),Z6715,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R (R Z7273 u74 74) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3555,Z7313,(R u65 Z30 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5164,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u112 Z2474 112),Z6746,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z287,Z3830,(R Z7448 u118 118),Z287⟩,⟨Z1199,Z5385,Z1199,Z1199⟩,⟨Z2026,(R Z6180 u74 74),Z2026,Z2026⟩,⟨(R Z2839 u115 115),Z6839,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4676,(R Z7559 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5627,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,Z6348,Z2204,Z2204⟩,⟨Z3082,Z7060,Z3082,Z3082⟩⟩,⟨⟨Z669,Z5049,(R (R Z7713 u89 89) u118 118),Z669⟩,⟨Z1624,Z5807,Z1624,Z1624⟩,⟨Z2334,Z6572,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7184 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3618,(R Z7344 u89 89),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u116 Z1028 116),Z5203,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6768 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z309,Z3869,(R Z7482 u118 118),Z309⟩,⟨(R u96 Z1247 96),Z5476,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R Z6226 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z6859,Z2946,Z2946⟩⟩,⟨⟨Z551,Z4779,Z7590,Z551⟩,⟨Z1482,Z5678,Z1482,Z1482⟩,⟨Z2231,Z6394,Z2231,Z2231⟩,⟨Z3141,Z7091,Z3141,Z3141⟩⟩,⟨⟨Z736,Z5067,Z7746,Z736⟩,⟨(R u96 Z1653 96),Z5830,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),Z6614,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,(R Z7214 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z186,Z3672,Z7382,Z186⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5259,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1963,(R Z6104 u74 74),Z1963,Z1963⟩,⟨(R u113 Z2718 113),Z6791,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z3886,(R Z7518 u89 89),Z353⟩,⟨Z1351,Z5529,Z1351,Z1351⟩,⟨Z2125,Z6262,Z2125,Z2125⟩,⟨(R Z2993 u114 114),(R Z6904 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z611,Z4901,Z7609,Z611⟩,⟨(R u32 Z1534 32),Z5704,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6436,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3167,(R Z7120 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z767,Z5110,Z7773,Z767⟩,⟨Z1753,Z5860,Z1753,Z1753⟩,⟨(R u112 Z2389 112),(R Z6684 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3433,(R Z7254 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3756,Z7413,(R u85 (R u65 Z239 65) 85)⟩,⟨Z1148,Z5287,Z1148,Z1148⟩,⟨Z2007,Z6142,Z2007,Z2007⟩,⟨Z2797,Z6810,Z2797,Z2797⟩⟩,⟨⟨Z392,Z4460,Z7536,Z392⟩,⟨Z1395,Z5584,Z1395,Z1395⟩,⟨Z2165,Z6298,Z2165,Z2165⟩,⟨Z3035,(R Z6982 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z647,Z4980,(R Z7688 u89 89),Z647⟩,⟨(R u32 Z1577 32),Z5743,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2308,(R Z6520 u89 89),Z2308,Z2308⟩,⟨Z3225,Z7149,Z3225,Z3225⟩⟩,⟨⟨Z883,Z5138,Z7816,Z883⟩,⟨(R Z1844 u52 52),Z5954,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2433 112),Z6722,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,(R (R Z7283 u74 74) u118 118),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3561,Z7318,(R u65 Z64 65)⟩,⟨Z992,Z5177,Z992,Z992⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6018,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R Z6750 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z291,Z3854,(R Z7456 u118 118),Z291⟩,⟨(R u32 Z1218 32),Z5423,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2865 u52 52),Z6844,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z519,Z4720,Z7563,Z519⟩,⟨(R u96 Z1445 96),Z5636,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2212,Z6362,Z2212,Z2212⟩,⟨(R u116 Z3093 116),Z7068,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z678,Z5055,(R (R Z7725 u89 89) u118 118),Z678⟩,⟨(R u32 Z1636 32),Z5812,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R Z6584 u118 118),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7197 u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7353,Z141⟩,⟨(R u116 Z1035 116),Z5224,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1930,(R Z6058 u89 89),Z1930,Z1930⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6772,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z329,Z3873,Z7493,Z329⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5483,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6234,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2960 50),(R Z6864 u118 118),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z560 u67 67),Z4839,Z7595,(R Z560 u67 67)⟩,⟨Z1502,Z5684,Z1502,Z1502⟩,⟨Z2236,(R Z6406 u89 89),Z2236,Z2236⟩,⟨Z3150,(R Z7096 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z740,Z5071,Z7751,Z740⟩,⟨(R u96 Z1657 96),Z5836,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),Z6624,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,(R Z7219 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3697,(R Z7391 u118 118),(R Z190 u67 67)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5263,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R Z1973 u118 118),Z6112,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6796,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z365,Z4148,Z7522,Z365⟩,⟨(R (R Z1357 u74 74) u89 89),Z5541,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2133,(R Z6274 u118 118),Z2133,Z2133⟩,⟨(R Z2998 u114 114),(R Z6948 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z616,Z4910,Z7614,Z616⟩,⟨(R u96 Z1548 96),Z5712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6448,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,Z7129,Z3181,Z3181⟩⟩,⟨⟨Z773,Z5119,(R Z7787 u118 118),Z773⟩,⟨(R Z1762 u114 114),Z5865,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2404 48),Z6696,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,(R Z7261 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z263,Z3761,(R Z7418 u118 118),Z263⟩,⟨(R u85 Z1178 85),Z5298,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2014,Z6156,Z2014,Z2014⟩,⟨Z2815,Z6815,Z2815,Z2815⟩⟩,⟨⟨Z404,Z4496,(R Z7541 u118 118),Z404⟩,⟨Z1406,Z5592,Z1406,Z1406⟩,⟨Z2176,Z6310,Z2176,Z2176⟩,⟨(R Z3046 u115 115),Z7006,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z652,Z4989,(R Z7693 u89 89),Z652⟩,⟨(R u32 Z1581 32),Z5749,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,Z6536,Z2313,Z2313⟩,⟨Z3233,Z7157,Z3233,Z3233⟩⟩,⟨⟨Z920,Z5142,(R Z7845 u118 118),Z920⟩,⟨Z1848,(R Z5964 u74 74),Z1848,Z1848⟩,⟨(R u112 Z2437 112),(R Z6731 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3467,(R Z7288 u74 74),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3575,Z7324,(R u65 Z71 65)⟩,⟨Z1017,Z5184,Z1017,Z1017⟩,⟨Z1905,Z6028,Z1905,Z1905⟩,⟨(R u112 Z2482 112),(R Z6755 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z295,Z3859,Z7461,Z295⟩,⟨(R u96 Z1232 96),Z5434,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R Z6200 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2890 u118 118),Z6848,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z531,Z4750,(R Z7580 u89 89),Z531⟩,⟨(R u96 Z1452 96),Z5649,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,Z6372,Z2223,Z2223⟩,⟨Z3109,Z7079,Z3109,Z3109⟩⟩,⟨⟨Z705,Z5059,(R Z7736 u118 118),Z705⟩,⟨(R u96 Z1645 96),Z5816,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,Z6592,Z2342,Z2342⟩,⟨Z3326,(R (R Z7204 u74 74) u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z178,Z3654,Z7359,Z178⟩,⟨(R u85 Z1072 85),Z5242,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1943,Z6074,Z1943,Z1943⟩,⟨(R u116 Z2672 116),Z6780,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z340,Z3877,Z7498,Z340⟩,⟨Z1313,Z5493,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6242,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2966 50),Z6868,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z565,Z4871,(R Z7600 u118 118),Z565⟩,⟨(R u85 Z1512 85),Z5694,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨Z3154,Z7100,Z3154,Z3154⟩⟩,⟨⟨Z747,Z5091,(R Z7760 u118 118),Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5845,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2375 112),Z6640,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R Z7224 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3704,Z7402,(R u65 Z225 65)⟩,⟨(R u85 Z1122 85),Z5267,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨Z2749,(R Z6801 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z377,Z4236,Z7527,Z377⟩,⟨Z1373,Z5560,Z1373,Z1373⟩,⟨Z2140,Z6282,Z2140,Z2140⟩,⟨Z3009,Z6958,Z3009,Z3009⟩⟩,⟨⟨Z622,Z4924,(R Z7623 u118 118),Z622⟩,⟨(R u96 Z1558 96),Z5726,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),(R Z6500 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3191,Z7134,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5125,Z7795,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5871,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z6704,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,(R Z7265 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3820,Z7422,(R (R Z272 u2 2) u5 5)⟩,⟨(R u85 Z1186 85),Z5305,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2018,Z6164,Z2018,Z2018⟩,⟨Z2822,(R Z6830 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z450 65),Z4596,Z7545,(R u65 Z450 65)⟩,⟨(R Z1410 u89 89),Z5601,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2185 u74 74),Z6324,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3051 u115 115),(R Z7046 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z658,Z5007,(R Z7697 u89 89),Z658⟩,⟨(R u96 Z1601 96),Z5791,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,Z6544,Z2326,Z2326⟩,⟨Z3248,Z7171,Z3248,Z3248⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5146,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1854 116),Z5974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2461 48),Z6735,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,Z7299,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7310,(R u65 Z21 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5159,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1860 116),Z5990,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2471 48),Z6741,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z284,Z3827,Z7444,Z284⟩,⟨Z1191,Z5353,Z1191,Z1191⟩,⟨Z2023,(R Z6174 u74 74),Z2023,Z2023⟩,⟨(R Z2835 u115 115),(R Z6836 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z478,Z4648,Z7551,Z478⟩,⟨(R u32 Z1425 32),Z5623,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,Z6340,Z2193,Z2193⟩,⟨(R Z3077 u52 52),(R Z7057 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z666,Z5028,(R Z7703 u89 89),Z666⟩,⟨(R u96 Z1606 96),Z5799,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2331,Z6564,Z2331,Z2331⟩,⟨Z3262,(R Z7180 u74 74),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3615,Z7330,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u116 Z1024 116),Z5191,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1920,Z6040,Z1920,Z1920⟩,⟨(R u113 Z2515 113),Z6764,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3864,(R Z7479 u118 118),Z300⟩,⟨(R u96 Z1242 96),Z5459,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6220 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z6855,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4763,(R Z7587 u89 89),Z545⟩,⟨Z1466,Z5673,Z1466,Z1466⟩,⟨Z2228,Z6388,Z2228,Z2228⟩,⟨(R (R Z3131 u53 53) u57 57),Z7087,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z5064,Z7741,(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5827,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2347,Z6602,Z2347,Z2347⟩,⟨Z3337,(R (R Z7210 u74 74) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z183,Z3666,(R Z7372 u118 118),Z183⟩,⟨(R u85 Z1083 85),Z5256,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1955,Z6096,Z1955,Z1955⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6786,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3883,(R Z7514 u89 89),(R Z349 u67 67)⟩,⟨Z1329,Z5507,Z1329,Z1329⟩,⟨Z2116,Z6256,Z2116,Z2116⟩,⟨Z2984,Z6887,Z2984,Z2984⟩⟩,⟨⟨Z591,Z4893,Z7605,Z591⟩,⟨(R u32 Z1531 32),Z5700,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6424,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,Z7106,Z3163,Z3163⟩⟩,⟨⟨Z763,Z5103,Z7768,Z763⟩,⟨(R (R Z1734 u2 2) u33 33),Z5856,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2386 112),(R Z6678 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3418,(R Z7249 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3719,Z7408,(R u65 Z233 65)⟩,⟨Z1133,Z5281,Z1133,Z1133⟩,⟨Z2002,Z6136,Z2002,Z2002⟩,⟨Z2787,(R Z6807 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z383,Z4404,Z7532,Z383⟩,⟨Z1383,Z5580,Z1383,Z1383⟩,⟨Z2159,Z6292,Z2159,Z2159⟩,⟨Z3028,(R Z6966 u118 118),Z3028,Z3028⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4957,Z7629,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5738,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2303,(R (R Z6514 u89 89) u118 118),Z2303,Z2303⟩,⟨Z3211,Z7142,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5133,(R Z7811 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5946,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z6717,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,(R Z7274 u74 74),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3557,(R Z7315 u118 118),(R u65 Z32 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5165,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6004,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z6747,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z288,Z3831,Z7452,Z288⟩,⟨(R u32 Z1209 32),Z5392,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,(R Z6182 u74 74),Z2027,Z2027⟩,⟨Z2840,Z6840,Z2840,Z2840⟩⟩,⟨⟨Z512,Z4696,(R Z7560 u118 118),Z512⟩,⟨(R u32 Z1432 32),Z5630,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨(R u116 Z3086 116),Z7061,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z670,Z5051,(R Z7714 u89 89),Z670⟩,⟨(R u32 Z1628 32),Z5809,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z6574,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7185 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3619,(R Z7346 u89 89),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1029,Z5211,Z1029,Z1029⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6769,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z310,Z3870,(R Z7490 u89 89),Z310⟩,⟨Z1255,Z5477,Z1255,Z1255⟩,⟨(R u112 Z2071 112),(R Z6228 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2957 50),Z6860,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z554,Z4812,(R Z7592 u118 118),Z554⟩,⟨Z1485,Z5679,Z1485,Z1485⟩,⟨Z2232,Z6396,Z2232,Z2232⟩,⟨Z3144,Z7092,Z3144,Z3144⟩⟩,⟨⟨Z737,Z5068,Z7747,Z737⟩,⟨(R u96 Z1654 96),Z5831,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z6616,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,(R (R Z7216 u74 74) u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z187,Z3675,(R Z7388 u118 118),Z187⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5260,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1968,Z6106,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6792,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4096,(R Z7519 u89 89),Z354⟩,⟨(R (R Z1354 u74 74) u89 89),Z5531,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2128,Z6264,Z2128,Z2128⟩,⟨(R Z2994 u114 114),Z6922,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z612 u74 74),Z4903,Z7610,(R Z612 u74 74)⟩,⟨(R u32 Z1535 32),Z5705,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z6438,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3175,(R Z7121 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z768,Z5116,(R Z7777 u118 118),Z768⟩,⟨Z1756,Z5861,Z1756,Z1756⟩,⟨(R u112 Z2390 112),(R Z6686 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,(R Z7256 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z247,Z3758,Z7414,Z247⟩,⟨Z1167,Z5289,Z1167,Z1167⟩,⟨Z2009,Z6144,Z2009,Z2009⟩,⟨Z2807,Z6811,Z2807,Z2807⟩⟩,⟨⟨Z400,Z4464,Z7537,Z400⟩,⟨Z1396,Z5586,Z1396,Z1396⟩,⟨Z2167,Z6300,Z2167,Z2167⟩,⟨Z3037,Z6992,Z3037,Z3037⟩⟩,⟨⟨Z648,Z4982,(R Z7689 u89 89),Z648⟩,⟨(R u32 Z1578 32),Z5744,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,(R Z6524 u89 89),Z2310,Z2310⟩,⟨Z3226,(R Z7153 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z894,Z5139,(R Z7823 u118 118),Z894⟩,⟨Z1845,Z5956,Z1845,Z1845⟩,⟨(R u112 Z2434 112),Z6723,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3463,(R (R Z7284 u74 74) u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3564,Z7319,(R u65 Z65 65)⟩,⟨(R Z1014 u52 52),Z5178,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨(R u112 Z2479 112),(R Z6751 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z292,Z3856,Z7458,Z292⟩,⟨(R u32 Z1219 32),Z5427,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R Z6194 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u52 52),Z6845,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u3 Z520 3),Z4732,Z7565,(R u3 Z520 3)⟩,⟨(R u96 Z1446 96),Z5644,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z6364,Z2217,Z2217⟩,⟨Z3101,Z7069,Z3101,Z3101⟩⟩,⟨⟨Z694,Z5056,(R (R Z7726 u89 89) u118 118),Z694⟩,⟨(R u32 Z1642 32),Z5813,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,Z6586,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7200 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3644,Z7354,(R u3 Z146 3)⟩,⟨Z1036,Z5230,Z1036,Z1036⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6774 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z330,Z3874,Z7494,Z330⟩,⟨Z1307,Z5484,Z1307,Z1307⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨Z2962,Z6865,Z2962,Z2962⟩⟩,⟨⟨(R Z562 u67 67),Z4848,Z7596,(R Z562 u67 67)⟩,⟨(R u85 Z1506 85),Z5686,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2237,(R Z6408 u89 89),Z2237,Z2237⟩,⟨Z3151,Z7097,Z3151,Z3151⟩⟩,⟨⟨Z741,Z5072,Z7752,Z741⟩,⟨(R u96 Z1658 96),Z5837,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),Z6628,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R Z7220 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3699,Z7398,(R Z191 u67 67)⟩,⟨Z1095,Z5264,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z6114,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z6797,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z366,Z4164,Z7523,Z366⟩,⟨(R (R Z1358 u74 74) u89 89),Z5554,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2134,(R Z6276 u118 118),Z2134,Z2134⟩,⟨Z2999,Z6950,Z2999,Z2999⟩⟩,⟨⟨(R Z617 u74 74),Z4916,Z7615,(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z5720,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),(R Z6494 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,Z7130,Z3182,Z3182⟩⟩,⟨⟨Z774,Z5120,(R Z7788 u118 118),Z774⟩,⟨(R Z1763 u114 114),Z5866,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2405 48),Z6698,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3441,(R Z7262 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z267,Z3762,Z7419,Z267⟩,⟨Z1180,Z5302,Z1180,Z1180⟩,⟨Z2015,Z6158,Z2015,Z2015⟩,⟨Z2816,Z6816,Z2816,Z2816⟩⟩,⟨⟨Z405,Z4512,Z7542,Z405⟩,⟨(R Z1407 u89 89),Z5594,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2179,Z6314,Z2179,Z2179⟩,⟨(R Z3047 u115 115),(R Z7029 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z653,Z4992,(R Z7694 u89 89),Z653⟩,⟨(R u32 Z1582 32),Z5752,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,Z6538,Z2314,Z2314⟩,⟨Z3234,(R Z7164 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z921,Z5143,(R Z7847 u118 118),Z921⟩,⟨(R u116 Z1850 116),Z5966,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2456 48),Z6732,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,(R Z7289 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3578,Z7325,(R Z87 u74 74)⟩,⟨Z1018,Z5185,Z1018,Z1018⟩,⟨Z1906,Z6030,Z1906,Z1906⟩,⟨(R u112 Z2483 112),(R Z6756 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z296,Z3860,(R Z7463 u118 118),Z296⟩,⟨(R u96 Z1235 96),Z5436,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z6202 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),Z6849,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,Z4751,(R Z7581 u89 89),Z539⟩,⟨(R u96 Z1456 96),Z5650,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨Z706,Z5060,Z7737,Z706⟩,⟨(R u96 Z1646 96),Z5823,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2343,Z6594,Z2343,Z2343⟩,⟨Z3328,(R Z7205 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,Z3660,Z7360,Z179⟩,⟨(R u85 Z1076 85),Z5247,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1946,Z6076,Z1946,Z1946⟩,⟨(R u116 Z2673 116),(R Z6782 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z342,Z3878,Z7499,Z342⟩,⟨Z1315,Z5498,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6244,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2976,(R Z6875 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z567,Z4875,Z7601,Z567⟩,⟨(R Z1515 u89 89),Z5695,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨Z3155,(R Z7102 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z748,Z5093,(R Z7761 u118 118),Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2376 112),Z6644,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,(R Z7225 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3706,Z7403,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1124 85),Z5272,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1989,(R Z6126 u89 89),Z1989,Z1989⟩,⟨Z2750,Z6802,Z2750,Z2750⟩⟩,⟨⟨Z378,Z4288,Z7528,Z378⟩,⟨Z1374,Z5561,Z1374,Z1374⟩,⟨Z2144,Z6284,Z2144,Z2144⟩,⟨Z3018,(R Z6960 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z628,Z4926,(R Z7624 u118 118),Z628⟩,⟨(R u96 Z1559 96),Z5727,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R Z6502 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u118 118),Z7136,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5126,(R Z7798 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z5872,Z1796,Z1796⟩,⟨(R u48 Z2410 48),Z6708,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3449,(R (R Z7267 u74 74) u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z276,Z3821,(R Z7434 u89 89),Z276⟩,⟨(R u85 Z1187 85),Z5306,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2019,Z6166,Z2019,Z2019⟩,⟨Z2823,(R Z6831 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4604,(R Z7547 u118 118),(R (R Z455 u74 74) u89 89)⟩,⟨Z1411,Z5603,Z1411,Z1411⟩,⟨(R Z2186 u74 74),(R Z6330 u118 118),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3052,(R (R Z7048 u74 74) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z659,Z5022,(R Z7698 u89 89),Z659⟩,⟨(R u96 Z1602 96),Z5792,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,(R Z6552 u118 118),Z2327,Z2327⟩,⟨Z3256,(R Z7174 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5147,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u116 Z1856 116),Z5976,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2462 48),(R Z6737 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3512,(R Z7302 u118 118),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z7311,(R u65 Z23 65)⟩,⟨Z967,Z5160,Z967,Z967⟩,⟨(R u116 Z1863 116),Z5992,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2472 112),(R Z6743 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z285,Z3828,Z7445,Z285⟩,⟨Z1193,Z5362,Z1193,Z1193⟩,⟨Z2024,(R Z6176 u74 74),Z2024,Z2024⟩,⟨(R Z2836 u115 115),(R Z6837 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4652,(R Z7557 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5624,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2197,Z6342,Z2197,Z2197⟩,⟨(R Z3078 u52 52),Z7058,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z667,Z5029,(R Z7704 u89 89),Z667⟩,⟨(R u96 Z1607 96),Z5800,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6568,Z2332,Z2332⟩,⟨Z3264,(R Z7181 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3616,Z7331,(R u3 (R u1 Z99 1) 3)⟩,⟨(R u116 Z1025 116),Z5192,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1922,Z6042,Z1922,Z1922⟩,⟨(R u113 Z2516 113),Z6765,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u3 Z305 3),Z3866,(R Z7480 u118 118),(R u3 Z305 3)⟩,⟨(R u96 Z1244 96),Z5473,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6222 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2936 113),Z6856,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z548,Z4767,Z7588,Z548⟩,⟨Z1476,Z5674,Z1476,Z1476⟩,⟨Z2229,Z6390,Z2229,Z2229⟩,⟨Z3132,Z7088,Z3132,Z3132⟩⟩,⟨⟨Z724,Z5065,(R Z7743 u118 118),Z724⟩,⟨(R u96 Z1651 96),Z5828,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,Z6604,Z2348,Z2348⟩,⟨Z3339,(R Z7212 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z184,Z3668,(R Z7378 u118 118),Z184⟩,⟨(R u85 Z1084 85),Z5257,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6788 u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3884,(R Z7515 u89 89),(R Z351 u67 67)⟩,⟨Z1333,Z5508,Z1333,Z1333⟩,⟨Z2119,Z6258,Z2119,Z2119⟩,⟨Z2985,Z6888,Z2985,Z2985⟩⟩,⟨⟨Z599,Z4898,(R Z7607 u118 118),Z599⟩,⟨(R u32 Z1532 32),Z5701,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),(R Z6430 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3164,(R Z7118 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z764,Z5104,Z7769,Z764⟩,⟨Z1749,Z5857,Z1749,Z1749⟩,⟨(R u112 Z2387 112),(R Z6680 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3420,(R Z7250 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3724,Z7409,(R u85 (R u65 Z237 65) 85)⟩,⟨Z1138,Z5283,Z1138,Z1138⟩,⟨Z2004,Z6138,Z2004,Z2004⟩,⟨Z2795,Z6808,Z2795,Z2795⟩⟩,⟨⟨Z385,Z4444,(R Z7534 u118 118),Z385⟩,⟨Z1385,Z5582,Z1385,Z1385⟩,⟨Z2162,Z6294,Z2162,Z2162⟩,⟨Z3031,Z6968,Z3031,Z3031⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4962,Z7631,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5741,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,(R (R Z6516 u89 89) u118 118),Z2305,Z2305⟩,⟨Z3222,(R Z7147 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5135,Z7813,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5950,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6718,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R Z7276 u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3559,Z7316,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5167,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6012 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),(R Z6748 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z289,Z3832,Z7453,Z289⟩,⟨(R u32 Z1215 32),Z5414,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,(R Z6184 u74 74),Z2028,Z2028⟩,⟨Z2843,Z6841,Z2843,Z2843⟩⟩,⟨⟨(R u3 Z517 3),Z4704,Z7561,(R u3 Z517 3)⟩,⟨(R u96 Z1440 96),Z5634,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2206,Z6352,Z2206,Z2206⟩,⟨(R u116 Z3087 116),(R Z7063 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z671,Z5053,(R (R Z7723 u89 89) u118 118),Z671⟩,⟨(R u32 Z1629 32),Z5810,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2336,Z6576,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7186 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3620,(R (R Z7348 u89 89) u118 118),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u116 Z1030 116),Z5213,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6770,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨(R u3 Z318 3),Z3871,Z7491,(R u3 Z318 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5479,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6230 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z6861,Z2958,Z2958⟩⟩,⟨⟨Z557,Z4821,Z7593,Z557⟩,⟨(R u85 Z1500 85),Z5681,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2233,Z6398,Z2233,Z2233⟩,⟨Z3145,Z7093,Z3145,Z3145⟩⟩,⟨⟨Z738,Z5069,(R Z7749 u118 118),Z738⟩,⟨(R u96 Z1655 96),Z5833,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),Z6618,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3376,(R Z7217 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3677,(R Z7389 u118 118),(R Z188 u67 67)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5261,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R Z1971 u118 118),Z6108,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z6793,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z356,Z4104,(R Z7520 u89 89),Z356⟩,⟨(R Z1355 u89 89),Z5537,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2130,Z6266,Z2130,Z2130⟩,⟨(R Z2996 u114 114),Z6933,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4904,Z7611,(R Z613 u74 74)⟩,⟨(R u96 Z1546 96),Z5706,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6440,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3176,(R Z7127 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z771,Z5117,Z7779,Z771⟩,⟨(R Z1759 u114 114),Z5862,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2402 48),(R Z6688 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,(R Z7258 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z261,Z3759,Z7415,Z261⟩,⟨(R u85 Z1175 85),Z5291,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2010,(R Z6150 u118 118),Z2010,Z2010⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6813 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z4468,Z7538,Z401⟩,⟨Z1403,Z5589,Z1403,Z1403⟩,⟨Z2168,(R Z6306 u89 89),Z2168,Z2168⟩,⟨Z3041,Z7000,Z3041,Z3041⟩⟩,⟨⟨Z650,Z4984,(R Z7690 u89 89),Z650⟩,⟨(R u32 Z1579 32),Z5745,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,(R Z6528 u89 89),Z2311,Z2311⟩,⟨Z3228,Z7154,Z3228,Z3228⟩⟩,⟨⟨(R u50 Z896 50),Z5140,(R Z7826 u118 118),(R u50 Z896 50)⟩,⟨Z1846,Z5958,Z1846,Z1846⟩,⟨(R u112 Z2435 112),(R Z6726 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3464,(R (R Z7285 u74 74) u118 118),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3566,Z7322,(R u65 Z67 65)⟩,⟨(R Z1015 u52 52),Z5182,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1900,Z6024,Z1900,Z1900⟩,⟨(R u112 Z2480 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z3857,Z7459,Z293⟩,⟨(R u32 Z1221 32),Z5429,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R Z6196 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2872 116),Z6846,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z522,Z4733,(R Z7578 u89 89),Z522⟩,⟨(R u96 Z1450 96),Z5645,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z6366,Z2218,Z2218⟩,⟨Z3105,Z7073,Z3105,Z3105⟩⟩,⟨⟨Z695,Z5057,Z7733,Z695⟩,⟨(R u96 Z1643 96),Z5814,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,Z6588,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7201 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3645,Z7355,Z158⟩,⟨(R u85 Z1070 85),Z5236,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1932,Z6064,Z1932,Z1932⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6778,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z335,Z3875,(R Z7496 u118 118),Z335⟩,⟨Z1309,Z5487,Z1309,Z1309⟩,⟨Z2084,Z6238,Z2084,Z2084⟩,⟨(R u50 Z2964 50),Z6866,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z563 u67 67),Z4854,Z7597,(R Z563 u67 67)⟩,⟨(R u85 Z1507 85),Z5690,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨Z3152,Z7098,Z3152,Z3152⟩⟩,⟨⟨Z745,Z5077,Z7753,Z745⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5843,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),(R Z6634 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R (R Z7222 u74 74) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3701,(R Z7400 u89 89),(R Z192 u67 67)⟩,⟨Z1114,Z5265,Z1114,Z1114⟩,⟨(R Z1975 u118 118),Z6116,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u50 Z2745 50),Z6798,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z372,Z4172,Z7524,Z372⟩,⟨(R Z1359 u74 74),Z5555,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2135,Z6278,Z2135,Z2135⟩,⟨Z3005,Z6952,Z3005,Z3005⟩⟩,⟨⟨Z618,Z4919,Z7616,Z618⟩,⟨(R u96 Z1556 96),Z5723,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R Z6496 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,(R Z7132 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z775,Z5122,(R Z7789 u118 118),Z775⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z6700,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3445,(R Z7263 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3763,Z7420,(R (R Z269 u2 2) u5 5)⟩,⟨Z1181,Z5303,Z1181,Z1181⟩,⟨Z2016,Z6160,Z2016,Z2016⟩,⟨Z2817,Z6817,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z443 65),Z4536,Z7543,(R u65 Z443 65)⟩,⟨(R Z1408 u89 89),Z5596,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2183,Z6316,Z2183,Z2183⟩,⟨(R Z3049 u115 115),(R Z7039 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z656,Z4993,(R Z7695 u89 89),Z656⟩,⟨(R u96 Z1599 96),Z5785,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,Z6540,Z2315,Z2315⟩,⟨Z3235,(R Z7165 u118 118),Z3235,Z3235⟩⟩,⟨⟨Z923,Z5144,(R Z7848 u118 118),Z923⟩,⟨(R u116 Z1852 116),Z5968,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2457 48),Z6733,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,Z7293,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3579,(R Z7327 u118 118),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u116 Z1019 116),Z5186,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1911,Z6032,Z1911,Z1911⟩,⟨(R u112 Z2484 112),(R Z6757 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z297,Z3861,Z7465,Z297⟩,⟨(R u96 Z1236 96),Z5439,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6208 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R Z6851 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z541,Z4755,(R (R Z7583 u89 89) u118 118),Z541⟩,⟨(R u96 Z1457 96),Z5652,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,Z6376,Z2225,Z2225⟩,⟨Z3121,(R Z7084 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z718 u74 74),Z5061,Z7738,(R Z718 u74 74)⟩,⟨(R u96 Z1647 96),Z5824,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2344,Z6596,Z2344,Z2344⟩,⟨Z3331,(R Z7206 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z180,Z3661,Z7361,Z180⟩,⟨(R u85 Z1077 85),Z5249,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1950,(R Z6084 u118 118),Z1950,Z1950⟩,⟨(R u116 Z2674 116),Z6783,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z346,Z3879,Z7500,Z346⟩,⟨Z1316,Z5499,Z1316,Z1316⟩,⟨Z2110,(R Z6250 u89 89),Z2110,Z2110⟩,⟨Z2978,(R Z6876 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z573,Z4878,Z7602,Z573⟩,⟨(R u32 Z1520 32),Z5696,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z6418,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3156,Z7103,Z3156,Z3156⟩⟩,⟨⟨Z749,Z5097,(R Z7762 u118 118),Z749⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R u112 Z2377 112),Z6648,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R Z7226 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,Z7404,(R u65 Z227 65)⟩,⟨(R u85 Z1126 85),Z5277,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1990,(R Z6128 u89 89),Z1990,Z1990⟩,⟨(R u50 Z2751 50),Z6803,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z379,Z4296,Z7529,Z379⟩,⟨Z1375,Z5563,Z1375,Z1375⟩,⟨Z2145,Z6286,Z2145,Z2145⟩,⟨(R (R Z3023 u51 51) u57 57),Z6961,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z634,Z4928,(R Z7625 u118 118),Z634⟩,⟨(R u96 Z1560 96),Z5730,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R Z6504 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,Z7137,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5127,(R Z7808 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1812 u115 115),Z5883,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2411 48),Z6710,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,(R Z7268 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z277,Z3822,(R Z7435 u89 89),Z277⟩,⟨(R u85 Z1188 85),Z5307,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2020,Z6168,Z2020,Z2020⟩,⟨Z2827,(R Z6832 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z471,Z4620,Z7548,Z471⟩,⟨(R Z1412 u89 89),Z5606,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2187 u74 74),(R Z6332 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3055,(R Z7051 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z660,Z5024,(R (R Z7700 u89 89) u118 118),Z660⟩,⟨(R u96 Z1603 96),Z5794,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨Z3258,(R Z7175 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5152,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨(R u48 Z2465 48),Z6738,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3514,Z7304,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3553,Z7312,(R u65 Z28 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5163,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1866,Z5994,Z1866,Z1866⟩,⟨(R u112 Z2473 112),Z6745,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z286,Z3829,Z7446,Z286⟩,⟨Z1194,Z5368,Z1194,Z1194⟩,⟨Z2025,(R Z6178 u74 74),Z2025,Z2025⟩,⟨(R Z2838 u115 115),(R Z6838 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4664,(R Z7558 u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5625,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z6344,Z2203,Z2203⟩,⟨(R u116 Z3080 116),Z7059,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z668,Z5046,(R (R Z7707 u89 89) u118 118),Z668⟩,⟨(R u96 Z1608 96),Z5805,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6570,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7183 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3617,(R Z7343 u89 89),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1027,Z5197,Z1027,Z1027⟩,⟨Z1923,Z6044,Z1923,Z1923⟩,⟨(R u113 Z2518 113),Z6766,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3868,(R Z7481 u118 118),Z308⟩,⟨(R u96 Z1245 96),Z5475,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z6224 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2942 u89 89),(R Z6858 u118 118),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z550,Z4773,Z7589,Z550⟩,⟨Z1479,Z5676,Z1479,Z1479⟩,⟨Z2230,Z6392,Z2230,Z2230⟩,⟨Z3133,(R Z7090 u118 118),Z3133,Z3133⟩⟩,⟨⟨Z735,Z5066,Z7745,Z735⟩,⟨(R u96 Z1652 96),Z5829,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),(R Z6612 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,(R Z7213 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z185,Z3670,Z7380,Z185⟩,⟨(R u85 Z1088 85),Z5258,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1959,(R Z6102 u74 74),Z1959,Z1959⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6790,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3885,(R (R Z7517 u89 89) u118 118),(R Z352 u67 67)⟩,⟨Z1348,Z5513,Z1348,Z1348⟩,⟨Z2121,Z6260,Z2121,Z2121⟩,⟨Z2988,(R Z6903 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z600,Z4900,Z7608,Z600⟩,⟨(R u32 Z1533 32),Z5702,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),(R Z6432 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3166,(R Z7119 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z765,Z5108,(R Z7771 u118 118),Z765⟩,⟨Z1751,Z5859,Z1751,Z1751⟩,⟨(R u112 Z2388 112),(R Z6682 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3432,(R (R Z7252 u74 74) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3733,Z7410,(R u65 Z238 65)⟩,⟨(R Z1147 u118 118),Z5284,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2006,Z6140,Z2006,Z2006⟩,⟨Z2796,Z6809,Z2796,Z2796⟩⟩,⟨⟨Z386,Z4452,Z7535,Z386⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨Z2164,Z6296,Z2164,Z2164⟩,⟨Z3032,Z6970,Z3032,Z3032⟩⟩,⟨⟨Z645,Z4965,Z7632,Z645⟩,⟨(R u32 Z1576 32),Z5742,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,(R Z6518 u89 89),Z2306,Z2306⟩,⟨Z3223,Z7148,Z3223,Z3223⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5137,Z7815,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z5951,Z1822,Z1822⟩,⟨(R u112 Z2432 112),Z6721,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,(R Z7277 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3560,Z7317,(R u65 Z62 65)⟩,⟨Z989,Z5173,Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6016,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6749 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z290,Z3852,Z7454,Z290⟩,⟨(R u32 Z1216 32),Z5417,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2029,(R (R Z6190 u74 74) u89 89),Z2029,Z2029⟩,⟨(R Z2862 u52 52),(R Z6843 u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z518,Z4708,Z7562,Z518⟩,⟨(R u96 Z1444 96),Z5635,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,(R Z6358 u89 89),Z2209,Z2209⟩,⟨(R u116 Z3092 116),Z7065,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z676,Z5054,(R (R Z7724 u89 89) u118 118),Z676⟩,⟨(R u32 Z1633 32),Z5811,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2337,(R Z6582 u118 118),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7193 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3632,(R Z7349 u89 89),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u116 Z1031 116),Z5217,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6771,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z320,Z3872,Z7492,Z320⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5480,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R Z6232 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z6862,Z2959,Z2959⟩⟩,⟨⟨(R Z559 u67 67),Z4831,Z7594,(R Z559 u67 67)⟩,⟨(R u85 Z1501 85),Z5682,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2235,Z6400,Z2235,Z2235⟩,⟨Z3147,Z7094,Z3147,Z3147⟩⟩,⟨⟨Z739,Z5070,Z7750,Z739⟩,⟨(R u96 Z1656 96),Z5834,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),Z6622,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R Z7218 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3680,(R Z7390 u118 118),(R Z189 u67 67)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5262,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1972,Z6110,Z1972,Z1972⟩,⟨(R u113 Z2724 113),(R Z6795 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z359,Z4124,(R Z7521 u89 89),Z359⟩,⟨(R (R Z1356 u74 74) u89 89),Z5540,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2131,Z6268,Z2131,Z2131⟩,⟨(R Z2997 u114 114),Z6946,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4908,(R Z7613 u118 118),(R Z614 u74 74)⟩,⟨(R u96 Z1547 96),Z5707,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6444,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3179,Z7128,Z3179,Z3179⟩⟩,⟨⟨Z772,Z5118,Z7781,Z772⟩,⟨(R Z1761 u114 114),Z5864,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2403 48),Z6692,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,(R (R Z7260 u74 74) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z262,Z3760,Z7416,Z262⟩,⟨(R u85 Z1177 85),Z5293,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2013,(R Z6152 u118 118),Z2013,Z2013⟩,⟨(R (R Z2813 u51 51) u53 53),Z6814,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4492,Z7539,Z403⟩,⟨Z1404,Z5591,Z1404,Z1404⟩,⟨Z2170,(R Z6308 u89 89),Z2170,Z2170⟩,⟨Z3044,(R Z7004 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z651,Z4986,(R (R Z7692 u89 89) u118 118),Z651⟩,⟨(R u32 Z1580 32),Z5746,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R Z6532 u89 89),Z2312,Z2312⟩,⟨Z3232,Z7156,Z3232,Z3232⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5141,Z7829,(R (R Z904 u2 2) u17 17)⟩,⟨(R u116 Z1847 116),(R Z5962 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2436 112),Z6728,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3465,(R (R Z7286 u74 74) u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3572,Z7323,(R u65 Z68 65)⟩,⟨Z1016,Z5183,Z1016,Z1016⟩,⟨Z1901,Z6026,Z1901,Z1901⟩,⟨(R u112 Z2481 112),(R Z6754 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z294,Z3858,Z7460,Z294⟩,⟨(R u96 Z1229 96),Z5430,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R Z6198 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2885 116),Z6847,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u3 Z529 3),Z4744,(R Z7579 u89 89),(R u3 Z529 3)⟩,⟨(R u96 Z1451 96),Z5648,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,Z6368,Z2219,Z2219⟩,⟨Z3108,(R Z7077 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z697,Z5058,Z7734,Z697⟩,⟨(R u96 Z1644 96),Z5815,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,Z6590,Z2341,Z2341⟩,⟨Z3320,(R Z7202 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3647,(R Z7357 u118 118),Z159⟩,⟨(R u85 Z1071 85),Z5240,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1934,Z6072,Z1934,Z1934⟩,⟨(R u116 Z2671 116),Z6779,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z336,Z3876,Z7497,Z336⟩,⟨Z1310,Z5489,Z1310,Z1310⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6240,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z6867,Z2965,Z2965⟩⟩,⟨⟨(R Z564 u67 67),Z4870,Z7598,(R Z564 u67 67)⟩,⟨Z1508,Z5692,Z1508,Z1508⟩,⟨Z2239,Z6412,Z2239,Z2239⟩,⟨Z3153,Z7099,Z3153,Z3153⟩⟩,⟨⟨Z746,Z5083,(R Z7759 u118 118),Z746⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5844,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6636 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R Z7223 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3703,Z7401,(R u65 Z221 65)⟩,⟨Z1121,Z5266,Z1121,Z1121⟩,⟨(R Z1976 u118 118),Z6118,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2748,Z6799,Z2748,Z2748⟩⟩,⟨⟨Z375,Z4212,(R Z7526 u118 118),Z375⟩,⟨Z1360,Z5557,Z1360,Z1360⟩,⟨Z2136,Z6280,Z2136,Z2136⟩,⟨Z3006,(R Z6954 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z621,Z4920,Z7617,Z621⟩,⟨(R u96 Z1557 96),Z5724,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z6498 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3190,Z7133,Z3190,Z3190⟩⟩,⟨⟨Z777,Z5123,(R Z7790 u118 118),Z777⟩,⟨(R u3 Z1783 3),Z5870,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2408 48),Z6702,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3446,(R Z7264 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3764,Z7421,(R (R Z270 u2 2) u5 5)⟩,⟨(R u85 Z1185 85),Z5304,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2017,Z6162,Z2017,Z2017⟩,⟨Z2821,(R Z6829 u89 89),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z447 65),Z4572,Z7544,(R u65 Z447 65)⟩,⟨(R Z1409 u89 89),Z5597,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2184 u74 74),Z6320,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3050 u115 115),(R Z7040 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z657,Z5001,(R Z7696 u89 89),Z657⟩,⟨(R u96 Z1600 96),Z5788,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,Z6542,Z2318,Z2318⟩,⟨Z3236,(R Z7166 u118 118),Z3236,Z3236⟩⟩,⟨⟨Z926,Z5145,Z926,Z926⟩,⟨Z1853,Z5970,Z1853,Z1853⟩,⟨(R u48 Z2458 48),Z6734,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3506,Z7294,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3613,Z7328,(R u3 (R u1 Z90 1) 3)⟩,⟨(R u116 Z1022 116),Z5189,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1918,(R Z6036 u74 74),Z1918,Z1918⟩,⟨(R u112 Z2485 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z298,Z3862,(R Z7469 u118 118),Z298⟩,⟨(R u96 Z1238 96),Z5445,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),Z6853,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,Z4757,(R Z7585 u89 89),Z542⟩,⟨(R u96 Z1458 96),Z5658,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R Z6382 u118 118),Z2226,Z2226⟩,⟨(R Z3128 u57 57),Z7085,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z5062,Z7739,(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z5825,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2345,Z6598,Z2345,Z2345⟩,⟨Z3333,(R Z7207 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z181,Z3663,(R Z7365 u118 118),Z181⟩,⟨(R u85 Z1078 85),Z5253,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1951,Z6090,Z1951,Z1951⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6784,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3880,(R Z7512 u89 89),(R Z347 u67 67)⟩,⟨Z1317,Z5501,Z1317,Z1317⟩,⟨Z2112,(R Z6252 u89 89),Z2112,Z2112⟩,⟨Z2979,(R Z6877 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z588,Z4880,Z7603,Z588⟩,⟨(R u32 Z1522 32),Z5697,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z6420,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3157,Z7104,Z3157,Z3157⟩⟩,⟨⟨Z761,Z5098,Z7765,Z761⟩,⟨(R u50 Z1724 50),Z5852,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2378 112),Z6652,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3412,(R (R Z7239 u74 74) u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,(R Z7406 u118 118),(R u65 Z231 65)⟩,⟨(R u85 Z1127 85),Z5278,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1993,Z6130,Z1993,Z1993⟩,⟨(R u50 Z2752 50),Z6804,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z380,Z4344,Z7530,Z380⟩,⟨Z1376,Z5564,Z1376,Z1376⟩,⟨Z2146,Z6288,Z2146,Z2146⟩,⟨(R (R Z3025 u51 51) u57 57),Z6962,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4930,(R Z7626 u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5731,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,(R Z6506 u89 89),Z2295,Z2295⟩,⟨(R Z3208 u118 118),Z7138,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5129,(R Z7809 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5926,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z6712,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,(R Z7270 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z281,Z3823,(R (R Z7439 u89 89) u118 118),Z281⟩,⟨(R u85 Z1189 85),Z5309,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2021,(R Z6170 u74 74),Z2021,Z2021⟩,⟨Z2833,(R (R Z6834 u89 89) u118 118),Z2833,Z2833⟩⟩,⟨⟨Z472,Z4632,Z7549,Z472⟩,⟨(R u32 Z1419 32),Z5618,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),Z6336,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3056,Z7054,Z3056,Z3056⟩⟩,⟨⟨Z663,Z5025,(R Z7701 u89 89),Z663⟩,⟨(R u96 Z1604 96),Z5796,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,Z6558,Z2329,Z2329⟩,⟨Z3260,(R Z7178 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5157,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u116 Z1858 116),Z5980,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2466 48),Z6739,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3527,Z7307,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39645 ok39645)
