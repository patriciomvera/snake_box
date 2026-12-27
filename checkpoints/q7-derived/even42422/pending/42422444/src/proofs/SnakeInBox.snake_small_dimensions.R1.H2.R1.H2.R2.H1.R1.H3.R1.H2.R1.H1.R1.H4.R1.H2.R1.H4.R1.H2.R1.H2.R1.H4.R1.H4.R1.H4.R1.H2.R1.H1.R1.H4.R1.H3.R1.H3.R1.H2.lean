import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s39445 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3178761) (lf 9224281842053018107918) (lf 1171593)) (node (lf 97318121824421) (lf 7896107267041817853976) (lf 1044946171204288554) (lf 97318121824421)) (node (lf 128106595131529) (lf 9372062977818008420398) (lf 128106595131529) (lf 128106595131529)) (node (lf 106390194915959185433296928) (lf 1157540566109143108) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 5301854223) (lf 3359031) (lf 7453223278585886048278) (lf 5301854223)) (node (lf 7583703081) (lf 8043681221830785957916) (lf 9224317901636362715206) (lf 7583703081)) (node (lf 131405666967755) (lf 9298122896727891165262) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040960235) (lf 7748326140072920563720) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782161559) (lf 3375473) (lf 1071941381091901466) (lf 118209782161559)) (node (lf 67623924949019) (lf 7896134291938117009438) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368533) (lf 1157540562351046668) (lf 14564368533) (lf 14564368533)) (node (lf 9372022478413690945710) (lf 8707529812508821061644) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 17044242358287) (lf 8043555114444149587984) (lf 8560199067492894195748) (lf 17044242358287)) (node (lf 1564849) (lf 6715425585324827770924) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 90170758348836) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979451) (lf 666610812995141646) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1188972293469110281) (lf 3293463) (lf 8781343814799604269076) (lf 1188972293469110281)) (node (lf 3154485291) (lf 6346391615862070296604) (lf 1044942872669356082) (lf 3154485291)) (node (lf 1053962173398221003) (lf 9298113876334496874550) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1892581) (lf 1157552661139882058) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3342661) (lf 909809593067388950) (lf 26939175854093)) (node (lf 29140480991253) (lf 9150566931048665137180) (lf 9224444009022999085138) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 9372026973210245202010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 7748380183268449107976) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119307280490633) (lf 3219847) (lf 8560199061995336056858) (lf 119307280490633)) (node (lf 4094074925) (lf 9371927861033094037534) (lf 4094074925) (lf 4094074925)) (node (lf 14564384919) (lf 1157552657113350158) (lf 14564384919) (lf 14564384919)) (node (lf 9445818463007429755056) (lf 9224065668171392303116) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 122606218076303) (lf 9298059812248247402512) (lf 1071947978161602598) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 7896107278036934131756) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869901) (lf 1157533967026012198) (lf 6241869901) (lf 6241869901)) (node (lf 1144052309766652090) (lf 7231817309306648477710) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 221197) (lf 3440927) (lf 909808493555761172) (lf 221197)) (node (lf 130304812884133) (lf 7895963154052764991516) (lf 1062964968028782642) (lf 130304812884133)) (node (lf 114912724082829) (lf 8043735281518988918842) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 5682227753418909384712) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638256168252850316) (lf 3359055) (lf 6125057707475405668378) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 8043555122140730982430) (lf 12416639143) (lf 12416639143)) (node (lf 14027448465) (lf 666607520298729480) (lf 14027448465) (lf 14027448465)) (node (lf 8855504637150434525356) (lf 1044909887320375304) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6107389979) (lf 5829855753602429288464) (lf 7305658340891777351716) (lf 6107389979)) (node (lf 1564735) (lf 9371765736944066543656) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 88520752709654) (lf 8120901717) (lf 8120901717)) (node (lf 136354744402100) (lf 909804095509184524) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 1315079681447624741) (lf 7895909108658213191704) (lf 7453376409769309945894) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 7600878309163263246382) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 141300532297770) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 7453232281387094294542) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 95118293082253) (lf 3424553) (lf 8781559987581718446100) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 8043591149838238384156) (lf 9224281871739832057924) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 9371873840927309676616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 9224011622776840503304) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 116560313385109) (lf 3473761) (lf 9224119719063502241818) (lf 116560313385109)) (node (lf 16711622839) (lf 9297978755151535980574) (lf 16711622839) (lf 16711622839)) (node (lf 46734814781461) (lf 725160913262510092) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058063) (lf 8781596009781667708936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 51129237020685) (lf 9297861653864642740240) (lf 945846087204618276) (lf 51129237020685)) (node (lf 17114325175) (lf 9371873823335123632168) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978075) (lf 891797397272313882) (lf 67626206978075) (lf 67626206978075)) (node (lf 136354878636214) (lf 8707745985290935238668) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 161631833538599) (lf 9371702677753190219800) (lf 130849266090026) (lf 161631833538599)) (node (lf 57729259986953) (lf 8855355985369596788782) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587355) (lf 107762944606258) (lf 17114587355) (lf 17114587355)) (node (lf 1056881) (lf 1044913185855258638) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1237135) (lf 3375377) (lf 9224317870850037137422) (lf 1237135)) (node (lf 128104447402121) (lf 7896134288639582126104) (lf 1044950569250865194) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 9371864822732938641460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105567) (lf 1157562556342026308) (lf 2105567) (lf 2105567))) (node (node (lf 11745239183) (lf 3350935) (lf 747680004871340054) (lf 11745239183)) (node (lf 11879702673) (lf 7896134290838605381660) (lf 8707809069770579001418) (lf 11879702673)) (node (lf 131405532717255) (lf 9372026966613175435342) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 738665108498317320) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419859607) (lf 3482023) (lf 7748515301152875118618) (lf 963870386419859607)) (node (lf 138001528610971) (lf 9371873817837565493278) (lf 138001528610971) (lf 138001528610971)) (node (lf 14295802005) (lf 1157506477624295438) (lf 14295802005) (lf 14295802005)) (node (lf 111225898279995991998988336) (lf 8707538819708075819020) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 52228882915343) (lf 9371720687753653223440) (lf 8707809048879858073636) (lf 52228882915343)) (node (lf 1548465) (lf 7600869300864496861228) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 1157533966891794468) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523833435) (lf 7748299121773691174926) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 10268844169) (lf 3424537) (lf 7748380189865518874644) (lf 10268844169)) (node (lf 1417261) (lf 6862900449926877265948) (lf 909835981346619442) (lf 1417261)) (node (lf 128657491869899) (lf 9298239977124063477814) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906709733) (lf 1157552661676752978) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3260743) (lf 7453367393773962166294) (lf 26939175837705)) (node (lf 12416622757) (lf 9372080982320913285148) (lf 12416622757) (lf 12416622757)) (node (lf 5436465225) (lf 9372063014101892137072) (lf 5436465225) (lf 5436465225)) (node (lf 130307900154029) (lf 882780298319052808) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969822190145161576584) (lf 3441021) (lf 8560235090792355086362) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 6641602578033813061672) (lf 8389107757) (lf 8389107757)) (node (lf 14430134471) (lf 1157562552718147598) (lf 14430134471) (lf 14430134471)) (node (lf 16980582629) (lf 8707601870102859120652) (lf 16980582629) (lf 16980582629))) (node (node (lf 8191210140627843104910) (lf 9371873810140984098832) (lf 909818389160411174) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 7600977387255553949740) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369941) (lf 1157554857747251238) (lf 8389369941) (lf 8389369941)) (node (lf 68727731888189) (lf 8559982882616152113166) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 352271) (lf 3178789) (lf 7305793440084505690132) (lf 352271)) (node (lf 1062946280693858444) (lf 6862963500321660567580) (lf 1126027458379579442) (lf 1062946280693858444)) (node (lf 130306960629963) (lf 9298140900131284402234) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 3539285) (lf 7305649328194964455450) (lf 29139004497941)) (node (lf 855785096552431766) (lf 8043564129339985739806) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948553) (lf 88519813185544) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 7453367386077380771848) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 7822104113566684741648) (lf 90163309264932) (lf 120409073901723)) (node (lf 8523341883) (lf 7527172394363048755240) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1062938032812687382) (lf 8120901657) (lf 8120901657)) (node (lf 17114800343) (lf 1071933684510441484) (lf 17114800343) (lf 17114800343))) (node (node (lf 99517413531813) (lf 6420178589958019465240) (lf 9224281855247157641254) (lf 99517413531813)) (node (lf 118211393167559) (lf 9371765740242601426990) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 141300800765994) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186097745982) (lf 882783596853936142) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 94568470151309) (lf 3244331) (lf 8781596016378737475604) (lf 94568470151309)) (node (lf 1071961176731410598) (lf 8043600157037493141532) (lf 9224317900536851087428) (lf 1071961176731410598)) (node (lf 1695823) (lf 9372026963314640552008) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 7748299118475156291592) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 30238650343447) (lf 3178857) (lf 909811792090578970) (lf 30238650343447)) (node (lf 12416524441) (lf 7896044219945569435678) (lf 12416524441) (lf 12416524441)) (node (lf 12544200349672429731860) (lf 725164211797442572) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132507191861423) (lf 5534662810227242549260) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 85837127663781805736280076) (lf 7822131135164449013776) (lf 1125990074983792676) (lf 85837127663781805736280076)) (node (lf 516157) (lf 8855401018067335692328) (lf 516157) (lf 516157)) (node (lf 67626072694811) (lf 1157536165243994138) (lf 67626072694811) (lf 67626072694811)) (node (lf 1693423836756508760) (lf 8707754992490189996044) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 127005875314855) (lf 6862972505321892069400) (lf 945863679390810154) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 9150512897748741242926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967038111) (lf 111059332055090) (lf 14967038111) (lf 14967038111)) (node (lf 2105585) (lf 7305793436785970806798) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1630359) (lf 3490065) (lf 9224434964440348983310) (lf 1630359)) (node (lf 128105521160357) (lf 7896161310237346398232) (lf 1062977062656868394) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 9298059833138968330294) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105565) (lf 1157554859894734918) (lf 2105565) (lf 2105565))) (node (node (lf 113811198713999) (lf 3473729) (lf 891795194289405974) (lf 113811198713999)) (node (lf 16174686381) (lf 7896161312436369653788) (lf 8781695125257353756746) (lf 16174686381)) (node (lf 131405532717199) (lf 9298122900026426048596) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 7453223270889304653832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84626873552489231146975240) (lf 3375481) (lf 9224254827052323602458) (lf 84626873552489231146975240)) (node (lf 1126004373065261210) (lf 9298113863140357341214) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 47834326425623) (lf 78068144414734) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107185) (lf 693631311784656908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664234464075638292494) (lf 9371765723749927010320) (lf 9224443983734231646244) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 8855247897879028072492) (lf 1515681) (lf 1515681)) (node (lf 138003407855771) (lf 1157554857613033508) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204713140443) (lf 675618012249899022) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 13490135177) (lf 3375389) (lf 909808493555695636) (lf 13490135177)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 1071965570347876402) (lf 59926403915789)) (node (lf 59928551710733) (lf 8043681238323460374586) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941733) (lf 1157554862176436328) (lf 1941733) (lf 1941733))) (node (node (lf 82209907356971112272592904) (lf 3457353) (lf 9224263832052555104278) (lf 82209907356971112272592904)) (node (lf 12148056213) (lf 7822176178857304195102) (lf 12148056213) (lf 12148056213)) (node (lf 7583965261) (lf 88520619204628) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091565) (lf 1044909887320309768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 32437673631771) (lf 3359103) (lf 8707908122574102265882) (lf 32437673631771)) (node (lf 12685107357) (lf 7600842277067709333544) (lf 12685107357) (lf 12685107357)) (node (lf 14430036119) (lf 1157532866306408468) (lf 14430036119) (lf 14430036119)) (node (lf 16711852213) (lf 747674507313201164) (lf 16711852213) (lf 16711852213))) (node (node (lf 270365) (lf 9372026932528314974224) (lf 1071947978161668134) (lf 270365)) (node (lf 1026937276964864197) (lf 8855364991469339918380) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8389369885) (lf 10804936746) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 738668407033200654) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 614443) (lf 3326245) (lf 8781532965983954173972) (lf 614443)) (node (lf 1433647) (lf 6715398554930970476572) (lf 7748524331441874059332) (lf 1433647)) (node (lf 114912724033677) (lf 9298276008120105762874) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 5682236760618164142088) (lf 1908841) (lf 1908841))) (node (node (lf 1243039678521868309) (lf 3359067) (lf 8707601877799440515098) (lf 1243039678521868309)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 50033618231379) (lf 1157540562082611208) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826438094895) (lf 7748524298456525225992) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119859250954395) (lf 6715317483540607893520) (lf 945846087204552740) (lf 119859250954395)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 1157562553255018518) (lf 14564384921) (lf 14564384921)) (node (lf 16711868599) (lf 909804095509250060) (lf 16711868599) (lf 16711868599))) (node (node (lf 125355869667493) (lf 7895918115857467949080) (lf 9224317884044176670758) (lf 125355869667493)) (node (lf 14430052551) (lf 8855274920576303972398) (lf 14430052551) (lf 14430052551)) (node (lf 6376054863) (lf 127554154201130) (lf 6376054863) (lf 6376054863)) (node (lf 17114816703) (lf 1044913185855193102) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 112161730035853) (lf 3506477) (lf 9224443974938138624020) (lf 112161730035853)) (node (lf 1071961176664227982) (lf 7822257242551085383708) (lf 7748542346939895201862) (lf 1071961176664227982)) (node (lf 52232104534031) (lf 9298086866831360507980) (lf 52232104534031) (lf 52232104534031)) (node (lf 132506789159081) (lf 7453160220494521352200) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047977422454807) (lf 3342697) (lf 1071941381091835930) (lf 1252047977422454807)) (node (lf 33539064487963) (lf 9297996769550045495326) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510330785989) (lf 141296639754252) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 7453124193896525578252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121506572230797) (lf 6420223621556246741008) (lf 8781532974780047196196) (lf 121506572230797)) (node (lf 499761) (lf 9371927866530652176424) (lf 499761) (lf 499761)) (node (lf 104576584825608357357895706) (lf 1157552657918656538) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2040041) (lf 9224281840953506480140) (lf 2040041) (lf 2040041))) (node (node (lf 1384489) (lf 8855220865286147522584) (lf 1126007667169984554) (lf 1384489)) (node (lf 110514274869385) (lf 9298113871936450363438) (lf 110514274869385) (lf 110514274869385)) (node (lf 778333) (lf 141302814277682) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 7453376396575170412558) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 22541666230281) (lf 3326229) (lf 693635709294297108) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 9372026936926361485336) (lf 1126030756914511914) (lf 8560081976655523119240)) (node (lf 1486237360290627659) (lf 8855364996966898057270) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 945866983227408458) (lf 1777825) (lf 1777825))) (node (node (lf 113811198828687) (lf 3178821) (lf 1062931982679621654) (lf 113811198828687)) (node (lf 3691421747) (lf 8855401011470265925660) (lf 8707908153360427843666) (lf 3691421747)) (node (lf 8781650092566125297862) (lf 9298239994716249522262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441600868428) (lf 747672308289945608) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 84628054252200188107194376) (lf 3473785) (lf 8707755000186771390490) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 9371909846634584522782) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 1157533965415399438) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464107210014928) (lf 7748326142271943819276) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 87421577519247) (lf 9371783738148436525072) (lf 909818389160345638) (lf 87421577519247)) (node (lf 2105505) (lf 7379535393577343860780) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675162) (lf 91270269976614) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052860663447770) (lf 9224047654872394416142) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 1071938082556952596) (lf 110512261177481)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 1062960569982206002) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 9371864826031473524794) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1876133) (lf 1157555961956515948) (lf 1876133) (lf 1876133))) (node (node (lf 79724190736521) (lf 3391821) (lf 9224281846451064619030) (lf 79724190736521)) (node (lf 30239992635415) (lf 6420241643651337650206) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965201) (lf 137449759055994) (lf 7583965201) (lf 7583965201)) (node (lf 130307497500845) (lf 882780298319118344) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50031738724379) (lf 3473791) (lf 9224443978236673507354) (lf 50031738724379)) (node (lf 16980091061) (lf 9297942731852075089960) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1125988427461771284) (lf 5973401673) (lf 5973401673)) (node (lf 15369674933) (lf 9224119711366920847372) (lf 15369674933) (lf 15369674933))) (node (node (lf 1319069) (lf 6420169582758764707864) (lf 8560172046994641551398) (lf 1319069)) (node (lf 125358554316997) (lf 9150666019036560490540) (lf 125358554316997) (lf 125358554316997)) (node (lf 14832853149) (lf 107762944606250) (lf 14832853149) (lf 14832853149)) (node (lf 16980598973) (lf 7748371179367729233934) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 24740957921293) (lf 3260711) (lf 9224263830953043476500) (lf 24740957921293)) (node (lf 61027123585067) (lf 8043564128240474112028) (lf 7748542345840383574084) (lf 61027123585067)) (node (lf 130305886822541) (lf 9298077857433082495048) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500509225) (lf 7305550239107557474312) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136316053) (lf 3318163) (lf 747682203894595610) (lf 117110136316053)) (node (lf 8120639513) (lf 7379517371482252951582) (lf 8120639513) (lf 8120639513)) (node (lf 14363033811) (lf 1125988426656464904) (lf 14363033811) (lf 14363033811)) (node (lf 1648386740299874350) (lf 8781559980984648679432) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 33537051025429) (lf 7895909104260166680592) (lf 1125990074983727140) (lf 33537051025429)) (node (lf 12819325087) (lf 7896134297435675148328) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 88521021210650) (lf 16711885001) (lf 16711885001)) (node (lf 15503909047) (lf 1071933684510507020) (lf 15503909047) (lf 15503909047))) (node (node (lf 30239724216359) (lf 6715371531134182948888) (lf 111055640870954) (lf 30239724216359)) (node (lf 1646665) (lf 7600959373956556062766) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 141303216980010) (lf 6375989279) (lf 6375989279)) (node (lf 2105473) (lf 882783596854001678) (lf 2105473) (lf 2105473)))) (node (node (node (lf 25840603766799) (lf 3195187) (lf 7453178242589612261398) (lf 25840603766799)) (node (lf 7583703087) (lf 9150422815860589019164) (lf 9224281872839343685702) (lf 7583703087)) (node (lf 61029271330831) (lf 9372026965513663807564) (lf 61029271330831) (lf 61029271330831)) (node (lf 8855486620552901755048) (lf 693629112761401352) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 100615985504407) (lf 3309933) (lf 909811792090644506) (lf 100615985504407)) (node (lf 34638576050203) (lf 9298059819944828796958) (lf 34638576050203) (lf 34638576050203)) (node (lf 117112149942421) (lf 1157532865769537548) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 666609713483513868) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414157133615939732) (lf 7379472327789397770256) (lf 8560181053094384680996) (lf 8117414157133615939732)) (node (lf 1056817) (lf 6641611587432091074604) (lf 1056817) (lf 1056817)) (node (lf 121510733439131) (lf 1157555956453589018) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712016089) (lf 9224317869750525509644) (lf 16712016089) (lf 16712016089))) (node (node (lf 57727112241161) (lf 8855256894083166552088) (lf 1062958370958917674) (lf 57727112241161)) (node (lf 128107132035269) (lf 9298140893534214635566) (lf 128107132035269) (lf 128107132035269)) (node (lf 761945) (lf 1157533969039278148) (lf 761945) (lf 761945)) (node (lf 3482023) (lf 7748542316153569624078) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1237129) (lf 3211529) (lf 8560235084195285319694) (lf 1237129)) (node (lf 101716168335525) (lf 8855337958876459368472) (lf 1062960569982205994) (lf 101716168335525)) (node (lf 128107132035209) (lf 9372080992216517935150) (lf 128107132035209) (lf 128107132035209)) (node (lf 1827037) (lf 1157552660737228868) (lf 1827037) (lf 1827037))) (node (node (lf 5301985295) (lf 3424567) (lf 7748371183765775745046) (lf 5301985295)) (node (lf 7583703057) (lf 9371846795140289593372) (lf 8781695123058330501190) (lf 7583703057)) (node (lf 114912858300559) (lf 9371909873022863589454) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846266603) (lf 8559982879317617229832) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3408241) (lf 1125984577425653786) (lf 14429708439)) (node (lf 67623924883483) (lf 8043708244528061857822) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832804037) (lf 1157554856002420748) (lf 14832804037) (lf 14832804037)) (node (lf 1974385) (lf 6051207673089068548108) (lf 1974385) (lf 1974385))) (node (node (lf 34636696870935) (lf 8855211853688846254096) (lf 8781559996377811468324) (lf 34636696870935)) (node (lf 1564833) (lf 6862999537914772619308) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 141298250367012) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389615707) (lf 666610813532012558) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1188989885655154697) (lf 3326231) (lf 9224110708565712601108) (lf 1188989885655154697)) (node (lf 3959791659) (lf 6420178592157042720796) (lf 1062957271447273522) (lf 3959791659)) (node (lf 119860593524939) (lf 9371900852629469298742) (lf 119860593524939) (lf 119860593524939)) (node (lf 1925349) (lf 1157554860163170378) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3162439) (lf 1044917583901769750) (lf 44531361898509)) (node (lf 11363464596172608782372) (lf 9298140883638609985564) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 8781397851398063046664) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 8707773014585280905242) (lf 6789122479188201341064)) (node (lf 4094074909) (lf 9298239963929923944478) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 1157554856136638478) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007699) (lf 6125057699778824273932) (lf 1007699) (lf 1007699))) (node (node (lf 7010483411371519295630) (lf 9371846788543219826704) (lf 1125991174495354918) (lf 7010483411371519295630)) (node (lf 1459212463857270853) (lf 8043681230626878980140) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369947) (lf 909818394999078950) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 7305604285601620901902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 352269) (lf 3473695) (lf 1044916484390141972) (lf 352269)) (node (lf 130303739076749) (lf 8043537106642709839900) (lf 1071972167417741362) (lf 130303739076749)) (node (lf 121509793849541) (lf 8043744288718243676218) (lf 121509793849541) (lf 121509793849541)) (node (lf 15638257831) (lf 630578717441228808) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638256168252850312) (lf 3457359) (lf 738675004102967322) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 9371720695450234617886) (lf 12819292327) (lf 12819292327)) (node (lf 14027432137) (lf 1157506477221642248) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007368015970476) (lf 1062924286098292744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 102815008792731) (lf 6346364587667236257808) (lf 7748380198661611896868) (lf 102815008792731)) (node (lf 4228341815) (lf 8043618178033072422952) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 141297310842902) (lf 5973385241) (lf 5973385241)) (node (lf 138553767657652) (lf 945832893065019404) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 160531650773029) (lf 8043483061248158040088) (lf 7748524314949199642662) (lf 160531650773029)) (node (lf 179225630408775) (lf 7822239238048180518958) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832738461) (lf 111055640805409) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 7748380186566983991310) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112710479126669) (lf 3457321) (lf 9224281845351552991252) (lf 112710479126669)) (node (lf 131403519221903) (lf 6863008536317934354460) (lf 8560235113882099269700) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 9371900862525073948744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915945) (lf 666607514460258312) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 116560313417877) (lf 3490145) (lf 84665751126042) (lf 116560313417877)) (node (lf 12416622761) (lf 9371765731446508404766) (lf 12416622761) (lf 12416622761)) (node (lf 48933972254741) (lf 1157506477490077708) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 9224317867551502254088) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85835946946058649289785356) (lf 9371648630159615164432) (lf 1044925280483164196) (lf 85835946946058649289785356)) (node (lf 12819226783) (lf 7896161319033439420456) (lf 12819226783) (lf 12819226783)) (node (lf 52232909840411) (lf 1157533966220705818) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144050660230742198) (lf 9224254819355742208012) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 100617059377319) (lf 6420241640352802766872) (lf 137447141163050) (lf 100617059377319)) (node (lf 57729259970569) (lf 9371864819434403758126) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070879) (lf 141300398063666) (lf 14967070879) (lf 14967070879)) (node (lf 2105599) (lf 1062927584633176078) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1368207) (lf 3408145) (lf 8707908115977032499214) (lf 1368207)) (node (lf 97318121808009) (lf 8855364980474223640600) (lf 1062964968028782634) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 9372026952319524274228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1826977) (lf 909835987185123398) (lf 1826977) (lf 1826977))) (node (node (lf 13892722831) (lf 3375425) (lf 7453232285785140805654) (lf 13892722831)) (node (lf 16174686383) (lf 8043708243428550230044) (lf 8781596046065551425610) (lf 16174686383)) (node (lf 113813078204559) (lf 9372062995410194464846) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 738665109035188232) (lf 16846250187) (lf 16846250187))) (node (node (lf 1253401) (lf 3506545) (lf 8560172040397571784730) (lf 1253401)) (node (lf 104466222637210) (lf 7896161313535881281566) (lf 104466222637210) (lf 104466222637210)) (node (lf 8117540287063797563540) (lf 1157507577135939598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991730552880) (lf 6051225687487578062860) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 52231030431771) (lf 7822203192758487072784) (lf 8781596025174830497828) (lf 52231030431771)) (node (lf 1548449) (lf 7822230229749414133804) (lf 1548449) (lf 1548449)) (node (lf 138003676356763) (lf 909817295487451172) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243499579) (lf 8559955861018387841038) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11342585993) (lf 3473689) (lf 81367216242708) (lf 11342585993)) (node (lf 24741897609229) (lf 7379409283991684235292) (lf 945864778902454322) (lf 24741897609229)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 1157555960211685458) (lf 1908965) (lf 1908965))) (node (node (lf 44531361882121) (lf 3293511) (lf 8560172038198548529174) (lf 44531361882121)) (node (lf 12416622741) (lf 6715371534432717832222) (lf 12416622741) (lf 12416622741)) (node (lf 7583965263) (lf 9372081028500401651824) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091621) (lf 891787497708011528) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969822190145161560200) (lf 3473789) (lf 8707809043382299934746) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 6862972514117985091624) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 725164212334313492) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582613) (lf 8781388846397831544844) (lf 16980582613) (lf 16980582613))) (node (node (lf 8191210140627843072142) (lf 9371900831738748370960) (lf 945847186716246054) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 8855355984270085161004) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 1157555957258895398) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227553884) (lf 8781343811501069385742) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 614415) (lf 3195173) (lf 7453367392674450538516) (lf 614415)) (node (lf 1062952877965025420) (lf 8043555121041219354652) (lf 1126029657402867762) (lf 1062952877965025420)) (node (lf 121509793849485) (lf 9371927876426256826426) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892551) (lf 7748263089678137262088) (lf 1892551) (lf 1892551))) (node (node (lf 46731190542357) (lf 3359063) (lf 7453223280784909303834) (lf 46731190542357)) (node (lf 3825655849) (lf 8855220868584682405918) (lf 3825655849) (lf 3825655849)) (node (lf 14027399313) (lf 1157532865501102088) (lf 14027399313) (lf 14027399313)) (node (lf 69826572574799) (lf 7748515291257270468616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 102265185861787) (lf 5829873768000938803216) (lf 882795691481841700) (lf 102265185861787)) (node (lf 4228309023) (lf 7600959370658021179432) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 1157554856673509398) (lf 14564384981) (lf 14564384981)) (node (lf 17114800311) (lf 1125976880844193804) (lf 17114800311) (lf 17114800311))) (node (node (lf 125905692598437) (lf 6862900447727854010392) (lf 8560235097389424853030) (lf 125905692598437)) (node (lf 127007486189767) (lf 7379535394676855488558) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087631) (lf 115454224187425) (lf 6376087631) (lf 6376087631)) (node (lf 14093889002892771967038) (lf 891790796242894862) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 112160656195725) (lf 3375405) (lf 9224317874148572020756) (lf 112160656195725)) (node (lf 1071953480082833550) (lf 9297978754052024352796) (lf 8781695121958818873412) (lf 1071953480082833550)) (node (lf 44535523106831) (lf 9372062992111659581512) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108474212521) (lf 9224038644374604775432) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47830836387863) (lf 3211625) (lf 945840589646413850) (lf 47830836387863)) (node (lf 16711622825) (lf 8043618172535514284062) (lf 16711622825) (lf 16711622825)) (node (lf 12544200349672429617172) (lf 1157515273583230988) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140203773485263) (lf 5682236762817187397644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85837127663781805736230924) (lf 8043492064049366286352) (lf 7453367401470543560740) (lf 85837127663781805736230924)) (node (lf 516153) (lf 9298122875837170237480) (lf 516153) (lf 516153)) (node (lf 67626072629275) (lf 945844442769276954) (lf 67626072629275) (lf 67626072629275)) (node (lf 1693423836756377656) (lf 9224263826554996965388) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 15503532199) (lf 7600842268271616311320) (lf 1044942872669356074) (lf 15503532199)) (node (lf 114912455614661) (lf 9298086850338686091310) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587343) (lf 141300800766002) (lf 17114587343) (lf 17114587343)) (node (lf 3187075) (lf 7453367389375915655182) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1630375) (lf 3522833) (lf 675621310784782356) (lf 1630375)) (node (lf 128104447385737) (lf 9371900836136794882072) (lf 1071984262045827114) (lf 128104447385737)) (node (lf 1663051) (lf 9371846809433940754486) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 1157555959406379078) (lf 1810593) (lf 1810593))) (node (node (lf 11745353871) (lf 3506497) (lf 909809593067323414) (lf 11745353871)) (node (lf 11879653521) (lf 8043735265026314502172) (lf 9224416983027188301898) (lf 11879653521)) (node (lf 131406606491847) (lf 9372026969911710318676) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727060930605) (lf 8560027915313891016712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054144109948558278664) (lf 3408249) (lf 7453376403172240179226) (lf 84628054144109948558278664)) (node (lf 137451571470490) (lf 8043744273325080887326) (lf 137451571470490) (lf 137451571470490)) (node (lf 103366625961301253300994070) (lf 88520215838734) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192074417) (lf 7231817308207136849932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572614550798358) (lf 7379535378184181071888) (lf 91262820892710) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 9150395803058917769260) (lf 2105529) (lf 2105529)) (node (lf 138003407790235) (lf 1157555957124677668) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067163867) (lf 675618012786769934) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 13490266249) (lf 3391773) (lf 945837291111530516) (lf 13490266249)) (node (lf 90671650296583557193433100) (lf 7895918118056491204636) (lf 1126008766681628722) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 9371846811632964010042) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676933) (lf 1157555961688080488) (lf 15906676933) (lf 15906676933))) (node (node (lf 82209907429036952849072140) (lf 3539273) (lf 7748542320551616135190) (lf 82209907429036952849072140)) (node (lf 846777897163456660) (lf 7895963155152276619294) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436448785) (lf 88521021857818) (lf 5436448785) (lf 5436448785)) (node (lf 132507057627309) (lf 1062924286098227208) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50029859676187) (lf 3383707) (lf 9224416956638909235226) (lf 50029859676187)) (node (lf 16980091067) (lf 7822203205952626606120) (lf 16980091067) (lf 16980091067)) (node (lf 8191327264458147414166) (lf 909815645347594260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980418773) (lf 7453232280287582666764) (lf 16980418773) (lf 16980418773))) (node (node (lf 270361) (lf 9372062961325334003728) (lf 1125991174495420454) (lf 270361)) (node (lf 116561924391109) (lf 9298086849239174463532) (lf 116561924391109) (lf 116561924391109)) (node (lf 14832853205) (lf 8657453098) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025498287898684) (lf 738668407570071566) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 1155085) (lf 3162407) (lf 9224254823753788719124) (lf 1155085)) (node (lf 61026184060971) (lf 7600842270470639566876) (lf 8560181070686570725444) (lf 61026184060971)) (node (lf 130306155323533) (lf 9372062984415078187066) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 639585916695986184) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243039680132481045) (lf 3391835) (lf 8781388854094412939290) (lf 1243039680132481045)) (node (lf 8120639541) (lf 8043591150937750011934) (lf 8120639541) (lf 8120639541)) (node (lf 5839167571) (lf 1157552656710696968) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740367253582) (lf 9224263824355973709832) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 119859250970779) (lf 6862891436130552741904) (lf 1044925280483098660) (lf 119859250970779)) (node (lf 8523341855) (lf 8855355982071061905448) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 747686059164614682) (lf 14564368585) (lf 14564368585)) (node (lf 17114652887) (lf 945832893065084940) (lf 17114652887) (lf 17114652887))) (node (node (lf 125356406538405) (lf 8043492068447412797464) (lf 8781695105466144456742) (lf 125356406538405)) (node (lf 14430101703) (lf 9150422825756193669166) (lf 14430101703) (lf 14430101703)) (node (lf 8523604055) (lf 141302814277674) (lf 8523604055) (lf 8523604055)) (node (lf 140204578824383) (lf 1062927584633110542) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 918828892453732493) (lf 3522861) (lf 6051225692985136201750) (lf 918828892453732493)) (node (lf 1450033) (lf 7896044218846057807900) (lf 8560199086184591867974) (lf 1450033)) (node (lf 61028197556239) (lf 9371873843126332932172) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835670185) (lf 9224047651573859532808) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1252047979033067543) (lf 3178861) (lf 1125984577425588250) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 9371783745845017919518) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832804051) (lf 88520081686540) (lf 14832804051) (lf 14832804051)) (node (lf 131407143362735) (lf 7748272099076415275020) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 103914386137229) (lf 7379454313390888255504) (lf 9224254832549881741348) (lf 103914386137229)) (node (lf 1056829) (lf 9372026945722454507560) (lf 1056829) (lf 1056829)) (node (lf 104576584816600607743361050) (lf 1062938033081122842) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2040025) (lf 8560235083095773691916) (lf 2040025) (lf 2040025))) (node (node (lf 22542605918217) (lf 7600878297068635340824) (lf 909835981346619434) (lf 22542605918217)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 778329) (lf 141303082745906) (lf 778329) (lf 778329)) (node (lf 3350935) (lf 7748524301755060109326) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 40133852274697) (lf 3162391) (lf 7231817312605183361044) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 9372062965723380514840) (lf 891820483057057842) (lf 8560118005452542083208)) (node (lf 120410416455883) (lf 9298086854736732602422) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105553) (lf 945866981079924810) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354318991) (lf 3195205) (lf 1071939182068580374) (lf 927837191354318991)) (node (lf 3959857203) (lf 9298122869240100470812) (lf 8781695129655400267858) (lf 3959857203)) (node (lf 8191291231262545068174) (lf 9372026971011221946454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441600868396) (lf 7231871349203642138632) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 84122774184073) (lf 3506553) (lf 8781541976481743814682) (lf 84122774184073)) (node (lf 4094124077) (lf 8855419026968287068190) (lf 4094124077) (lf 4094124077)) (node (lf 14564384979) (lf 909815644944941070) (lf 14564384979) (lf 14564384979)) (node (lf 9445818464107210014896) (lf 8559982881516640485388) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014032031895) (lf 7600959357463881646096) (lf 945847186716180518) (lf 105014032031895)) (node (lf 9445588753034933305504) (lf 8043618180232095678508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029609626) (lf 141298384584742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1144052860663447738) (lf 6051225688587089690638) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 110512261243017) (lf 3522845) (lf 1125981278890704916) (lf 110512261243017)) (node (lf 130304007577765) (lf 9297870667660967264284) (lf 1071967769371164722) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 8043708259921224646714) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15369543845) (lf 1126029660020228204) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 3457357) (lf 9224317875248083648534) (lf 97316511015053)) (node (lf 34638307581975) (lf 6641602572536254922782) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448525) (lf 725156514947497992) (lf 14027448525) (lf 14027448525)) (node (lf 139104127393965) (lf 891787497708077064) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3959676955) (lf 3506559) (lf 747687700915863588) (lf 3959676955)) (node (lf 12684992669) (lf 7822239234749645635624) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 1157509776696098838) (lf 8120901719) (lf 8120901719)) (node (lf 138555109966036) (lf 76969169731596) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1319065) (lf 6715317487938654404632) (lf 8707745999584586399782) (lf 1319065)) (node (lf 1630279) (lf 9372026947921477763116) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 141300398063658) (lf 14832804045) (lf 14832804045)) (node (lf 139105067180221) (lf 9224110705267177717774) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 42333143965709) (lf 3309863) (lf 7748542319452104507412) (lf 42333143965709)) (node (lf 61026049810447) (lf 9297942725255005323292) (lf 8560199085085080240196) (lf 61026049810447)) (node (lf 130306960629901) (lf 9371864833728054919240) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621357445551554600) (lf 7453124191697502322696) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117110136348821) (lf 3375457) (lf 7453232287984164061210) (lf 117110136348821)) (node (lf 12416639157) (lf 7600878300367170224158) (lf 12416639157) (lf 12416639157)) (node (lf 14631469267) (lf 1157562552315494408) (lf 14631469267) (lf 14631469267)) (node (lf 140203907735787) (lf 9224281838754483224584) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 51129237069845) (lf 8043483056850111528976) (lf 882795691481907236) (lf 51129237069845)) (node (lf 17114325179) (lf 8855364989270316662824) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 141297579343898) (lf 14564270233) (lf 14564270233)) (node (lf 139654621610198) (lf 1125976880844259340) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 1324087980348211239) (lf 7379454317788934766616) (lf 115454224252970) (lf 1324087980348211239)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523603999) (lf 137447141097505) (lf 8523603999) (lf 8523603999)) (node (lf 1056895) (lf 891790796242960398) (lf 1056895) (lf 1056895)))) (node (node (node (lf 43432789811215) (lf 3277107) (lf 9224065673668950442006) (lf 43432789811215)) (node (lf 3288702993) (lf 9297996768450533867548) (lf 8560235114981610897478) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 9372062994310682837068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 7231817306008113594376) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118208171548823) (lf 3162479) (lf 945840589646479386) (lf 118208171548823)) (node (lf 67624193450011) (lf 8043699237328807100446) (lf 67624193450011) (lf 67624193450011)) (node (lf 14295916693) (lf 891801246301208588) (lf 14295916693) (lf 14295916693)) (node (lf 8855513644349823500462) (lf 666609714020384780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8117414157133615939724) (lf 7527046280379342618640) (lf 8781541981979301953572) (lf 8117414157133615939724)) (node (lf 96718788214909369626001440) (lf 7600842279266732589100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 1125988427864424474) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 9224416948942327840780) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 9297978751853001097240) (lf 1071965570347876394) (lf 57727112224777)) (node (lf 114912455598217) (lf 9150666020136072118318) (lf 114912455598217) (lf 114912455598217)) (node (lf 761937) (lf 909834887673495620) (lf 761937) (lf 761937)) (node (lf 3514795) (lf 8560199055398266290190) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1368201) (lf 3293449) (lf 8707809036785230168078) (lf 1368201)) (node (lf 92919941079177) (lf 9371846792941266337816) (lf 1071967769371164714) (lf 92919941079177)) (node (lf 128107668906121) (lf 9371765743541136310324) (lf 128107668906121) (lf 128107668906121)) (node (lf 1827033) (lf 1157554859760517188) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3522871) (lf 9224110709665224228886) (lf 43433863667727)) (node (lf 11879702701) (lf 8043699236229295472668) (lf 9224416980828165046342) (lf 11879702701)) (node (lf 131405666967751) (lf 9150666037728258162766) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 9224065665972369047560) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3441009) (lf 7305793443383040573466) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 8855364983772758523934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 1157555955514064908) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 675616912738271244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52228882915351) (lf 9150359758868735950864) (lf 9224281854147646013476) (lf 52228882915351)) (node (lf 2105535) (lf 7379508371979579588652) (lf 2105535) (lf 2105535)) (node (lf 122610245066907) (lf 882795697723179044) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389615675) (lf 7305577264003856629774) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1188989886728896521) (lf 3375385) (lf 747678904822841364) (lf 1188989886728896521)) (node (lf 3959808043) (lf 6641539521041959993372) (lf 1071964470836232242) (lf 3959808043)) (node (lf 128656686547147) (lf 9298122883533751631926) (lf 128656686547147) (lf 128656686547147)) (node (lf 1925351) (lf 1157555959674814538) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 3211591) (lf 1062931982679687190) (lf 26939175854089)) (node (lf 11363464596172608667668) (lf 9371927859933582409756) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 9224119709167897591816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 8781559990880253329434) (lf 7969714099905612644488)) (node (lf 8389107765) (lf 9372026940224896368670) (lf 8389107765) (lf 8389107765)) (node (lf 14967038163) (lf 1157555955648282638) (lf 14967038163) (lf 14967038163)) (node (lf 1007667) (lf 738667308058443788) (lf 1007667) (lf 1007667))) (node (node (lf 8191075032088930599054) (lf 9371864802941729341456) (lf 882796790993535014) (lf 8191075032088930599054)) (node (lf 178125984563269) (lf 8855337969871575646252) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869853) (lf 1157536166049300518) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019293) (lf 7453178238191565750286) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 614413) (lf 3490079) (lf 1062930883168059412) (lf 614413)) (node (lf 846773498580074636) (lf 9371702679952213475356) (lf 1062977062656868402) (lf 846773498580074636)) (node (lf 130305886871749) (lf 8855419042361449857082) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958119) (lf 630578717978099720) (lf 1958119) (lf 1958119))) (node (node (lf 7674638256168252833928) (lf 3391829) (lf 738675004639838234) (lf 7674638256168252833928)) (node (lf 12819292311) (lf 6862972508620426952734) (lf 12819292311) (lf 12819292311)) (node (lf 16174948557) (lf 725164211529007112) (lf 16174948557) (lf 16174948557)) (node (lf 9298226494919463764140) (lf 1071931485487251464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120407194837147) (lf 6420151563962208682000) (lf 8781397866791225835556) (lf 120407194837147)) (node (lf 4228341807) (lf 9297996775047603634216) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 1157536164975558678) (lf 8120901705) (lf 8120901705)) (node (lf 1135043460841767092) (lf 1044912086343565324) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 160532187643941) (lf 9371648634557661675544) (lf 9224263840848648126502) (lf 160532187643941)) (node (lf 179226167279687) (lf 8855256906177794457646) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353181) (lf 111061479538730) (lf 16980353181) (lf 16980353181)) (node (lf 14093889002893577404478) (lf 9224119712466432475150) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 112711552868493) (lf 3522857) (lf 8560235087493820203028) (lf 112711552868493)) (node (lf 131404458746023) (lf 7822239228152575868956) (lf 8707809066472044118084) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 9298122893429356281928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608430249) (lf 666607514997129224) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954862087519273109) (lf 3514795) (lf 882790193923702810) (lf 954862087519273109)) (node (lf 12416622745) (lf 7600896314765679738910) (lf 12416622745) (lf 12416622745)) (node (lf 51132995510293) (lf 725162012774154252) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735759) (lf 8781695088973470040072) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85837127537679366701088780) (lf 6198817656675055681552) (lf 1062939679261081636) (lf 85837127537679366701088780)) (node (lf 17114325167) (lf 8855392010868080934952) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195803) (lf 909815645750247450) (lf 67626341195803) (lf 67626341195803)) (node (lf 139653413519542) (lf 7453376395475658784780) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 11745435815) (lf 6641602569237720039448) (lf 891820483057057834) (lf 11745435815)) (node (lf 99135164195684672269221896) (lf 7822347324439237607470) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967038159) (lf 111055640870945) (lf 14967038159) (lf 14967038159)) (node (lf 2105597) (lf 1071934784022134798) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1630351) (lf 3440913) (lf 8781695092272004923406) (lf 1630351)) (node (lf 128104984289445) (lf 9298086838244058185752) (lf 1071972167417741354) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 8043618185729653817398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1810649) (lf 1157536168196784198) (lf 1810649) (lf 1810649))) (node (node (lf 96217938927759) (lf 3408193) (lf 82466727870486) (lf 96217938927759)) (node (lf 11879686313) (lf 9298086840443081441308) (lf 9224317903835385970762) (lf 11879686313)) (node (lf 131406606491851) (lf 9372081009808703979598) (lf 131406606491851) (lf 131406606491851)) (node (lf 1126030764565946570) (lf 7231862342004387381256) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 13745439023113) (lf 3539313) (lf 8707745992987516633114) (lf 13745439023113)) (node (lf 137451705696443) (lf 8043735266125826129950) (lf 137451705696443) (lf 137451705696443)) (node (lf 1761367) (lf 725164211931660302) (lf 1761367) (lf 1761367)) (node (lf 111225898279994892218925104) (lf 6125012663782550487052) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 34636696838159) (lf 7822239221555506102288) (lf 9224317882944665042980) (lf 34636696838159)) (node (lf 2105533) (lf 7896017206044386557996) (lf 2105533) (lf 2105533)) (node (lf 138003407855819) (lf 1157536165915082788) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 9224038647673139658766) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13490069641) (lf 3490073) (lf 882786895388819476) (lf 13490069641)) (node (lf 59926403964965) (lf 7526983236581629083676) (lf 1044943972181000242) (lf 59926403964965)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241477) (lf 1126015364221583442) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 3342663) (lf 9224254824853300346902) (lf 44533509398537)) (node (lf 103915996881045) (lf 6862945487022662680606) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465169) (lf 9372081032898448162936) (lf 5436465169) (lf 5436465169)) (node (lf 132507057823917) (lf 909801896485928968) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 3506557) (lf 8781596019677272358938) (lf 1269787)) (node (lf 12685107381) (lf 7379481348182792060968) (lf 12685107381) (lf 12685107381)) (node (lf 14430134423) (lf 693635715132768276) (lf 14430134423) (lf 14430134423)) (node (lf 16980582581) (lf 9224110704167666089996) (lf 16980582581) (lf 16980582581))) (node (node (lf 1318945) (lf 9298122862643030704144) (lf 1044926379994791974) (lf 1318945)) (node (lf 125907840344261) (lf 9371864818334892130348) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 1157562554328760358) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025499227553852) (lf 9224065669270903930894) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 352283) (lf 3227941) (lf 7748515297854340235284) (lf 352283)) (node (lf 1062952877763625100) (lf 9297933718055750565916) (lf 1126030756914511922) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 9298239979323086733370) (lf 130305886871693) (lf 130305886871693)) (node (lf 1892519) (lf 8707493781512778776584) (lf 1892519) (lf 1892519))) (node (node (lf 46732801155093) (lf 3424599) (lf 7748371185964799000602) (lf 46732801155093)) (node (lf 3825655833) (lf 9297942726354516951070) (lf 3825655833) (lf 3825655833)) (node (lf 16174948497) (lf 1157533965012746248) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574767) (lf 9224254817156718952456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119857371906203) (lf 6346382602065745772560) (lf 891802890870800420) (lf 119857371906203)) (node (lf 8523341879) (lf 7896107275837910876200) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 1157555956185153558) (lf 14564384969) (lf 14564384969)) (node (lf 16711999703) (lf 882782497342373900) (lf 16711999703) (lf 16711999703))) (node (node (lf 125906229502117) (lf 7600770210677578252312) (lf 8707809049979369701414) (lf 125906229502117)) (node (lf 13893181639) (lf 7600896323561772761134) (lf 13893181639) (lf 13893181639)) (node (lf 8523604059) (lf 115459526115370) (lf 8523604059) (lf 8523604059)) (node (lf 17114816751) (lf 909805195020812302) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 112161729937549) (lf 3391789) (lf 9224416953340374351892) (lf 112161729937549)) (node (lf 1071961176731410574) (lf 9371765730346996776988) (lf 9224416979728653418564) (lf 1071961176731410574)) (node (lf 61028197556295) (lf 9372081006510169096264) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803273) (lf 675614713715015688) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447000599) (lf 3228009) (lf 1044919782924959770) (lf 47832447000599)) (node (lf 16711622809) (lf 8855274911780210950174) (lf 16711622809) (lf 16711622809)) (node (lf 119311307530437) (lf 1157516373094875148) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 639588115719241740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86322065875085) (lf 8855148803294062952464) (lf 7748515306650433257508) (lf 86322065875085)) (node (lf 516145) (lf 9371909852132142661672) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961290) (lf 1157540563290570778) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070709319761976) (lf 7748542315054057996300) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12282355879) (lf 7822203197156533583896) (lf 1062957271447273514) (lf 12282355879)) (node (lf 119310502125765) (lf 9371873826633658515502) (lf 119310502125765) (lf 119310502125765)) (node (lf 14966972575) (lf 141301337702450) (lf 14966972575) (lf 14966972575)) (node (lf 3219847) (lf 7748515294555805351950) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 891803995751956616) (lf 3178773) (lf 7453160227091591118868) (lf 891803995751956616)) (node (lf 6789194545579406164104) (lf 8855401009271242670104) (lf 1126027458379579434) (lf 6789194545579406164104)) (node (lf 50033081294923) (lf 9371864823832450269238) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 1157562556476244038) (lf 1777873) (lf 1777873))) (node (node (lf 13892837519) (lf 3522881) (lf 945838390623158294) (lf 13892837519)) (node (lf 16174686377) (lf 9371900838335818137628) (lf 9224434997425697816650) (lf 16174686377)) (node (lf 131405532684431) (lf 9372062998708729348180) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722466349) (lf 9224110701968642834440) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107210772) (lf 3424633) (lf 7748524308352129875994) (lf 84628054252200188107210772)) (node (lf 137451705688218) (lf 8855401012569777553438) (lf 137451705688218) (lf 137451705688218)) (node (lf 12617996333166656897046) (lf 141296773971982) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 132507191877809) (lf 7305604284502109274124) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572614550798350) (lf 8043618164838932889616) (lf 882796790993469478) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9371756731943835041836) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 1125990077601628196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578791643) (lf 7453160223793056235534) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 1044916484390076436) (lf 92919001391241)) (node (lf 90673421238059478307651596) (lf 8043492070646436053020) (lf 945866977925742642) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 8043699252721969889338) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 1126027460996972648) (lf 15906676901) (lf 15906676901))) (node (node (lf 82209907429036952849072136) (lf 3195211) (lf 8560199059796312801302) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 8043537107742221467678) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 141302814277665) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590605) (lf 1071931485487185928) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3959660571) (lf 3408255) (lf 8781713113267584204826) (lf 3959660571)) (node (lf 12685058221) (lf 8855220874082240544808) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 1157552657516003348) (lf 1777753) (lf 1777753)) (node (lf 16980418741) (lf 7748380185467472363532) (lf 16980418741) (lf 16980418741))) (node (node (lf 270353) (lf 9372080975723843518480) (lf 7453367402570055188518) (lf 270353)) (node (lf 125358017413317) (lf 9371873825534146887724) (lf 125358017413317) (lf 125358017413317)) (node (lf 14832853197) (lf 17247387690) (lf 14832853197) (lf 14832853197)) (node (lf 16980599021) (lf 7231862345302922264590) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1946296333) (lf 3211559) (lf 7453376399873705295892) (lf 1946296333)) (node (lf 25841409253391) (lf 7822203199355556839452) (lf 8781541999571487998020) (lf 25841409253391)) (node (lf 130306960629957) (lf 8855355999663247949896) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642281) (lf 639585917232857096) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339658901) (lf 3490139) (lf 9224110711864247484442) (lf 99516339658901)) (node (lf 3825541145) (lf 8855247890182446678046) (lf 3825541145) (lf 3825541145)) (node (lf 120410953392339) (lf 1157554855733985288) (lf 120410953392339) (lf 120410953392339)) (node (lf 1648386740367253550) (lf 7748542312855034740744) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1286173) (lf 7600761199080276983824) (lf 1062939679261016100) (lf 1286173)) (node (lf 12819325111) (lf 9371864816135868874792) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 88521021145114) (lf 16711885013) (lf 16711885013)) (node (lf 17114652855) (lf 1044912086343630860) (lf 17114652855) (lf 17114652855))) (node (node (lf 125356406571173) (lf 8855148807692109463576) (lf 107756703334442) (lf 125356406571173)) (node (lf 15503909063) (lf 9297996778346138517550) (lf 15503909063) (lf 15503909063)) (node (lf 6376054815) (lf 129753177489450) (lf 6376054815) (lf 6376054815)) (node (lf 17114718399) (lf 1071934784022069262) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1171471) (lf 3359023) (lf 693636808805924886) (lf 1171471)) (node (lf 3288719401) (lf 8043618171436002656284) (lf 8707773038774536716358) (lf 3288719401)) (node (lf 61029271330887) (lf 9371927886321861476428) (lf 61029271330887) (lf 61029271330887)) (node (lf 9150666052579048063176) (lf 6051225685288554807304) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1252047979033116695) (lf 3195245) (lf 882790193923768346) (lf 1252047979033116695)) (node (lf 34638576115755) (lf 7896107270340352737310) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510330785941) (lf 882794047046451212) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773255855) (lf 8781289767206029213708) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506572181645) (lf 6641602564839673528336) (lf 7453376408669798318116) (lf 121506572181645)) (node (lf 466993) (lf 9372062974519473537064) (lf 466993) (lf 466993)) (node (lf 121510733439179) (lf 1157554856941944858) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039993) (lf 8707809035685718540300) (lf 2039993) (lf 2039993))) (node (node (lf 57727112241189) (lf 7822239225953552613400) (lf 945864778902454314) (lf 57727112241189)) (node (lf 128107668906183) (lf 9298122879135705120814) (lf 128107668906183) (lf 128107668906183)) (node (lf 778321) (lf 141303216980018) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 8560181040999756775438) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 40134926016521) (lf 3211543) (lf 7453178241490100633620) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 9372080980121890029592) (lf 909834881834975282) (lf 8560118009301034123400)) (node (lf 129207314784459) (lf 9371873831031705026614) (lf 129207314784459) (lf 129207314784459)) (node (lf 1712289) (lf 1157540566511796298) (lf 1712289) (lf 1712289))) (node (node (lf 1187857) (lf 3227973) (lf 1125982378402332694) (lf 1187857)) (node (lf 1378133375436881971) (lf 9371909845535072895004) (lf 9224416987425234813010) (lf 1378133375436881971)) (node (lf 8781587041621250719886) (lf 9372081014206750490710) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1639371844329504812) (lf 7305658325498614562824) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 101715094462613) (lf 3539321) (lf 9224263834251578359834) (lf 101715094462613)) (node (lf 4094124061) (lf 9150566932148176764958) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748119) (lf 1157536164438687758) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107209818288) (lf 8707556834106585333772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 122606218076311) (lf 7896107262643771342864) (lf 1044926379994726438) (lf 122606218076311)) (node (lf 1613893) (lf 8855274919476792344620) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 141298384650278) (lf 1810525) (lf 1810525)) (node (lf 1144052860663316666) (lf 693632410759413774) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 900812294652559497) (lf 3359007) (lf 882786895388885012) (lf 900812294652559497)) (node (lf 130304007577741) (lf 9371657643955939688476) (lf 1126010965704917042) (lf 130304007577741)) (node (lf 114912724082885) (lf 8855364999165921312826) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 1157562559026380908) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 3490125) (lf 9224434968838395494422) (lf 114908697059469)) (node (lf 11437260579666835947542) (lf 6862963501421172195358) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14027448521) (lf 1157502079175065608) (lf 14027448521) (lf 14027448521)) (node (lf 9298240007368016167116) (lf 909801896485994504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6107160603) (lf 3539327) (lf 747687701452734500) (lf 6107160603)) (node (lf 16980091053) (lf 7896026211044618059816) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1157516373765963798) (lf 5973401625) (lf 5973401625)) (node (lf 138555109966004) (lf 882782497342308364) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1319057) (lf 6862891440528599253016) (lf 8781532975879558823974) (lf 1319057)) (node (lf 47834058006599) (lf 9372080991117006307372) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 108856349114401) (lf 16980353237) (lf 16980353237)) (node (lf 16980484285) (lf 747675606287958030) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 42334217707533) (lf 3326247) (lf 8560199058696801173524) (lf 42334217707533)) (node (lf 61026049777679) (lf 9371729701549977747484) (lf 8707773037675025088580) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 8855365006862502707272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621361843598065704) (lf 7748272096877392019464) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 98966516727957) (lf 3408225) (lf 7748380193164053757978) (lf 98966516727957)) (node (lf 12416639145) (lf 7822239229252087496734) (lf 12416639145) (lf 12416639145)) (node (lf 14631485651) (lf 725157614727577612) (lf 14631485651) (lf 14631485651)) (node (lf 132507192090831) (lf 8560235080896750436360) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 33537051025421) (lf 8855139796094808195088) (lf 891802890870865956) (lf 33537051025421)) (node (lf 12819292335) (lf 9150512894450206359592) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 882794047985975322) (lf 16711884953) (lf 16711884953)) (node (lf 139654621610166) (lf 7453367388276404027404) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 161631296618535) (lf 7895963151853741735960) (lf 127550328553514) (lf 161631296618535)) (node (lf 57729259987013) (lf 9150485876150976970798) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070935) (lf 137449758998570) (lf 14967070935) (lf 14967070935)) (node (lf 1056893) (lf 909805195020877838) (lf 1056893) (lf 1056893)))) (node (node (node (lf 43433863553039) (lf 3391797) (lf 738672805616582678) (lf 43433863553039)) (node (lf 7583703085) (lf 9371783744745506291740) (lf 8707809067571555745862) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 9372081008709192351820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579047833768) (lf 7305604282303086018568) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12282175639) (lf 3244399) (lf 1044919782925025306) (lf 12282175639)) (node (lf 32439015923739) (lf 9371864810638310735902) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368581) (lf 1157536164304470028) (lf 14564368581) (lf 14564368581)) (node (lf 9372026984762365821102) (lf 7231790286609372577804) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8117414157133615890572) (lf 7822194185559232315408) (lf 9224263839749136498724) (lf 8117414157133615890572)) (node (lf 1564861) (lf 8855220876281263800364) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 1157562553523453978) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523849851) (lf 9224434963340837355532) (lf 8523849851) (lf 8523849851))) (node (node (lf 89464347826477860678582280) (lf 9371765728147973521432) (lf 1126008766681628714) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 9298239972726016966702) (lf 128107668906181) (lf 128107668906181)) (node (lf 1056861) (lf 1157536168062566468) (lf 1056861) (lf 1056861)) (node (lf 3547567) (lf 8707773007988211138574) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1630345) (lf 3326217) (lf 8781596013080202592270) (lf 1630345)) (node (lf 128104447402149) (lf 9371864807339775852568) (lf 1126010965704917034) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 8043618184630142189620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827025) (lf 1157555959272161348) (lf 1827025) (lf 1827025))) (node (node (lf 10671497359) (lf 3359035) (lf 747680004334469142) (lf 10671497359)) (node (lf 11879702697) (lf 9371864809538799108124) (lf 8560235117180634153034) (lf 11879702697)) (node (lf 122609439695047) (lf 9298239990318203011150) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429905047) (lf 3457393) (lf 7453367395972985421850) (lf 14429905047)) (node (lf 138001394393243) (lf 9298086841542593069086) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832803989) (lf 1157562552583929868) (lf 14832803989) (lf 14832803989)) (node (lf 111225898279995991999184944) (lf 675616913275142156) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 34636696870927) (lf 9297933711458680799248) (lf 8560235096289913225252) (lf 34636696870927)) (node (lf 1548473) (lf 7527082324569524437036) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 1157532867380150308) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727731871803) (lf 7453151216593801478158) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1188989886728962057) (lf 3408153) (lf 747678905359712276) (lf 1188989886728962057)) (node (lf 1342104577880981547) (lf 6715326497336932417564) (lf 1126007667169984562) (lf 1342104577880981547)) (node (lf 128657491853515) (lf 9371909859828724056118) (lf 128657491853515) (lf 128657491853515)) (node (lf 15705358564) (lf 1157562556744679498) (lf 15705358564) (lf 15705358564))) (node (node (lf 44531361898505) (lf 3227975) (lf 1071939182068645910) (lf 44531361898505)) (node (lf 101716973625493) (lf 9372026939125384740892) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465229) (lf 9372081016405773746266) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639725) (lf 74770146476040) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 9224281848650087874586) (lf 7969822190145161576596)) (node (lf 4094009373) (lf 9372080983420424912926) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631447) (lf 1125988427059118094) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 7748371178268217606156) (lf 679987) (lf 679987))) (node (node (lf 8191210140627843104918) (lf 7822347307946563190800) (lf 891803990382493734) (lf 8191210140627843104918)) (node (lf 178126521434181) (lf 9150485875051465343020) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241820749) (lf 1157552658723962918) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019261) (lf 7748326143371455447054) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 221199) (lf 3522847) (lf 1071938082557018132) (lf 221199)) (node (lf 1062952877965025444) (lf 6641602571436743295004) (lf 1071984262045827122) (lf 1062952877965025444)) (node (lf 112713566560397) (lf 9150566947541339553850) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3424597) (lf 7231862351899992031258) (lf 1220629)) (node (lf 12282290327) (lf 7822203200455068467230) (lf 12282290327) (lf 12282290327)) (node (lf 14027432081) (lf 74769609531400) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007367613317292) (lf 1125974681821003784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073885339) (lf 7600743184681767469072) (lf 9224119724561060380708) (lf 120409073885339)) (node (lf 4228341791) (lf 9371783751342576058408) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 1157552657650221078) (lf 5973286937) (lf 5973286937)) (node (lf 17114800359) (lf 1062926485121482764) (lf 17114800359) (lf 17114800359))) (node (node (lf 160532187676709) (lf 6198817661073102192664) (lf 7748542329347709157414) (lf 160532187676709)) (node (lf 179226167328839) (lf 9297978763947629002798) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826911) (lf 111059332055082) (lf 1826911) (lf 1826911)) (node (lf 14093889002893577273406) (lf 78068681359374) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 112711552966797) (lf 3195179) (lf 8707809040083765051412) (lf 112711552966797)) (node (lf 855780697969049742) (lf 7896026204447548293148) (lf 8781596042767016542276) (lf 855780697969049742)) (node (lf 8707854109071898083468) (lf 9371909869724328706120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803301) (lf 7453151213295266594824) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 3539297) (lf 891797393312661530) (lf 1237015)) (node (lf 16711622837) (lf 7822257243650597011486) (lf 16711622837) (lf 16711622837)) (node (lf 102762089264516544363790356) (lf 1157507577001721868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 9224416946743304585224) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663781805736280084) (lf 6862900443329807499280) (lf 1071946878650040356) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 9371900844932887904296) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694859) (lf 909811795781828634) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 7748524300655548481548) (lf 2039929) (lf 2039929))) (node (node (lf 12282306727) (lf 7822194189957278826520) (lf 909834881834975274) (lf 12282306727)) (node (lf 99135754527527676485877768) (lf 8855364992568851546158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587351) (lf 111061479538738) (lf 17114587351) (lf 17114587351)) (node (lf 2105593) (lf 1125977980355887118) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1368215) (lf 3457297) (lf 9224416950041839468558) (lf 1368215)) (node (lf 101716168319113) (lf 9371873814539030609944) (lf 1126015363751493674) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 7896107283534492270646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1810641) (lf 1157552660871446598) (lf 1810641) (lf 1810641))) (node (node (lf 113810124972175) (lf 3440961) (lf 882787994900447254) (lf 113810124972175)) (node (lf 11879686289) (lf 9371873816738053865500) (lf 8707908148962381332554) (lf 11879686289)) (node (lf 122609439694991) (lf 8855401042256591503444) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 3252619) (lf 8781532969282489057306) (lf 31337759301653)) (node (lf 1126004373065261210) (lf 8855392005370522796062) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 48934106488855) (lf 1157516373229092878) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 693631311247785996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 52228882882575) (lf 9297978747454954586128) (lf 9224434976534976888868) (lf 52228882882575)) (node (lf 1515697) (lf 8043591158634331406380) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 1157552658589745188) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204713140459) (lf 5682272792713718054926) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 11342651529) (lf 3522841) (lf 891794094777778196) (lf 11342651529)) (node (lf 59926403964941) (lf 7600770212876601507868) (lf 1062958370958917682) (lf 59926403964941)) (node (lf 42336231399437) (lf 9372080996614564446262) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241445) (lf 1157562557281550418) (lf 15638241445) (lf 15638241445))) (node (node (lf 82208726765350394861289480) (lf 3408201) (lf 7453376400973216923670) (lf 82208726765350394861289480)) (node (lf 12685058213) (lf 7379454321087469649950) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 88520082333708) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091597) (lf 945830694041763848) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080612379) (lf 3539325) (lf 9224317877447106904090) (lf 2080612379)) (node (lf 12685107373) (lf 7527055300772736909352) (lf 12685107373) (lf 12685107373)) (node (lf 14967038151) (lf 141297176690708) (lf 14967038151) (lf 14967038151)) (node (lf 16711983317) (lf 747674506776330252) (lf 16711983317) (lf 16711983317))) (node (node (lf 270367) (lf 8855419019271705673744) (lf 1062940778772709414) (lf 270367)) (node (lf 125908377247941) (lf 8043708252224643252268) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241755165) (lf 3355787297) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025499227422780) (lf 6125057700878335901710) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 614427) (lf 3309861) (lf 8707745989688981749780) (lf 614427)) (node (lf 8707709976289488437388) (lf 9371720694350722990108) (lf 7453376426261984362564) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 9372026955618059157562) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 9224002615577585745928) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 3539287) (lf 8560027925209495666714) (lf 46732801187861)) (node (lf 8120639543) (lf 9371729702649489375262) (lf 8120639543) (lf 8120639543)) (node (lf 1728595) (lf 909815644542287880) (lf 1728595) (lf 1728595)) (node (lf 62129856700463) (lf 7453376393276635529224) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 981886983952629915) (lf 6420169578360718196752) (lf 909817289648717860) (lf 981886983952629915)) (node (lf 4228243487) (lf 8855337967672552390696) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 1125988427595989014) (lf 16711885015) (lf 16711885015)) (node (lf 16711999671) (lf 891789696731332620) (lf 16711999671) (lf 16711999671))) (node (node (lf 98967590600869) (lf 7822131139562495524888) (lf 8781596026274342125606) (lf 98967590600869)) (node (lf 127008023060679) (lf 8043618181331607306286) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376087583) (lf 141301337702442) (lf 6376087583) (lf 6376087583)) (node (lf 17114816735) (lf 945833992576647182) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 918828892453732493) (lf 3457325) (lf 9224434967738883866644) (lf 918828892453732493)) (node (lf 8781505959783715618958) (lf 7600896313666168111132) (lf 9224444001326417690692) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 8855365009061525962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803241) (lf 675614714251886600) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47832447049751) (lf 3309929) (lf 1062934181702877210) (lf 47832447049751)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 14564368595) (lf 88520081621004) (lf 14564368595) (lf 14564368595)) (node (lf 140203773452495) (lf 639588116256112652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 103914386186381) (lf 9297870661063897497616) (lf 8560172045895129923620) (lf 103914386186381)) (node (lf 499769) (lf 9298140890235679752232) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 1044923634571608090) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070709319761976) (lf 8707773006888699510796) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1035927981531660455) (lf 7895990173451506008088) (lf 1071964470836232234) (lf 1035927981531660455)) (node (lf 128106595147973) (lf 7896161322331974303790) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587295) (lf 127554154201138) (lf 17114587295) (lf 17114587295)) (node (lf 3252619) (lf 9224254820455253835790) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1122313) (lf 3293461) (lf 6051225691885624573972) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9371909843336049639448) (lf 1126029657402867754) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 7822347328837284118582) (lf 5302231115) (lf 5302231115)) (node (lf 2105561) (lf 945866977925742625) (lf 2105561) (lf 2105561))) (node (node (lf 13892968591) (lf 3547567) (lf 1044917583901704214) (lf 13892968591)) (node (lf 16174686353) (lf 8043744272225569259548) (lf 9224444004624952574026) (lf 16174686353)) (node (lf 131406606491791) (lf 9372081013107238862932) (lf 131406606491791) (lf 131406606491791)) (node (lf 68726792233005) (lf 747672307753074696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 8560181047596826542106) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9298122870339612098590) (lf 1548349) (lf 1548349)) (node (lf 12617996333166656798742) (lf 141296774037518) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 132507057856721) (lf 7453178237092054122508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572614550765582) (lf 9297996761853464100880) (lf 891803990382428198) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 9371765739143089799212) (lf 2105521) (lf 2105521)) (node (lf 8191345281055680184474) (lf 1157562554194542628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 138004481663163) (lf 7748308128972945932302) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 110511187435657) (lf 3473693) (lf 1062930883167993876) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 8855148809891132719132) (lf 1044946171204288562) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 8855355991966666555450) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876165) (lf 1157562558757945448) (lf 1876165) (lf 1876165))) (node (node (lf 82209907429036952849055752) (lf 3293515) (lf 8781559988681230073878) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 9297915704756752678942) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 141303082745889) (lf 5436416017) (lf 5436416017)) (node (lf 139104127590573) (lf 1125974681820938248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6107144219) (lf 3441023) (lf 9224434971037418749978) (lf 6107144219)) (node (lf 12685058205) (lf 9150368779262130241576) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 1157554856539291668) (lf 5973401685) (lf 5973401685)) (node (lf 16980287669) (lf 8707610877302113878028) (lf 16980287669) (lf 16980287669))) (node (node (lf 1319071) (lf 5829873772398985314328) (lf 7748515307749944885286) (lf 1319071)) (node (lf 125358554284229) (lf 8855419034664868462636) (lf 125358554284229) (lf 125358554284229)) (node (lf 16980353243) (lf 107756703268897) (lf 16980353243) (lf 16980353243)) (node (lf 16980599005) (lf 7453223274187839537166) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 5167751181) (lf 3227943) (lf 7748524305053594992660) (lf 5167751181)) (node (lf 61026049810471) (lf 7895990175650529263644) (lf 9224263857341322543172) (lf 61026049810471)) (node (lf 121509793800333) (lf 9150503904843137646664) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129453998121) (lf 7231763262812585050120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525703317) (lf 3539291) (lf 747682203357724698) (lf 117108525703317)) (node (lf 8120639529) (lf 6863008537417445982238) (lf 8120639529) (lf 8120639529)) (node (lf 119861130461395) (lf 1157555955245629448) (lf 119861130461395) (lf 119861130461395)) (node (lf 1648379043718479918) (lf 8560199052099731406856) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 15944730714125) (lf 7822122127965194256400) (lf 1071946878649974820) (lf 15944730714125)) (node (lf 12819325103) (lf 7822347321140702724136) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 141297579278362) (lf 14564368537) (lf 14564368537)) (node (lf 17114521783) (lf 1062926485121548300) (lf 17114521783) (lf 17114521783))) (node (node (lf 1368103) (lf 9297870665461944008728) (lf 108856349179946) (lf 1368103)) (node (lf 1035945575865450695) (lf 9371783754641110941742) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8523604047) (lf 141303082745898) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099197104318) (lf 1125977980355821582) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 3154255887) (lf 3457327) (lf 693636809342795798) (lf 3154255887)) (node (lf 3288719377) (lf 8855274910680699322396) (lf 8781560015069509140550) (lf 3288719377)) (node (lf 61028197523471) (lf 9150666036628746534988) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579048063144) (lf 693629112224530440) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671562903) (lf 3244397) (lf 891797393312727066) (lf 10671562903)) (node (lf 67624193450035) (lf 8043681222930297585694) (lf 67624193450035) (lf 67624193450035)) (node (lf 14295916741) (lf 882782501436162060) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017742) (lf 9224011624975863758860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8117288054694580748428) (lf 6862963493724590800912) (lf 7748524313849688014884) (lf 8117288054694580748428)) (node (lf 1056825) (lf 9372080988917983051816) (lf 1056825) (lf 1056825)) (node (lf 138003542139091) (lf 1071945232335880218) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712016089) (lf 8781596011980690964492) (lf 16712016089) (lf 16712016089))) (node (node (lf 26940786663433) (lf 7896026202248525037592) (lf 1044943972181000234) (lf 26940786663433)) (node (lf 128106595147913) (lf 9371909855430677545006) (lf 128106595147913) (lf 128106595147913)) (node (lf 1056863) (lf 141304022384690) (lf 1056863) (lf 1056863)) (node (lf 3449251) (lf 9224263827654508593166) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926082057) (lf 3277079) (lf 8707556838504631844884) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 6198817663272125448220) (lf 945863679390810162) (lf 8560118009301034107016)) (node (lf 129207314800843) (lf 7896161326730020814902) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445732885817342951584) (lf 1044946175029739594) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9346855575561) (lf 3293509) (lf 882787994900512790) (lf 9346855575561)) (node (lf 1482805) (lf 8855419025868775440412) (lf 9224435001823744327762) (lf 1482805)) (node (lf 8781650092566125297806) (lf 9298239996915272777818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441399271468) (lf 7453232278088559411208) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 119307280507029) (lf 3187075) (lf 7748542322750639390746) (lf 119307280507029)) (node (lf 8389107771) (lf 9298140884738121613342) (lf 8389107771) (lf 8389107771)) (node (lf 14564384967) (lf 945844441963970574) (lf 14564384967) (lf 14564384967)) (node (lf 9445818464106941382832) (lf 8781343810401557757964) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 105014032031887) (lf 8855337954478412857360) (lf 1062940778772643878) (lf 105014032031887)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 1157532867514368038) (lf 6241869909) (lf 6241869909)) (node (lf 1135045110511911098) (lf 693632411296284686) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 122893) (lf 3408159) (lf 891794094777843732) (lf 122893)) (node (lf 103915460010125) (lf 6420223628153316507676) (lf 1044950569250865202) (lf 103915460010125)) (node (lf 130306155323595) (lf 9371873833230728282170) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908967) (lf 1157562559160598638) (lf 1908967) (lf 1908967))) (node (node (lf 114908697043081) (lf 3539277) (lf 9224443976037650251798) (lf 114908697043081)) (node (lf 11437260579666835849238) (lf 7600833264370896437278) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16174948559) (lf 1157503178686709768) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007368016167084) (lf 945830694041829384) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50031738740763) (lf 5756068777307456864272) (lf 7231871364596804927524) (lf 50031738740763)) (node (lf 16980091037) (lf 9297978760649094119464) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 82466190925846) (lf 5973385289) (lf 5973385289)) (node (lf 138555109834932) (lf 891789696731267084) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1351717) (lf 7600761203478323494936) (lf 9224254833649393369126) (lf 1351717)) (node (lf 1468220762757857351) (lf 6863008546213539004462) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832803997) (lf 108862456250410) (lf 14832803997) (lf 14832803997)) (node (lf 16980353213) (lf 747675606824828942) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 42334217805837) (lf 3408169) (lf 8707773011286746021908) (lf 42334217805837)) (node (lf 61027123585039) (lf 6862999529118679597084) (lf 8781560013969997512772) (lf 61027123585039)) (node (lf 8117504253868195217548) (lf 9150512912042392404040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 8559928836122088685576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 116558702772373) (lf 3440993) (lf 8707610884998695272474) (lf 116558702772373)) (node (lf 12416639129) (lf 8043600158137004769310) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 1157503178955145228) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 8707809033486695284744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129237069837) (lf 9150287701274697891856) (lf 909817289648783396) (lf 51129237069837)) (node (lf 12819292319) (lf 9298086847040151207976) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 891801247240732698) (lf 1794139) (lf 1794139)) (node (lf 139654621479094) (lf 7748515293456293724172) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 161631833489447) (lf 9297915701458217795608) (lf 129749620244522) (lf 161631833489447)) (node (lf 40136939708425) (lf 9371846805035894243374) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070927) (lf 141304022384682) (lf 14967070927) (lf 14967070927)) (node (lf 1056889) (lf 945833992576712718) (lf 1056889) (lf 1056889)))) (node (node (node (lf 3154370575) (lf 3424565) (lf 7231862349700968775702) (lf 3154370575)) (node (lf 3288670225) (lf 7896107269240841109532) (lf 8781596043866528170054) (lf 3288670225)) (node (lf 114912858300615) (lf 7896161339924160348238) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052578913616040) (lf 7453178234893030866952) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429659287) (lf 3285391) (lf 1062934181702942746) (lf 14429659287)) (node (lf 67623924949035) (lf 7822347315643144585246) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311307415701) (lf 945844441829752844) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762097385646) (lf 7453151215494289850380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302559) (lf 7895981161854204739600) (lf 7748542328248197529636) (lf 1302559)) (node (lf 1564857) (lf 9371729710346070769708) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 1157516374705487908) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827377979483) (lf 5682263785514463297550) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 89464347826477860678565896) (lf 8043618169236979400728) (lf 945866977925742634) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 9372026949020989390894) (lf 119310502109321) (lf 119310502109321)) (node (lf 729169) (lf 945863684692525124) (lf 729169) (lf 729169)) (node (lf 3383707) (lf 8781559984283183562766) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p39445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c3f38c2d0fd230ac3f28c2f0fb2185c1cc83930b620cac3d993c1124a0dd416b82d90fea2d044fe890302561c3401d84b518254f0619585b10ede1ecc4898d31924e24921e7c7e90fca4eec35e86bf277e1a3c3f187e7185a30ac61787d90c220e641c693c516820b5c14083cf018e34c43b78913122a1fd43fb8925120a1c342fd84b90f6626441958065278134c61e780c70fc61f9c6168549275627f21e7c7e30fce30b49e28b4105ae133c3f293bf185e1f649e68d3127a20f3c3b753cf8c360e641cb93ce8bff4b1433b43cf8fb21f943f18c2f0fce30b49df84cf278a2d0416b93cd1a62308c3f48c2b05024eec35e868f0c36185c2ff853b0a8a1c346138c13120a0eac3fb862710c20f3c0ff801708114f463f187e918560a043f38c2d05ae1f949dd86bd0d7e4efc34787d90c360e641cb891512321fdc3fc890510c61c340ff84b9002e26449e7c06501894f362a085a90ede4f2e274934d122534c69e287e90fca4eec35e86bf04524efc3f18c231a6213ec69a53c9838e0ea2698c7e318461f9c21587e50fd219fc1ec83ab1a624f1e14f873c9a634f1c95f8d30a78f0e840e3c8a125a6071a9e2c7e90fca4eec35e842b0d7e08a49df87e703e21cec39e862709be13dc14f81c90c7e07023f9d2df03bd07066c78e030fe6070244fc84f10a3236444f47f390a21fcc1d453bfa7761f8c3f38c2d0fd230ac3f2861b0c2e194432a86531682304c31886bf0d7a1cec9df83ab080d4f0e364826c905f1ff441753c182fa29b29dfc7e70fca0e5c1c986270e7a193c9dec1c9042d4eee3f3862527731f8c3ae53b79be2374c17f8e36a76b188c3f387e527670ac439e53b18a121cea9d7c5b102d54eb697d89128dff375c681822b1b211bf637f86250df94eae30b839907264ea6093800302554e9e6eb8e3904ae36a29d2ce1508da38fa9d1c7e90fca1a0435e53a18c8a1bda9cfc025273b214c400c91f10014b663f287e30f321644959485d90ba4b641e2539b872e0e14009800d04cd4e661cb8385001e002413353978e4a37d29cac7e30bd6187a9c9c5a50b924d5a9c8c28d039208529c7c37b0eda4d64447537b89864dea9abd35702d54cd699a821ca6c318243f19360a71b0e1430481a88d6b1ad4313538b8fb6167c3c593858c024e143e353898d964e1e30092ff270b24c446d5335851a4cd410d538383720cc41aa839aa70313642cb537f8c5e074a4e4c07d00f627229bec28504954dee1d58408a6c712f42ef937326c6187c20d855307711c863f484c90e4133e60f2821499eb33d467c839aa6f30eac2dd845ea6ef19943358626a6eb1fa439053738b6616d41dc5371939a01e44f5536f911a0dea9b6c7271e214dae38286d6a6d303bc4f95363897a4d8c30f53678f8e4d1e9a3837aa6cb072410f536387da126a9b0c49b09421a2437c530fa61e1d6a9afc53b26ad4d763fe88e6a6b71db49acc7f712294d5e3008833124e2372991d32302c54d56493886ca6a7079413353518c560ee29a7c1b90b86019c0bd534d924e2312471c7fb11c618029a5c3cd00294d262d68697046e10ec43888bd91ca22f29a3c88b126324cc498481d924220729a2c21d0026103a6c3c7f512261daa6c2cd871b0a0e6a9a1c62d076d4d06326933f8fa21d7299ec64f0c4d4cee34186c4a673142406f53378c9a189a99ac63903a94cce1468335039209126cacd951b2e0e6a998c1bb2622185c1cd532f82d60a9441a932d922e21fa995c6290c4d4ca631a863b08b9048e0dd8122a64f06dc0d153258d06189a991c83906f61fec44953219b6a36c41cd4d999b32366c1cd481f81e21fc640f87f111520f1298fc37f263b0ac498bc0dd262e038a98dc4f709b54c6617493178aae4c4298ac6370c4d4c4e0dd855b02514c460dd8128a61f19343258014a61b1a1c984530b8c8e189a97ec32b25f94c263228626a60f13ec26d53058f9a19143b248879266221a981c6870c4d4c0620a84368f971f6c2eb87caa5ff1f6c3e552fd8fba16c41bd816b111a4bee4938832a5f31f8438592f786f6241c4848890a5eb249c48152f387de0f5a978c6390c4d232e49988caa5df2404460c933118123ce48f88f2a5db0ac40ea52eb8c8a1d8242cc85911ff23fc40f52e98fd21f943f18c8d0d9a321a973c25704ba3452972c7e90fca1f8c6018bff0d222f8a971d2d5078522ae46c88aaa5c307740e292dfa582214a3f9c7f311414b763f9885ca5b721741e392d98fe622b296bc7e90fce19d433b83d903e20f0c0ee92d59156236442d52d38fe62142968c4470771205648f881498331b443668c18a5674acc3f287e3071a0e14185879aa59f14343ad52cd84ba0782965c2c90eb94b261ee83c2a58f1f9c3f18393070a1d6c3ae852d05914b1631087e90fce186c30b8641081219fa43cc29d03c2215443c52c389ee1cea960c91f10914afe3f387e509f61cea43dc8ff10f54af66ec804d1af122de46c88b6a57338940288dd8a5671a2c95992b9009e355a45ac8a511694aee48f8898a573014495952b78fce1f8c294875aa56b13dc1dc52b39ad201346e452b1809a375a957c42d07514ab63f387e50e79229649088a490d3243c43447ef83c21fbc42b52ab8a561372433c86710ab248442a52a988da0f1a953cd4d04ae350a952cdd304ae38ca951c64d0eb9) (ReplayFast.packedGroup 6 0x24543fb874503662034536806113220a0c05b474580a61f8c3f48c2b0fce30b40ed8c130ca615143f28c2f0fb24f043a286911322019460a41c1984e137c3f187e918561f9c61681db1826194c2a283cf0fca30bc30d86111c621a4c3488b97182a348c233805300ca019c4c88a6d0e8a0b5c1698b41180a07240e04d238fc61fa461587e5185e0f3c3f38c2d03b6304c3298e310d2230543498b97184e15141c9838d0a1218dc691805300ca019c4c88a6d0e8a1cf416b8b4103920aca691c7e30fd230ac3f38c2d03b6304c3298d350fca30bc1e78e310d262e5c30b861107320e5c1c9838d049e05f45368d23275227f2691c1bf0fc61fa461587e7185a076c60986530a8a1f6416c80c90ede301448c81c90ff22d044318281003e07fa613c1db184e18dc1db4c278fc6308c3f686110c360f3c3f187e5185e1fa461581db18260fdc60a846700a61f9c6168653072e0e4c7188693172e0194033899114da384416b82d905a62d044fe8c05039200bc10f43f78d220e7c70241db8fce1f9430d861707ee005c0ed8bc9277610425e4c7e70fca18dc39d41db8fc61fa461581db182a12c43f28c2f0d2216b41fb80170fb2186c30b861107320e34691839d184e103c3288bc913220a0c38689030fea22e421d805300b629b4284817c97931f8c3f48c2b0fca30bc0ed8c150d220fdc00b83cf0c360e641cb80c30112022c5e48c1d0dfa1b3c71c4d2387ee005c30d86170812309e3f187e918561f9461781db182a1a441fb8017079e18241cc839707260e341c2800d00220f440d593311a96309c57180eb13f9076e1fb80170fd21f9c30d861703b6348c1d58411258a4efe31586769a471f8c3f48c2b0fce30b40ed8b410caa0b5c1fb80170fca30bc3ec861b0c2e0e641c98c230a8216a43b789130fea23146918693172e4f3c4c8801913fa04ac98880c709d60e749e84d238fc61f9c61687e91856076c5a08655079e38c43f6c62b0fd9076e1fb80170c36185c1cb839303b619449a24707802608720edc707079e38c433581db0fdb1f9c3f2873a83b70f3c38381f108560fdc00b83d90c2e137c1d5937b1c0a0e8c44c889b0fd61fb4429880307ee0f641e787e3001a004c1e680251a4636a460e807d03b51c1e1fb8017079e1f8c3f48c2b0fca30bc30d86170c221a4c9ec8b97279e264438384670822102402980670ca229b43a287e30fce30b429d83d1184d1d163f287e3185e0cac2d887e9185612e414181b50fce30b43ec83990e8938463f287e3185e0cac2d887e9185612e414181b50fce30b43ec83990a821d163b78913122a1fd43fb8833101a237c0b480b30c0204b40c48075271a2b8a383c7e30fd230ac3f28c2f0d262e5c9ec83f7002e1f9c61687d90c2e18441cc8393071a0e741d58c230a8216a438386510ede244c3fa88c509d6031c09589fd01964f32383c7e50fc630bc1d587e7075a1fa461583f7002e1a4c5cb839707261c1c10f43f7879e1f8c3f38c2d0fd230ac3f28c2f0c36185c1cb839307ee194432a8b411c223354208821f0d261a4431d8b97182a07241d587449c231f8c3f48c2b0fce30b41fb865500662d02383c1c90e890fde1e787e30fce30b43f48c2b0fca30bc30d86170c220e641c983f70d261a445cb8c1527b238449e2846700a60194033899114da06d414185b106561c1c40587f5106605a40b580c7277e15244fe93d527b7000c09353d98fc61fa461587e5185e1a4c5cb87e7185a185c1c982d705b20b4c9ee8b4113fa30149c8800f262138463f387e51c22334c9ddc62b0e7538463f187e7185a308c2a087e5185e1f643b789190ff2218c48a87f7101a1fa461583f70d2230543498b97079e186c3088397071a4f643838467049e0eb40df81ff0e8a07245a0470780a601944c881b527750fde1e787e30fce30b43f48c2b0fb2335471883f708024f6438389050fee24549ee8e11184615043b74e118fc61f9c61683cf19aa4f7471883f70802381470883d909be4f6c29d93e3878a4f861d393dfa576228a9eec2d705b22d0401d89fca7b70f3c66a8e3107ee10043f187e918564f6438389050fee24543f38c2d0fb21dba383c3cf0fc61fa461587d90c361844304870d0e0e12c425584b90d92305460e899108ce02e425053d985020a0c5a0803913214f5630d861707264c449e8c01108114f161e787e30fd230ac3f28c2f075630543488cd5080238c29dfc12d079e1f8c3f38c2d0fd230ac3f28c2f0fb2186c3088399071a031c0bc8a6d0ede4f040ab89150d261a443fb8b97182a2034233806513220a0c9ddc4b9016d0f3e31893bb0fc61f9c61687e90fca185c30886bd079e4efc2a085450a92308c60989fd0756142c06c873ca77f4f1406393bf0d1e1f8c3f38c2d0fd230ac3f28c2f0fb2186c1cc839727a229b40d885b106564f043d9837505ae0b64492892d168227f43fa87fb120620e4386816b096a12e40298c13132200ec06253d1a78a031c3f487e527761af435f93bf0d1e1f8c3f38c2d18561f649e8876f1226245448d87f50fee1fec4928905105a4f544fe81b30232005c9e7899127af0a0c25c870ca7ab1f943f18c2f0fb2035c06a8c23180a16a49e9c3250f654f4616c82d313fa035460253c58fd21f949dd86bd0d7e1f8c3088399071a4f149e6ca6d00ce05f29e2d3bf0d1e)) (q (ReplayFast.packedGroup 6 0x1fa43f3867d0fc61f643638b511506281416b86550cfd1b1e1c98397042a1f8c3ec85450ca6363c6d38cd303e6291436389e098731fa43f3867d0fc632a450c8b7318d21964613c01f19a52f26002800307260e1416487e70fc6001c30b86090a661d7a5d6c6910d2e2eea5aac99100d627f631587e70fca1fb406d873c90c31fa43f3861b0c2e0e5c1c982150812190c33a41cd8a122f22039c07313fa1f8c3f48c790fca31f40e6869310c22eb24c8c61b07320e5c1c9802b1322085242fc76f10fa249c48941cd96aa07c40e687e90fce18ac42f4b55839a2d543f64c15934a0e925aac9fd00e636440e687e70fca137c5aa8e05140e0a7c604c62b0e792d564fe8df300e636443f18afd18120a842848d3695fb0e4c1c6850905652a1e20083b4940f0ea44d2c89f038908263f487e70c86082433b486b9be60e4c1c28005000636a41648d4b05720702409c7fd1025218e1cb80730fc627f43f28c7d0fd231e41c6824f175a1a4c37f41cd80e627f40e68861871a0e5c12342f78032334a151c863101907364fe87e30fce31ec3f28c7d0fd231e45d686931c62194c32a8c5b03fe2d52039c9fd0fc61f9c63d87e518fa1fa463c807316aa19540e68bad03a21a4c3178e30839b0a8c03987e70fd2073417b885f8c7e19da17bc7e70fc631ec3f48c7900e62d5432a87e5071a0e146f882f710be18943cd87990e4e0c2c2c88e2890bf1f9c3f18c7b0fd231e40398b550caa0bdc6f882a3039a186c30486270d161a1c7108e330e4e38a495b8e0f093211b463942f79be2374c3f1838d070a38dc18682ff18710a8e03981918c72074a039c07300a606fc3f187e718f61f9463e87e918f21f640c88c5b096a194c1518bad0392072c95642a384fa1a4c19482370e1a4bd4436419180e6014c0df87e30fca31f43f48c790322005c01c89a5036a0a0c25c80b710161fd443682a3181207245d68693065208da151c7e3032200ec50380390546269212fc009018506460398053037e1f9c3f18c7b0fca31f430b839907260bdc4d28191150e01c42d8832b03923024169885f018e032412f485f83624cba0c8c61b072e0e64061807500e6014c0df89fd0fc61f9463e87e918f21f6430b861107260e340308bad04fa1a4c1948cb719aa08dc31c886b10de07543ff87f9056220f4495812b1a6e05e43d98a07021a04b42f88d4b0322066457e42f780e6027417b81c900d90bde3f181b500e6014c0df87e718f61f9463e861707320e4c604832505a60a8c503812b018e0a9443f87f7106a0bdc9d78a8685ef1f9c3f280d70e7d0a8e3f387e318f60b4c3f28c7d064a1fa463c8283036a06fc3ec861107320e342a4885f018e0324543817910c21fd443e892505460bdc5f1c37b111e218e3fb89150ed50bde3f187e518fa1f644318afd0286051461c8c7505ee168c3d748638fc60e4c1c2834f06962f8c0e081e527320b22430c7e70fc631ec16987d912261dbc32881fe90bf1f9c3f18c7b0a920b4c3f28c7d064a1fa463c84b9050606d40398053037e1f643048399070a0a9443e87f51016209c44680b3022a0dec03a80e7031a06ac57e407393fa0e5c1c6824b00e507fe30d8617072e0e4c019934480e71f8c3f38c7b0fd231e4039865318b619545aa81ff134a27f43f28c7d0c220e641c68bad0d26340c02c8639150e4bb40be41ff8c360e641cb8039018901ce60a8c2d0fc6309c604862f037e1f9c63d87e90c220e641c682b102fa2a1c0398b550cfa19dc31e82d70fc61f9463e838d0c220e640be8a87065616c40d886170726218c4d281ff002e006412fc12b140d07fe3f487e318f212e414087e518fa1f641cb838503fe217c43087f50fee2494406888f120a1ecc05a837b0e1601d412f826f25c9218e3f487e318f20a043f38c7b0fb2186c1cc8397018a005c01b81ff140e218c2a487f912321dba039c7e3184e302460a89fd0fca31f43f48c790c360e641cb81c904262eb40628073134930b631787e90fce190c1038676984f1f9c3f2829f182a18bc39e4c158c720e344fe87e30fd231e43f28c7d1c621a4c5d687e718f61f6430883991be21cf40e482b116aa05f416b8a870b620cac9d58a070a921dbc48987f50e4a24943d749fd8fce1f8c63d87e918f21f941c683850d8627f45cb86310d7a189434193330cee2d541868655276e30e2609c3a5180b227c0e149fd93fa2e5e3f387e50c621cf24fec0530fca1fa436182430d1e1f8c3f38393071a18c435e86830d0a1cec4fe8a8701b60aca5a0c833124e209a4fec7e30fca31f43ec86110c120e341c281b10b620cac3d9892d0ff620e40b4812d0622166c61c813918e9241e3fc89069323002c06146c785b24f02361c6c70c461b0a33fc549278101ce0aa82290d2601640398d028cfb19fc310867c9163333466583dd19a521963b783e912321d1648488b0879f0e5c1c980010439076e3fe88648383309c3f187e918561f9c61681db1826194c2a284b50fca30bc3ec861707320e4c0e0862b0e7a0f3c5cb827d0d260ca43868903120a1fd43fb8925122a1ecc3b785b105b229b44fe80db27510f3e0e0862b0fce1f943f481db0cea1cf4321867f184e0f3c3f1839707260e349c881c9002e093c3a289fd01b20aca3a2c0530fc61fa461587e7185a076c60986530a8a12d43ec82d90ede) (q (ReplayFast.packedGroup 6 0x351408a88270fea20cc4928a1b0f5e2a9c3bd816d0b3634ec702c56b194134de3f187e90c121bcc1c2839903562c9406387e7195203f450c82d90a9206cc3f28cab0fb207342238e05193603ac6858115104e20a43fa87f71a6e223c553816d00ce018c69d8bbb1362061c13d837a9c0b1f8c3f48609070a0e640d58b25018e1f9c65480fd14320b642a487d90c2e36a429984cf09f61dac9e58c929b531fa43f1861b07320e5c1e9800707a232240618c691362006c03d8cbe8de7031c3f187e70fd232a407e8a1905b215240d980530fca32ac3ec861b0c2e18241cc83970726039c00780030012004408a80c3104e20a44d887f50fee20cc45c888f11be286c553816d271a2c9465a86010b9e17642ea8ca11912326c24d84a10836041c2098073038210dc1a5839d06f6102413b8c6918722ffc36382150de618bc33a4cb58fc61fa430d83970732030c4d886170c1212b425b84b3191231a4039849b088e102207ec7e30fce32d407e80ff0ebd22163fe88849b43096c6d548819266220265ac39707260e341c2933100a61fa43f187e519561f9c654861707320e4c09380c7005e00c463d802900022dcc33e80d7164a26c416b8cb51a8e348413f818d03024bf46b8816d154d36462cc877b0f5d352e34787b29a6f1f6430d86111066249450d87b300a61a3c2334d238a22326a682c2d90ed6046463cc91b18eb23944164c6b98d631d41ee92a51b4d31d66d08dc104ae384a635cdbb1c0e095c6cf4c678cae319a631ce0f1c4211b47194a1b865605aa458c7e70fca18c49d887e70fc6186c30b84090cfe1b1c50d8c6a8d8f1b1c4588df907c2380a50dc67f18f20e5c1c98a1b0fc6185c30d840918c613ec33f80d7184f37c4502c7271c510f6e3f38c7481af1fa43f180d70ca60f6a06bc7e90fc6035c63449a38c2e186c20487e3140a341461c8c2713460bdc5a84d05872e0e4c9b242f78caa0bda66ac6310d7d334e30080b3192a2382665cc5b11b532de414891711bd32563fc880e98f7185c304839907260e1407b9311000206aa63cc7e709be31d63f286310e7531ce41e819498b724cc41e4b75806203dc9884b558c660ee2424c119168205aa3f5c7eb1092070a298c5310fce1f8c325875c8fdb1f9c3f287ec93230e3412345318fce1f8c1c983850592192c298875a8d8f22c41f186c68cff185c30d84090fd21f9c3f2862b0cfa4ecc43045ff8fd21f943f18b7516aa32aa1fbd3c703890f6e32c8b72839b01cc3f1861b0c2e0e5c1c981cd07b617fc4c88c5b082203541fb867f0026087461c86911c62381466a8da903f20f8c5a8467f87b60fdc06a8c5b039a17fc4c88073072e0e4c639867f0562087a1fbc63107ed31ce0e685ff18b60f6c06a899100e60e5c1c98b970cfe286e10f821d03d64ed4978467f8c36185c20887e3187219fc3488c271c62035e32a8b5081ab1f9c3f280d701aa1cfa502c61b0c2e10443f487e70fc6286450d8c271409319e00e8cd298b727f41ed49918fca1f8c30d861707320e5c1c98991001a00440619311136a28744fe8c098fca1f8c3f38cad0fd232ac30d8617082231b4329801b19a526463f287e30fce32b43f48cab0c36185c20489fd184e31b22ffc7e70fc60e4c1c28005000617fc31092ca90d714cc3ad45ff87b60fde3f387e50e7a036c39d43db839a01cc3f487e70fca1f8c1fb8cab195a2aa425881b10b5e17fc0038003000226445bb82d70caa0f6c315886a87b71f943f18609070a0e640d58b270fce32b43ec861b0c2e101c6908e031c1e351c636818f07b62f26300876f26b2237a435c9910bfe2a0c3f287e30fd20fdc65580730fce0e5c1c6867d0cee00b4312806b0d7a093c4358b558d2a2ef24c8c5ff1506000400380050fca1f8c1fb8aa90fd232ac03987e70c3618241cb8393070a085c4c880330c5619d45aa89b50c7a016c13784a11a0a2eb660186cf19192a0e158863901ba00bc0e945ff87ee07343f387e50bfe1fb615887398c721cf22ffc0730e7201ac4d985fe8e731f943f187e7195a1fa4655861b0c2e0e641cb899101862ddc0068089011619542048c030dfa323433e86cf1c6517fe3f287e30fd232ac30d8399072e0e34062824f136a2ef402e86951a050fde0e680730fd21f9c3f1861b0c2e0e641cb8393071a0e142ff80df01c61ce41588bad26620854008800901fe03f420480c303821fb40358a83136632a463583f719292eb60398397071a00a403589b310d6093c5ba49b38fd21f941cb838d048a1b0a2ffc1cd00e61f9c3f186170c1213ec2ff80dd1366001c0018533255a18843ad4b758fd21f8c5d649b38e721f9c3f2861b07320e5c1c9838d070a4cc4008800901fe03f406181c11812185c30d84090fce1f8c1c99335150631ac5ba89b3003a22c2541c6170c3610243f487e3059e2a0c4588c2716e600744d84a838fd21f8c3ec8c6916a22a0c63386910caa14ec9e04739872e0e4c1c68385000a003c99845ff89f6073403987e70fc6185c30482b10e7203645e485ff0026003c0058533261d309e32988b11c061b1e1ef8e0e8cff1fa43f386170c36102433e87e318d6286c5ba801f116117fe3f487e70c36185c1cb8393042a19fc2ff84108cff0e4c1cb82150fd21f9c3f1867d18721a4433f8c6b14362dd432b8c268cff0e4c1cb82151872) (ReplayFast.packedGroup 6 0x14ec2a28c9b18d232d407d8101164a07041a5837b032e01d406089b118e6029265ac39707260e341c28031266131ce3f487e30c2e0e4c1b6827f01422dcc0cb803b164a03ec98840a58fc61fa43f38ca918d61514634853b193617cc413885f14320b4c446883f0fca32ac19581b100c21f6467380fb02022c940e0834b06f6065c13f80a516e600ec65e4c6b8fc61fa43f38ca905a6244c4fec7d90ed5223e01a803701ad217e16981b10a92032408a484983662122414c7e50fc61fa465585b10b522a9c06d8c928ff31f9c9dc46f38fce1f94961466b86f6045c44782a3922e20a20a1c88f06f503f624a86fc81271fa43f18397070a01d412a826717fd01863f187e900c2024c004800b0112022c5ff86fd01fa4a9c69e40fd8fc61fa403080fd1432024c0438b25001600241c983852559024e3f187e70fd232a430d8399072e0e140618005005a00ac06b867d1a42369c1338dd304aa2ffa030c7e30fd21f9c1cb838513620a8c0308017000200140198c69096e024c328814317fe09bc31e862b0ce9050e3f187e90fce32a407e8a1905b215240d980530fb209dc3fc80b681271f8c3f489b100c2182400083850732000c0d58b25000a0e5c1338bff00f2024c68792e70c8a3492049c7e90fc601840028397070a00044d882a3006631a425b826717fe001c30d9361012619ac63540938fd21f8c30d93610df9018615187e30fd226c407e8a190c360e5c1c9832500c231a400d84b70126050c379821d0d8e07940f593610cd51bce3f487e70fc60e5c1c9863d0cea188c3178cf90df1050e65f8ccd0fd21f8c30d86090942335c23b8c8881271fa43f383970726002c1e782150c5e18fc33a40618546050c3f187e9136201843f38ca901fa286416c854903661f64308839907260e340ff86510de601d400589fd191212b465a8bff01262c942ec885f06da09ec5dd9391181603243b78aa7122205e43ff812d18e5217e3f187e901fa28640d9805310bd32d63f187e901fa28640d9805304ee217e42f80b293fb1bcc03a82a303fe19443f187e901fa28644d881430fce32a416c85490366014c3ec8095012e2c945ff834f04ee217c05980af0bea04340cb883d0ffe24443b7485f8fc61f9c3f48ca905b215243ec87f9a6b62032379c7e30fd203f450c89b105460c9430b861b081207fc3328397070a32d4335935326c119ae15187e30fd226c43f38ca901fa28642a481b300a61f9465587d919120ca45ff86fd00fa09dc6928d19016611d4236880f1a3a1fe422388e100e616b43004329872e0e149a943258fd21f8c3f3860907320e5c1c983850022003400981ab043a085459286410c5e36a433a8c9b079a03ac644807b1a150a8e3f187e9136203f450c81b300a62dcc00c827f054630e419287f7101a02dc05784ad00ea32241e68cb4864b00643f187e70fd232a416c854903661f6430d86171052245408b80e705ea063420742f58fd21f8c3048399070a0f340068c89197e06ac03d8b2485471f8c3f489b116e609fc07e8a1900321f9c65482d90a9206cc02987d90002001c01e82f5054602da17ac7e30fd21f9c30d86170c1212cc25680731912126c2508447080e18f49df41438fc61fa44d880610fce32a407e8a1905b215240d987d90c36185c30482f5028612cc25684b700e6322463483cd064a2dcc00c8119198620b400087fb0936246c223818d080d0c961e687e50fce185c01981ff26f619ac39d42f580c21f8c3f480fd14320e5c1c2827704fe09ec5ff8b73177607941928cc30002099a0c6c6510ed9050e3f187e9136201843f38ca901fa286416c854900a60e5c1c98d3b002e006c00c8c6916e607fc32886f3042a0c945dd8069071a18441cc81790fca1f8c3f48cab065206fc3f38ca901fa286416c85490366014c3ec876f122624540c68d2f0fea1fdc592886d111e050c119837b05ea313a192c01707260e5c3f187e900322dcc3798215037e006c63481ff0ca21f9c65482d90a921f6419293911816217c15246f38fd21f8c3048399070a002c00781e51a1206ac5ff807916490c963f287e30fd232ac308839907260e341958325063e2a9c6058c4f02f24e440a1800b03ca2c94684807917fd01863f187e70fd232a407e8a1905b2152402987e519560e4c1c680c70de60dc4195832506522a9c6058bbb02da036c9a7806100e626c42598d3b002e006c00c8c6916e607fc9c881c926a219ac00988608de7031c3f187e70fd232a407e8a1905b2152402987e519561f641cc86f30bf616c42d68aa700e605b40338063177626c413d89fd271a2c940c6876f0ca234ec00d801918d207fc5b94d3b8366046405b8d379052245c406418d8366245448d87f70ff62034447882d01660dec0c6811493fb0034000800b13fa34ea379c7e30fce1fa465480fd14320b642a487d90de634dc0068001001634ec328876f018e1f8c3f387e9195203f450c82d90a9206cc02987e5195618241cc8393070a244c48d87f50ff620cc4168a1b022a2a9c0b681a7164a4ab607482c9038134ee30d8617072e0e4c10e840f187134de37987e30fd203f450c86170c120e641c281ab164a34dc69d80eb193636a429992a58c3618440e692bf0c62384631b845c9a77031c3f187e70fd232a407e8a1905b215240d980530fca32ac3ec86110c12)))) (q (q (ReplayFast.packedGroup 6 0x152430d839900c203144d887e519560cac2d881b10fb2185c065810102ce1fd441a882712261fdc08c876f118e006c32884eb18d20e7420845738fc61fa41cb8385071a0e4c04980e72662286430d839900c203144d880a3061e32842c786170c1215cc3ff801916e607fc19286650a6621ac64d80eb16491ffe3f187e90c360e5c1cc8061018a26c404980e70c2e32f417a805b26f6218a2b9c7e30fd20e5c1c2838d0726039c9988a190c360e6403080c51362185c3048c691872006c1928cd10a66348c666430f8fd21f8c18785c91936024c07386170c12172c64483850732173c59281ab091614cc26787e5195616c4051812d082617d403a808f136202645ff827710fa1ffc46885730ef6157c0aa8151071a0c3243ec09301ce1f943f187e919560cac2d881b1072e0e4c1c68385101220c405a8167002e04349988a18861f1f943f187e919560c3c627878710f90c3e187888e90d718240738385073206ac3f387e30c2e0034435488f871a0e14186488d87260e1432682c890fb028c09684130fca1f8c3f48cab065616c43ec857111a21ffc49187ae861f157c3f287e3061d02960938a188147024c07387e90fca1f8c3048399070a069c59280a3194204cc0528d7d061f1a2c3cc40a58fca1f8c3f48cab071a0e143bd8787061e313a051c09301ce1f943f187e919560cac2d881b100c21f6430d86170c220e641c980a510fa286409380c702ce20e40e687fb125a028c3d9487d8fc61fa43f38ca90a9202943f28cab065616c40d8886d1926032c0b388351ab61fdc39388c709d121b63f187e9070a182404980e70732069c59287e519561f9c65487d90c22152416c80eb193613542cc877b065616c43d785ff9b0e2492119c63108cd04be317811b8c7e189a052c7e30fd20e14304809301ce0e640d3812f1649028e3478467065616c43ec86110c1218dc3798d9081271f943f187e919560cac2d887d901461fd44928d4b014a028c3fa883300c21fa43f1861b0c22119c0498ce70006040408d8c93075631a2049c2330fc61fa4030838d072e024c1278bbb045e08c46c142338fc61fa405187f5124a1f94655832b0b621f643d940a5812601843f487e3072e0e3403980a5049e2eec2ff805f1a05029604980611365024e05187f5124a1f943f187e919560cac2d887d91a96024c05280a30fea23143f287e30fd232ac2d880610fce32a430d86170c220e641c9823308ce0e741d58c930a8213ac06380cb27b62862119c093014a01cc11980a500c2000c67342338fd21f8c02d802d1361024e05187f5124a1f943f187e919560cac2d880610fce1f6430d861101261ecc347885f08ce01cc2ff873f039208ca42fc63b076d063623185ff00e5024e3f187e9031a031c1198093181603249d58a18846702943f487e30fce32a406b867d0006351a049c0a5037e028c3fa886d0fc61fa40e48205177600043f287e30fd232ac19580610c360e641cb80c11362016413d8ced0466024c66f418d814a186c1cb839900c21f8c3f487e5195616c40d880a30fea20cc50d87e719520cac43e81bf05a6302c0c689b1086f0004060418d8fd21f8c04e8059031a2eea169c2d3054906360e4803d01b24eaa052c7e90fc6028c3fa81011926186c1cb839900c203144d8892510661f94655832b0b621f6430b83930f661a3c0c680c7025628640648c0b086e029420883ab00e6016c2ff8cbd039200645b944378fc61fa41cc83930c2e031c0958a190192302c30d839700c203144d88c691872046c0e48059177506363f187e90c360e5c1cc8061018a26c43f28cab0b6206c43088a1b00b6218c23383ab18d214243f187e90c360e5c1cc8061018a26c430b83930256330c00d8a1882031f8c3f4861b072e0e6403080c51362249446288330fca32ac19585b103621f9c65487d90c2215043d9868f0202286c275805b073a119c43141018fd21f8c30b83990726031c065810082371f8c3f4861b072e0e6403080c513621f94655832b0b6206c430b839302d632f4063801b020304ac50c40a58fc61fa430d83970732018406289b101461fd445c88330fca32ac19585b10362184430480a5073a0eac039805b096605a421b812d2566104c683859b1c09029631787e30fd2186c1cb839900c203144d880a30fea24943f28cab0b621f9c3ec86170c2210243208677014a016402d8bbb10c607242338c0b0d1e4f4a052c01119cd028e3f287e30fd232ac19581b100c21f9c65487d90c36185c1cc8397104e244c0528c0b014628642a482d9022e045400b80cb018a324c4d8801900362dcc6348101037e07245dd805902360634208411b84f60e741d5807309664d22080c7d9072e0e4c0c6821e81471f8c3f480a51816244c3f38ca90c2e0e641cb8393071a0e14051812726620364649854102020b5c0178b7282031f8c3f387e913fa32a2051c91300c21f8c3f387e919521f6430d8399072e03fc64d853b014626c4062888f006a2dcc053c2d70ed9028e3f187e70fd232a407f8c9b0a76237441f87e5195616c40d880610fb204041b582cf03824eac07c811b164a17543008197014e028c65e41018fc61fa407f8c9b12261f8c3f387e9195214ec4fe40a5911a20fc41387e50fc61fa4655832b036201843f38ca90fb2186c1cc839705a6217c50c8c6b0be6) (q (ReplayFast.packedGroup 6 0x32b403083990c36185c1cb823318da07fc2078b77001a0bdc06189b484671f8c3f2816527562874169839d0fce32b416c80610fb20e6430d83970ca608cc69a801b021a26d412f8d4685a71f943f183990c36185c1cb8411181231b44da86c7001a030a119c4b50ca6151443241cd9c1e38a46a38511193905960b287e50fc60e6430d839707261bcc0e68013001a001c10a80c3136a1fdc31582d2839b07343f287e30fce32b4030861b0c2e0e4c1c282330c6e18ac2038c6d0d8e194c0028d471b4e37c416482b9185d08ce0e687e30fce185c30492bf0a661d7c446875a839b05943f287e30de61f9c1cc861b072e00240018011018626d43fd862b276219fa0b2c7e70fca0594119873b02ca08cc0e687e50fc61f9c65683990c3618441cb84fb0a12119c354873d0c4e036432587ed0012000c060867f13451fb63f387e30c2e18242ffc533111a1d7a0b2c1cd072e0e340b2844d0fda091a0d1c62b0235059603087e30fca073403289b509720a0c0338aa900a6031c3f38cad0fb20e6430483850ffa059409681a30ca218ac404880f191a1ffc5938c7b0356287407385fe901f1fa43f3861b0c12127c24d863d079a19d2404c3990c2e0e4c000800d001204a499c867e8fff06d403d85d9016620244078933121220f441b819506d2058a0d1c7e50fc61f9c65680610732186c304839707260e143fb87fb000a000c0008217093606ac5bb8c8d164e195403d8d2082cb05940d147fd8fce1f9430d861104860ac422e85090e7d05963f287e30ffa329c06383990c120e143288165164e06a400481a68ffb184430492a50b2d059603084b9050606d43f287e30fb2186c30485a5026605946b4883910662394493890b10161c2c05986c908e601d424f8c8c83471f943f187e7195a01841cc861b0c120e5c1c983850fee1fec00280030002085c24d8b77191a195469081a300f62c9a3fdc0610fca1f8c30d8617072e0e4c10f840f16ee319c63647f78fca1f8c3f38cad00c20e6430b83970726004c0088007042e04a45bb82f714391fd61168d8e8de718e4976430f8b62286c18787b28ccb18dc37945ff83660b642a4811518f21dba192c5b106561ecc0b3830f925a0bd6472883885a71fa43f386410ced024e0498aa514fa04fc51e409381262bcc0998c4a849f35e43828d7084670e5c1c686390c62093a0c6c637046504061d58466814f029c0808301060636d2080cddf05fa37da06ac7fd108d029e6ab8d7d05fe356a052d2f70e19028e03087e70fc6314c32a8b46812704e40988b2080bf024c4b1805f1311024e02d805d149d01863f187e70fd232a41c680610c220e640498aa702fa031c06a8a190366028c00b87d90a923412051c0a300c21f8c3f48093154e0e34308839902fa1f943f3861b01aa029439f850908ce029c45840a58fc61fa40498aa7071a0184308839902fa035405280a78fc61fa450c861b072e0e6403080c513620c940088b731872006417a40a58fd21f8c1c680610c220e640498aa702fa036c64988290fce32a406a8a1905b2152405180c70fb2186c30b88b108ce0e7431b84eb076e231420787f50ca2244c3b740a38fc61fa41cc80610c220e340498aa7039a05f2049c0610fc61fa430d8399072e0e4c1c683850126039c05280c5266226c450c80a300e6016c65e810d039a338a051c61b00c2028c30884630d1e1f8c3f387e919520e5c1c2838d0726024c07380a52662286416c85490fca32ac19585b10fb20b4a052c0a30fca1f8c3f48cab065616c403087e719521f6430d8611002e029464981011432152416c80a710c60c3c23140a783621f943f187e9195616c41958017014a324c053818d02d201841cb838d00be2eec12587e30fd21f9465585b10656005c0528c93020228643f38ca90a920b643ec830f8d1e0b4e2ff87b2831b20cc3fa89130fc61fa400b80a51926040450c87e71952152416c89fc81af06c406b4101814e028c04980e70fca1f8c3f48cab065616c40d880610fce32a43ec861b0c2e18441cc839707260e3409380d9018e302c0b3883510721fdc3fd887f125a0b4c3d981bf0d1e093c0c640a78146024c07387e90fc6185c308860907320e4c1c2812d034e2c940998ca10b2e21b450c92a5024d0296051809301ce1f943f187e919560cac2d887e719521f6430b86110c120e641c983850a82029c09681a7164a04cc650859b0b2e1dec26787af12521fdc46384e9018e032c05240a78fc61f9c3f48ca90a821f9465580a30126039c19585b10362018430d86170c220e641c985731432049c0638167106a1fdc46384eb073a117c0e640a38126039c3f287e30fd232ac19585b10fce32a430b83990726028c0968101002e0c3c64985731432029c09345738a8206c416c80cb01af04645a08166814f1f8c3f387e919520c3c64985410fca32ac08080a3025a0cac2d881b102aa1f64063816701be20cc01780310fea2dcc06b8913014d0c3e08080a30fd21f8c1878ca10b1e04b404987e519560cac2d881b100c21f6430d86170c2215cc28580c7039a059c23388390d1e1fec49687b28ae7039c3f487e30c2e18241cc8393070a000400381ab0a662c9464d80eb1432142409341018fd21f8c051812d020215cc64941018fc61f9c3f48ca9072e0e141c683930126039c9988a1905b2) (ReplayFast.packedGroup 6 0x366a5e9c47308ee38325e5c46f1c492dc63f387e300c2329432a8b70978b1fa43f28061193e1e046224bbf878e1b5c5dec8fd114d15b62b687c711aa239449d49638fd21f8c4b148fd921e23f25d6c85511352ea6348807296fb1c943918dec96bb37dc5a3c7271c5d22663f487e711311b666fb82b91aa117fe48788fd0db10f3e69487251a2d07061e785ff1a2a193432587e30c4a1f943cc8397070a0e4c1c68d992566164c6e4861b0c1237043228269038237622ffc3850c961f8c31287e5079e1e6c3cc87e70c2e18241c6830b0b2616445a380090bfd2d1e0288d1c966b014471043cf879e0e5c1c28393071a377c39293209657195432b8bdc91332fec59a865917b50f3e325864d071a0e14186864516ba1fa43f1861b0c120e5c1348bbf11320f3c44680091a1e128468b825705fe2f5c5e886cb17990f3e5ae864516fa0e341c2830d072e09a45df88990c7e28143f487e70fc6186c3048b4717522f5c5e98bd10caa1b2c5958bcd079e12825d4c6250c421fa43f28a8705fe2ea43c08bfd17f21b2c3828beb1be6106c35e4ba98c4a18843f487e70fca1f8c30d861700c230043828653175a37ca5a3c7e30fce1d7c5ae864516fa0e341c2830d072e09a45df88990c7e28143f487e50c2e182412b8d0f1b3a0bfc5d486cd189a1dfc622858f001214ca502c7e50fc637c43b782ff17ae2f543bf8bcf0b1e281244ccbbf1a5236b45a38e151bee18fc5e58bbd0c7e38dc3f487e70fc61d7c2868899178a0ae40048d509133189431087e90fca1b2c38283c71c7a228c35e8445123e10ac704889913f92f2e71b86250c421fa43f387e50fc6186c30b806118021c143298e3d175b2eb45ef4bbfa72e38fa5dec00911192df63268b7c975b2ef435e4b7d8c8a2df41cb838504d219441c683110fd21f9c1c980a7175a2f4c5e886550ca62cac5e5803304392eb63228bad272e095c3928d9c975319443f387e30c36185c0308c5317521c1432993a718662ef62228406977726cc3f487e3187a1b3461f4bad809a35f25bec63f16f91fbe3f788fc9753018404486250c421fa43f286bd00e61a449d34b7d809a35c25aecb5d1a2a19143268dd91b92186c304839707260e341c28d9904d2192c6e081c1893211b40048d430fd20e5c1c9838d070a4c8444682b9038230645e04b5d80a2347432686451c4a0e5c1c282691b4a095c0048d451c4e0e341c2830d1bd6223417f82b9177d2d6e30d86090932318c6f882ff17992d2e5ad8b5d0ca62d2a5a3ce3f04ae36b25a0c7e90fce2fa45f3865317b12a9e96d81e0954b14341e34a878f161e1c0444a7d8c420ed2527c77d1891286e5be86cb16f527f61ee83a493671b443678060936335e41818e3e934701ec03e8ac8931301cc3f487e518de1b2c5d4869318e1258e5ec8c610d9a3172492c1b101960b5408c49158e66189a462c7e10502195c38648b1851e0302433c867044d04a60178128881b133414b80c28817102c30a840c911f0cfc3e0487f898616d430f470b8fc21c2a43ec1bb01f606aa436c4cb018121ae13c870882fb06e40be48658212000c172812a90c70cac3d848478c5a2a1a41ec633076920e6301860708c520ce2a685e5097a187a416c6810e0120a63008ccb032d20460d8831d0272059a407c53d01d60452404c1b500b616bc0b547ff83620c9c02c816a8ffb0b642a487fb8c0232dc08a47f78aa2049a3b7ce3304ae369a33fc85d03bd10de60283a68653091422f86c285ef192c95b41cd8c7a19da0b2c44700d50586472881081131f943f187e7195a01843ec8165039a19449d58a1d03660b642a4876f122a245c406890502c2014c04482f7136a0a0c25c870b016e1b2400d801918da2ddc21b8c8d065219fa21bc61b0c120f3425042f78fd21f9c1cc861b072e030c016802b0cf902260b080530fca1f8c3f38cad02ca4eac50e82d9039a19443ec85490ede245448b8905101a06cc0308075031e26d4044808b1806323413c84ab0d9e1c2a0c7c283097202ca0b0c7e50fc61f9c65681652756287416c81cd0ca21f642a4876f122a245c40681b300c20e6430b861107260e340be8aa905ee26d414184b9086e058403a800d001602cc05a805900b6006c00c8bbd18fa31b45bb939126f61cfa0b0c0610fc61f9417b89b505061f643f38cad02ca4eac50e82d9039a19442a4876f122a245c48284b90e161b2430d8609072e0e140b0818f0022003c250826f175919fe3678c02831f063c04f8d09021a342a0c7cce3021a339a0b0c7e30fca0bdc4da843700c212e41c681650c220e640be8aa90fce32b49d58a1d05b2073432887d90a921dbc48d88e5105a245448b88df036618241c28cbf197a330c08b816101ce18040d5818f164d10de03082830fb21f943f187e7195a05949d58a1d05b2073432885490ede245448b890509721c2c364880d03660e6430d8609072e0e1400b8007000a000c00080b5035612841378b27191a021460142f78732186c1cb843701890b4e3f187e70eb5097e3f387e30c7e1d6a119c5a1260107360b283990fca1f8c3f38cad00c218241c98385275628741198005000600040d58b27039a31b43298d4701d20b2461741cd8466000c00387e50fc61f9c65680610c36185c3048407006619945bb85330caa0732119c7e30fca05949d58a1d0fce))) (q (ReplayFast.packedGroup 6 0x1a0437b4da98d0a10926d3c92d0f6536860da88df11ba325415180b506ea04626cec5b30b35366e19d824a9b23154c2a583d69b0f164426d4d6d8bd612626b4cd3126dd358e26f84d89ab718f431343a18ca60e826a8c59109b9340619a8285073533fe6808cff0735352e6b68d6b0735351e23e92ef0e15351639b879e8e4318ec3908295076a34f626293749a6b155c0934d2f85221c72691cfd907be3952381c7030cb534661ef8e829a2f4d1c3e44d0985c60872390c63b0e420a5414881d09a0f0844682c2a9032122c626388b09a07004c0068fc299f310049a14ced89be136a673c4db09b214642bb4ce38c6e4ad22bbc5770b06187a66fc637076933469608cb4999b13dc26c4c5f82da27240a680df01c60c1c18481b718bd332e25f871c99871a1c98a4cbf8e0a196a65ec14d037205c430f4cb785b2221a65ac1f30385207640e80f4995b18b43134ca987c20f12653c3e31cf9329611c81d0990b0c1c6424ca18d0e1e843cf87d30f720e6a64fc2a90406064264dc63b03a9322626380c2990b0c241cd4c7d8aba038263dcd310f5d31e622b83b898e708b46344c6d853e1d02635c3df078931a60fd81c298cf09e40a14c6184a21c0c37d4c5f85ca0e6a629c6870c8e4bc2627c32f0495312e3d187030d312cae31d83b8939305b40a849338e12249e48388de924b142431b83b8924306c49ab491f83624c8a48bc1b12725243e1a4938a8ffb06cc3fe430f83620c3a484c7dd278123de3648b2a8ae716ac2b9432583620c92475c9c926e123960e0936091b306c497e48d583824b5a3b1c8950ec5225e2a1892490d71f84435412985d204a2407c1b3101d218e3ee88628edb1f7c3b647698fbe1da20b4c1b102d1059e0d8816682c706c40b1416b836205aa3e3c7db0f8d1f263ed87c88f8b1f6c3e240af836a02ba058c1b501611dae3ef876a8f5b1f743d640b7836a02da059c1b501651c363f0870c823306cc08c41138366044a08ac1b3022904460d98110822f06cc08b47af8fba1eba3d9c7dd0f651eae3ee87aa8f631f743d847098fc21c22439c89710e520ee44b883a9113239446a484591ca2112411c889104520664448818900f2224403482191b2208240bc8d9102d201646c88049187242446148bb921222ea43bc90910ed21be484886e919b245c46648c7922e231a441c9171105234e49388d29173249c45c48d192662342474c90f11ed239e49088ea9007248440148e1923e23a2300c8e70c01237e470860091bb237c30048db91ba1802449c8db0c010dee449837a912322441bd4c3f8fd207043f186f68adb1f742e6877f0b4615b20c9c1af032506560d78194816b06d405a4197835e065a3f6c68b0fd9231625a88c490fb17a443e488f8fca223a458c1bd116121b60de886c8fef06ec3fb418f836a063a408c5a5102130f63f093d69873154c9bd4c3385c64e4260cc4c326f1302e4d992e8818b06f406240c3837a030a0bcc1b902f103060de80c082ef06e40bb417b837205ea44ac1c1258d06ae0db81aa834f06dc0d3471f8fd21c7a38ec7e90e391c6e3f4871a8e331fa438c412b837604aa092c1bb0249049e0dd8126834b06dc0d241a9836e06a23ebc7e30fad1f063f287c0881b06f420647f983821fe2445c33b269d221e1bd860126ba2252182c37b060a221c4454c0991160dea251c37b112e225224ec0b900d909c62518607093909ae135838104e1300621683a490c3137c1d34209985a07043f487e70cee08244304875926621d25eec8a510950b4e0e082d297a71f9c3f180611916194c6304b2b965611b468e4bcb87ba2f069f083c2940b1f943f1879a93630f8433f488d8382189a3f6c7e50fc62f4a3b1c1c10fce1f8c30b860907260e1416485330ec51b66315862687330ad42868aa68383192c32687ed038201d4312861b0c120e5c1c6838504ce281418689b10ca22f2c322888d09422f5436c8b2b17b20e6236cc7e50fc62f345f68beb17821e0436c8dac97972f2c5ee4bfb83921cf25fccdc11ba60f746dd4bdd8c9a2f74502864b136128163f6862525b126c60e086450c12186c03a84a10fda18944d8838d070a0c340e0864517aa182430d807509420e5c13380a7179a18fc50249b197b22fe21ccc3991c2a11dc71f439998020e341c28311073201d49c68bfb13620c0c23b8d629803370423b8dd897f72f541cb838500ea099c0408ac497bb192c1cb8385038201d4133864517aa22643288bdc96971fa45a58bfb0cb2195462e4bfb8fd21f9c642865718bd2fe631f81c1009638825f4c1f903bd2f763f6861b0c2e19942034bd98b1e10a25adc7e50fc616343cc47ed8c961fb2598c7e90fce2cc45f4865517cd2cde0308c8b0caa2d823f6c64d0fd9281670784771c651fb60e080750c4a1f943f1861b0c120e5c1c286450c7e1fb4250826f17aa28143cd8bd916562cdc5a08c26940b07043228bd500ea0e141cb826f0fda18fc1c6830d17ba2cdc5e588991c6e374c5028b5a97bb0e341c2830d038219145ea8075072e09bc304861b0942189430880a70b322f342148b2a91331f9c44c4b4b8fd21f9c5a54bd98c4a1f943f1838d070a0c341858bd38b261e625e5c3970726000c10e4b378c36185c001840e96572f4c5e58e12913322645958b370ca62cb25eacbd504aa09746ec4bd59b42) (q (ReplayFast.packedGroup 6 0x38340198e230d8e19440e087e90fce1f8c30d86170c12203424c8e250e0a3174207875b0a1a0efc45388fd26d6095c0028da4901b20343438deb25b21c9c70e4c0b84d2002c1364bfd8dfa38fa5fcc2b50ff12f5e3938df48e0f19443838b4a892b07043f487e30d0e125437b4bd586a61f1a24ac1c10fd21f8c1cb8385092a1a1c13386f896ff00cc1cb8393071a0e1471e8d95045a377a3b1cc7b11b51b1e5bf86c68dff1bfc3b18d83045e33aa3b1c22d046233c2363c65103821f9c3f186170c121d743ad81070a661d8c33280050d8d2f4e4b18e2297a319945ae4bcd92761f1a5dac9310f8d2dfe5bf8b9785ee38743938dea96ff0e5c1c9838d070a014417b8dcf0e4e4c82383c3970726001c3834b4583260354300496380a2375a46ac1c9048d00ce95688d500662dfc710403380661a044b1425383ea0772019c03304de094a47bc20503a1094e02888d504a60f645fc883d08b223da46ac25307b207043f487e70c5219d2129c8d5168a18cc3f481c10fce19d420086770066094c5cb8c3303c61fe25a2c8d516fe19947148b450d061c8c71b4b4591aa070498a4a8790c21cea46acb7f11aa374c9568b3491ab00cc12881c10fd21f9c3f2861b0c2e0e5c1c286290cee19d40f88a870412102413482130d022d149d186bf08d210ac1148bb5182635fc46a8d88976b08246fc88d51b3d2a1e3f387e9038218a433b8033150e078c9dc4b7f8ca24ab401981c10fce1f943f1861b0c2e18241cb838d070a18c43fc875b0e76258c340868304d2078c1868b7f0146389c6fb87271c5e0bdc332840709324e945a54b7f8c22182426a859496e3373c3938db496df4b744784b4583821fa43f18e0484a71fa43f282530d85028e5a280a2950f00cc0e087e90fc60e5c1c2826904ce1a0424a86f68147028c5438b70968b1fa43f387e516de2a1c3bf8c4d18a219545a24b6f8fca2f145bf865516de1e045a14b7f8fce1f946518781188d2d1e21583a4968338cc1ee8e12940b07043f487e3072e0e14134826709221bda3f6c38d070a28143f6830a966f07043f487e309121bda137c397070a0034009826e806718c40194b3183ea077a019d2a700652bf63938de2951f09740ee49a98d062402019c0330d06258e0e089018c62189a019c03317a6389a3d4cd3111b50fde6fb82f7168d00ce01982f716f90f6e3658bfc86532f343f487e317ae1b2c5e8425f92624bfa12cc27910d62404485890d1262128c47187a90f9107fe1e2850d04bd00ce7078033255a4ae2019c1ff0c521fa40e087e70cea4ab43f28397071a0fdc1948401006630b412286c318720f6a019c3f700660964547825711ef0114678425991ee07fc314803304b20e5c1c9838d070a23544d448f7976a00ca3ecc25b04ae343a194c7e70fd2070431486770cea186c30b840904260ca21fbc7e70fd207040ff86290cee07c433a92ad11ee258c109800115fa4b9c0ee87d910a6362496083f695fb23dc0198a8f872e0e4c1c68385135301446cc49638fd21f9430d8617072e0e4c204821508b2090c36148f783fe18a4616820908b20ee457e8b9680674ab46e4803304b6095c68e800b1b4922e61e1876f900e22b2019c38d255a07fc3b783970066091470687e90c521f943ec8da50412116435e8683101b389c3928dea8fb31f9c3f481c10cee0e5c1c981d711aa085400088f680674ab40ff876f1b1a37243f387e9038218a433b86750c36383c30484990fca185c3618789045633f422c803308111e263f487e316fd1dbe6e487e70fd2070431486770cea1f9430d8617042610243c486c308b21dba3c4c2430edd094e1d583da83ff4ab41298dc903fe1dbe0218cfc8b5b4b3c1e241ff9c1e4ab43c482531c4a37247068e210c66186c30484990c2e11641da840f0002347447b825b03fd094e12987891c1e37d495f87251c7d094e129825988da2ed2129c7890c6607049928b310c36185c7078609255a12645a08963081e094c0028bd500023452129cb3104ae186c7078609255a126460586171682258c20787890fce1f8c12980050ede36b43be8b3684a7096c12982590c36383c30492ad0932302c00b839d0d1e1f8c01c803b19b61df403089a90fb212e40298459016a01cc40585ad117210ea3ecc7e70fc61f64308838d00c2322c4d48a0f036a12e405a82d90a9220340b082a306f6046419580c702fa2a3a66dc01719b52cc630d8e0f0c124ab424c8b4112c64b0c0ffc1ff16612f4e0288dde96834ab430d8e0f0c1212641ec8bb508da2f4c5a092c380a2374a5e9ce0f17a6374c3b7825b001634825e9c61b1c1e1824956849918162ed423683d90f120f845e992bf0efa336e6ef8cdb04b6000469452bf8c6607049924bb580a237023c4c61b1c1e182495684990c2e101c3c48963176a4ad295bc68325e14ad67108e0d07ba37f2959ce151c120f7471b4bb58c2e186c2038e0f0c124ab424c878912c601445fc4789a55a383c95c47838f061e2404443f78fce1f941fb43298fd21f9430d8611072e0e341944b7f976a286c5bf4bb593661fa43f18bb10d9a2ed25efc685089a10925edc89913662d2a4b1c7e90fc6258c4d98bdb0d962f7a956c631254f1a1444652a587ba3a0e1d28e7da7be0f0a6d5c6350c4d335e66b8e3303f236aa707c1c10fd21f8c34086f89c0b) (ReplayFast.packedGroup 6 0x25c68e40a3989204c4551409780923722044c2b50eb9018631187e90fc6070403086f90dee028c30d86092736025c24d4073845a10b46094061811201840e5856c80c318e405180611b9200cc7118e250c3618446c6822d0622384401980a300c2388c7128089072e0e4c3158e21043e1c1424e83ad00e633f2188c61b0c120e5c1c2849f04da1e22039c0330146388c21a86371bf90186315803312c618e431b80611b2601cc703406186221c1403043118c7218dc6c780731c0501860448397072618e430d80a30c2200cc31b845d0ada087c3f48609071a0e1403083ad085a10c46c28dbb19ea08b424e849f04da16b450d40738c72186c0518611006618dc22e842d0fce1f94188873f053e0efc039808903e2188c3f181c5109e213445b88e90dfe1c1436584190abe1e0c3cc8e368dff0eb4114869c8623022431c81f109be0c446c98dd9045a301495743118c6e18e42b6842d0c36028c308803308ba0c441d6456d872e00cc4c843ad81120e5c1c9821f014600cc3f4861b0c120e145d586ff093a127c136898913662f82188c705258502262b687f501121c1431592c30759022631583ad0c36028c30880330c6e117404483110fea18e40e087e90fce1f8c1cb838d0eb60bdc3ec842d048e309c63b8b5318de2eac32c83c90ff10eb61d68310940b1c8c71343ad81462e5a044c56d136611a418883ad04de0222472c8e312361daa1d6c63707591a5e1378bda875b1fd42b680a30066186c308845d075a1b2c5d4469185ee38721d6c56d0146186c308803308ba26cc23483110fea1fa41d6869704de2f821d6c63900660e5c1c68247062215b4137878886231fd431c8033014615b43f4861b0c2e0e5c1c6824706220eb4348822d11ca028c02886919b9211b46e043ad9b1a11b46c443118c720e341cb8033048e028c30d860909321fd42b687e90fca18441d68bb3190e1c1434a8c7108ba18b418843ad8c720e341cb8033048e028c30d860909321fd42b686110d221a5c4c4845d075a18b45a583118622374a348c639071a0e5c01982470146186c30484990fea15b43f4861117621c14348898908ba18b459a8dd291cb18dc315840718c64ad43828ba48feb00cc0518bd28fb30bdc57e8e008efb05b4038456d8c560efe0198e390146389430d86110c6e18e4703845d085a15b45eb83be8adb381c0198e390c36185c1cb838d080e2d0412387f9173d0f6e28682d2862300cc3fa8e30811302243f487e507b62faa051c31101450f3e14f824f82da038a051c24f01461c946f6432991d21a72188c723049f028c5ae86230fd9028e01980a3140a4ac46ba40a38c462d6c1c68385049e05fc56180a2814f07cc33f40a38146029c38283110c5635c2188c7050c5601346e940a7849e05fc194862316b60e341c28b370622029c20d83cf02fe2cdc3118b70879f00cc3f487e5072e0e346268c370d2e2eec5ce40a782fe2cdc03083530c462d6c1c2838d0622133c20980a700c21fa43f28c4d0ada3112127c3290fb218241c283cf0efa093c472862316b60e341c28ac30fd21f94591838d070a0c446be878115d9093e1e780a30d922814315824e940b281459bc62316b60e341c28ac38b1e302a502c3290fb218241c288e48efb0f3c05186c906521f64304838500c20224348807308361df4472c09503551df603080890d2201cc34980330fc60e5c1c68ac3048e092c033862f029a093a1e7c7d90c462d6c3f18609071a0e1409681a706220f3c0538af2879f188c5ad8385071a04b418887d90c12069c05187e9079e029c57643cf870a0e3409683110c12069c3f28705079e1df43158dd28efb0c0c3be8af0879f01346ef40a381460ca431184cf03821f9c3f18a0500ea188c0e087e90fc6186c37c83bf11c9028e3118b5b0146207419492bd09220f3a40ec58f084d028e19487d90c462d6c0e087e70fc610ac20d80a309ba136c28684df075e2cdc03a849118a2381c3ae82b518aa05fc1d4881d113531561c6838518170c340a94b378c360ca420d84dd0c4607043f487e70fc60f4c4728a058eba07b450240a38652106c3ec862316b61f943f18609071a0e140d38311014e028c0248ddf1aae350c0c08c0a81470ca459b841b257a1f9c0e087e30eba188c5ad8385071a0c4419484910c561fa430d88e51a52348450281e3014531466a684911a1530fe5748ad701da272a59bc3290c462cdc2458d79008e3492605caeb15e22fee3bf8af2977718e412343298c462d6c1c6838517b20c44194862317b22dc65ad80a686530e143118c3f072e2dc4605832896e3188c5ec8c3f25790ca65dd832890c3111c21247d98a5a0b4a1dfc2f71c55041e1df803312c60efc363865100661fa43f387e50c36185c3088397071a1f64083886108ba36ec203842d18aa315c5cf8655048e2fec5a441078fb2194430d8617020e101c430c66516e1041e3ec83bf0d8e07043f387e3020e00cc30d861108ba36ec21687f98fd21f9462a869318b11f6602883be8b5b001400087d8820f1d6c33286170c1214cc08387f8877f0efc2348e0d0d8e21840e087e70fc616b2619c50d078921866e481c10fd21f9c3f188a3115a4aec96e875d056a20346d281e104a2095c37e8e24901b1f9c0e087e30eba1d6c3f286170c120b1c29986650e7621846fe43bf9b92))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec0218cc8940336fc0218cfa80ab06f40dc81bb133a280453f8b4d00aa30b267ac631261120ce1c18593071606dc0dc883299e3302c0d187851ba201346b785930e4638d2675c78519d6344c0268d0d0e46164c6934ceb8f0a011c0248ce79aaa164c3918ddc981706f40dc841d0d1233740358c0a99bb06f40db83950706026c0058268981733746054ce599ca010c6a04cdd808600fc6894cd783e219ea65ec52907ad328696f81c299170f7c63dc1f318251e1663d81bd036e06e41c583831942322c65e804d008633740b28c5d19a2335c1288229048601ac2158001001a1e146b5859310651e16026858d0b1e35ec6ae8d7319b60e9444e886911d2089c3c2869e99bb0e441c58395070633fc2c78ce899af06f40dc838b072a335a66dcd5f07be331265ecca1191631ec0de81b907160e546e6858f1aaa01046778cbd19af3344123844d00d533460de81b900d132f62c78d55008233bc0de81b918ba0e541c1806b083a002c1348ca38c724c22650cc7b008e01246aa858f1b99322e63d8d1f1a26163c0268d0c990f01440258d12990b012468d4c7b836e06e41c5838318ee32140288c7b1b9932160db81b907160e0c70c8c7b862220ca63bcc711b8a01346b24c71809e31be0288d5498c71dc439e4c5f9b7e0f7c6644c5d837a06dc0dc809b083601aa62cc1670326316c4184c578546050a62ac5db06a60652628c0511b0130de31f8c36989b0d141bd4c378c56301261ad2bb25820e9c06681c4985b06f40dd81f1003200f465d4c27819603242984c0b99ba01246774c058ee219ea144c4c10511093612181d4849309241c4824c97fb18a46ad4bf988ee4b225f0c28309721c2a5edc2d90a92045c69b80b497af0b7414381e304392f4e16c876a97a317bc0d54a7d888e29f2120c24104760bda5e2c239047e0bda5d9c6851b552ec642888ee97571ed43cd4ba98c8619e25cfc689092210925cbc4c10bbe12825bfc4bf0e312df6226824300d92dc631d81d296bb17043e04b4196822d6e5ad847308ee48a25add23b08de48c25a9c3670bde06a25a5c5b70f812d067f28fdb08da3f72144c2890122030259bc5590aaa217a557caaf08492cd637b8afd8e020a2c9ba4ac3871a179442f854b06252abe31d8b2b084e0ed42a985df0b6612f418948998bba2262543c5bf02f92a160ea82e303a129ee1f183a49443132438f4a1ba45a0f7c9104a058b760c4a4e0c1d1066a074a232c20703a11186232860f08c126ee2f587d69367201c45049a587be0e924c8c10d004d26263fa865c92c719cc10f48b78b1a137244cc54d07350fb622183ed0625225616e8894820b0d7c08285e903552256146832f05ed223610386430cf521fe379850a90670c340a5482383e607746688852901b1c9c6d847f987ba196c1e187f5915623ba3f6c6250c421b1435f84c50e3d1fa62f481a48fcf03d41e3882311591f962a587e38bca0c4a3ecc6450f9a1d6a3c4c33b02f11e0e343863d0db11c1e29684d88dff16c469892fb26aa1ec40b4830304691b1e07c81268d2f11146d44691867a1aec3e046658aba0bb4095461f8aba15443af461b8aba049a30bc3390c4e1a1c3e046118b1a109a304c5b50b76136a27ac07100d60a3c06141758c1a05d427a85ad81c6037c17293108aef1a0c9954033806634022b6c03318bd12560198ca087ef00cc65e43db8066339a1e9c0330aed0f460198c84873700cc43f438d806620ca1c2c03326c50c560199382862700cc30f42f780660e6a044c31306fa0c52019c08900661a2c3f64209885611a421241c181462c7a030c13314f500ce1e9808900c200cc0e087e70fca1f8c1c683850f061c943ad8df316fa0bdc44a83d10cca1cec104868909aa0c346f88df50e0a2f121e9cbd11c120f6c0e087e70fc61d6c2868df70e4e38bc17b8e1525660f149ef83d287b72f441fb8ddf1c2a01843f481c10fce19d41ec867703e20f6c104884b1b5a229442a849508d20f0a298c9a5074d12563f487e303ba095c1288bfc87b701840e087e90fce186c30b86770cea07c420482131b2e2dfc0e143d380c21f9c3f28a8687a3018444643bf8bb60d4c9c243ad946603a44e04397944e03ac4dd4393950a2bec0988c34862316440a6426f94422b0409c8abc820f05a407ec18f192a20da04bc2d90a921db4385890712310226044839707260e341c2809701fa3664005804b1a2903f603081c10fd21f9c083867504de01843f481c10fce041c33a83d90cee07c404b80fd1b810b4e28681ff856a19fa083c09700c207fc0838dd283ff07fc137c3d105a507fe04b8dd303ae0b4c1e98397001a1fa43f183850d8e07fc13386fc83ff1c1c1cb8393000e08740068609070a00440d5826f0d2e226466b8d25010a2aba07ec3db17f219fa04bc051011301840448b97020e38843f481c10fce19d40198c2d1b1a0f6433b81f11c46372411681c3109e2144406408981120e5c1c28269012e12541884097811209446d2806103821fa43f381fe8113369403081c10fd21f9c3f183ad012e38340838dc91c42095c33b86751c4a07c41ec86fd08d20f0c45692dd0112077a04bcda5012e03f41d68e2504ae372207ec7e90fc603f21d6cda500c207043f487e70a6207fe70681071c4219dc33a81f107b2077442d88ab03fd0c465028690812f) (q (ReplayFast.packedGroup 6 0x28c2d585430ec5239609a81b715d602b40dc861d072a1f843ed87dd1972311404980a30f1e1c749ba86df0db11ebe09a89bd12c623940dd89ff037229d40de8995036e2bac05681ad06f64dbc63a8d3112b62d0c00c88970f5e31024adc135137a258c47281bd132a02b468e895b097231124dec1b715d606e41a9834b01261d2c6064963837204d453a81b715d60c8c1958c070e5a028a4adc1bb13fe06e453a81b715d606b41bd936f18ea34c43d78c410b56150c0658887030a045215ecc7502c2151c15e47af8e56028c2d887ae91cb06f44ca827f05062d0c68e8c44919f06dc168873115a50bc60db892f0e560bc22b2c1b703720d0c1a48adf0e96024a0a1c2d504fe00641bd856502c2050a3d3c61d072a1b9c38e42f18f5e2c7a15ec01b096e04640a1c157016d04d609a8142854b1a2c313414393a60e440de81b7035a06e41ca81bb146a256c1a382bd15460bc4396872b14c20394549831905a203342a18cb10aca290c68e8a9f0506050c151932d02320a9400b801b037e258c5404565803209fc62b811885e306e415e8aa3036e28d41a389d30c3a0e5455082d90a9215949ba8a9f0f4e0c6c18c82f1149629844678a430caa37ba467c38b072a23523d3c1b9037a256c141854905b21f7c0d684a3123a2f4a2b2c1b915421f7c309838b0f8206dc51a8347037a256c0d6861d072a19443c1862b0eda1c7448e8a9f0506128c18d8319149629842b087a10c4a235433b45618f1e068a15ec1b7037228d41a389d3063e0af455082d90a921f740dc81bd12b602b40db81ad0c3a1584328876d1222247449884a304f609dc1418a4b14b22a7c69786e70d921f1404945618fba06e40de895b035a18741ca937517c62a7a15ec31f0fba1e8c0db81b9146a0d1c0de895b13a602b40d6861d072a0af43ce80931c7615849ba8e35153e1c1414187c5126a24f469884a30f5e0b442d48a610e622a4a2b0c0ad037206f44ad81b7146a158466c801b00322a043398a428ac300040018d270302353a179c6870f3d0af618f87dd036e06e451a8347037a256c4e980ad035a18741ca81bb0e961d24534810901d20b346a787cd0e3a2a7c6a0828305fa302444082bc815b06dc0dc81bb149e0bcc3a58749021202b42b0830313a615940988a9714d203bc6a04565836e06ec0848adf162603b46a04561836e06ec309838b0ef61f040de81ad037218741ca8aeb132a312453a89ff188630343ee85b1065614f42ea82cd06961dc49ba8c45050612e444340ad8ef6182c1c187d70c260e2c3e081b7035a06ec2b085690aca23943d280610fba02b409989bd187e2ba429e851591ba233428a40ad8fba06dc0dd8109037a06b40dc8a2912a6298c53980e9059a0d2c29e85151a92233c46587a7105e302444980ad022d23960db81b914dd0bce527861307161dec3e081b703720bcc4728a6f827e04e43c38a3a91cb1dec30583830fae06f40dc89c311ca26f40998953097212b453b86e514dd23963d2854905b2184c1c5877b0f8201843ee85650ac206b44724a79837a06dc4b3828315d9270e0db81b915de04cc53c4061836e06e403049bd837a06dc4b384b9095a2bb43728ae48f4b06dc0dc81bb137a04cc4e542f38ef6184c1c587c1037a06dc0d6861d072a06ec3d2937513860bcc5758995189227fc6238c450fba294619582d90a920a0c5288813105e128c0c38183163b063c0ab811485e706f40db81ad05e60bec4e98131163a2c7c4b58d1f1635270e0de81ad037206ec53a8aa31542256c4e18a9f05e60bec68fc7dd05b215245f1c28317c5294648e876a8f4b1dec3058383149e1f5c309838b0f8206dc0dc86511a3e0c0417982fb0f4a2944545caa102622c72528c9d3037a06b40dc87df05b215243b68911123224744408907094634945e48d29026217642ea818512b62a2c54b82bd04ee1bd43ab8a509a531b240de81b712d62f8413b8b1b0dce2b22692c6c9037a06dc692813112d62f842568b1b0dca2c0a692c6c9037a06e44ad8be1095a2a7c3728a8a8f4b0c0c309838b0ef61f040db81b91a422a8c3d28dd49a4304c42d88b1e93a706dc0dc81bb13a604c44e14bc98fbe0b642a48bc89a3f1b240de81b7035a06e40dd8aeb132a312453a89ff188e1f742d882d90a921db448c891b120e2f8462286e51876176425688e29a3b18741ca8d1b8cde4dd2527c1b70372293c0494d15992a2242527c61307161dec3e08d0f0f12293a687c1b703721e2c3c081c08f1306dc0dc877f00c3018457844319aca33a42188d728b7316e43c44d0b8bba14ca06cc2e501b2155c0954d018a7217443004cff851e031267ec4fd0a060c4a67dc445084d33ce21384bb085133c634187b50f3d33ae43e855101f60dfc0934ce787c607ec634865b19cb239c42546e18dc212fc38f4cbb8b1e137244ac44708451f961aa81d5112a0642304c4bb0c1213743f284da985b13b49a14c0b8d1210a2406c6970bbe109a3c2c63f195901563c28055101a01443938de6969b1874309845d106501563c2805508362d34021804119cd2d360de81b900d61c9c6794833837a06e4035405599e218643c284cf19d600343058009072a000460581a30722002c10e861d081e184c66e805517be20cc9ba859914031f349d040558c32133c305853319ca2804288805507c2) (ReplayFast.packedGroup 6 0x255c47c872b0ac221444af83a11add1a6e05181b70372053c63742278862014c02f80a3036e06e40a78d55015a06f44bb8981129a173c11385a5063a05a43bd86939062234402885708863017c05181b70372053c6aa8d73037a0e2c30e8613072a33a4125822f0d26118c218897a8d2706dc0dc814f0146017c1ca838b049635cc6aa8ce9045e06f44bb8981044e1dec4a6831d0b4a02b42e781bb1286104c345857111ae20ec0b380c9019625d46a2897c844f06f41c586130f8235ec3c3898680bf028c0db81b9029e089c6388d6508560e2c3098383084e108c34586890f8235ec4dd88331aaa35cc0de81b907160e54674824b00b608bc02f8a4b0efe2932113c1b70372053c0518d731aaa06f41138229045e01a46744227836e06e40a78c77036e06e40a780a31ae6355405681bd07160e54349824b00a605946ae8763198a1e042e786d5082601d4369800d1abe269444e886911d2089c34f869d0d36063c40988d68f03028c0db81b9029e1d8c6628d73037a0e541c58693049605946ae80531aaa186430e80491a1a00346af8cdb08122694540889d11d21a7c34e85b1020e0c746184763836e06e40a780a31aaa000436a4693836e06e40a780a31aaa334434946e980362e6236ac0491a191b4e0de81b704a2026c248800b1aee095c6a9469b8b461e1c2b8469984260742349c04319d1185e31587710ce9061e31587710ced05063928d58815b028c0db81b9029e02b40a081870c2e1f346b98d770e0a15846b74617828206dc0dc814f0146185a182c2d90a924e3a14dc0a3036e06e40a783050f41061e0db81b9029e0a6c0a0c0a3036e06e40a7860b070635ec0c381410fae0bce17987870f022c82179cbfb15d505060db81b9029e028c6bd8d73030e02b4349838b072a050434c8aeb157a2b143bf82f315e51a660db838b072a1e1c3c08ac115922c84179c6f10dda0bca0a0c1b70372053c0518d7b1ae6061c0568693037a0e2c1ca869b0f0e1e044b58ac11642050434c8b028d3706dc0dc814f014635ec6b98187015a1a4c0de838b072a2bac4b38abd0efe05045798ae50d331bbc37582f39776189a0c3c1b70372053c0518d7b0c260e2c3e08b1f0f1a2bc20a0c251037a06dc23486e8815b028c0db81b9029e06f41c5861d0c260e5405687c11af6050438e82f3163e2bc44b7878b164e1e9c37281870dd22b32179c3950c3a06dc309838b015a1f0405181b9029e35ec0a093750e3a0bcc575877f03062bca179c1b70f0e1e0459081838db6068a0a0caed16361e1c59140ad8daa060c0a080a3036e06e40a7861303761a6434382f3030e27545828b230dde02b20c3c1b70c3a0e549ba86e5030e2c1a34cc6d50306050405181b70372053c305861d072a1c7458286990f461e7c3458d6d001a127a34ccd731aee06dc0de861d072a1c744b687c303721b4c47d88f30d321a6c215805b045201bc67446d5836e06e40a7829b8f421a2c63b41838282028c0db81b9029e18741ca838308d20a6c36a81830e3a35dc59286d11596337413646d58c3a0e5436a871d0f064dd236ac469037a06dc4b68b230f1e1b5456586e981361ba236ac613036e2c8c0de896d163606ec4ea87c31ae606e412886d51aee1bc4056c0ad122a2b5407280c91a551b5623481bd03721b5447d88f30d321a6c215805b082a08a4210806f1e2d0a6e23480a3036e06e40a787a305e635dc3cf868b05363592179c7a305e51cd606381668283028c0db81b9029e06f430e8395145228d44a58141146e1c749ba818714761e1c6bd879d0f4e1b9439a4141836e06e451a8a29029e028c0a08a3b0f0e35ec30bc79f060b1a2c6378d64853711cc66e8d0c828306dc0dc814f014635cc0a08d770e0a35bc0de894b09720a0c0dd89b7146a28a465981ad0716184c3e085610ef628f41a485cd053628943968737147228c42a4890e85370c64168829b060905060dc81bd036e252c051814f0716184c0a08a3b0f82060c30b86f10dde1cd6511809b145e1ba603e8d0c8c2f184c1c587c10d0e06e40db81bb136e02b448a8a25146203940668d2a828306dc0dc8a351452053c05187a30f0e0bcc6bd40ad8e6a185a051c0ad0282028a0c5c61d072a1b9438e40ad814606dc0dc80ad026e28a20c4c91b0ed9060e34387a0826b0b642a4876c815b04f4051c1b7037204d45758183188a028c1a9834f01261e9c5e740a3837204d453a81b715d618741ca8183188a1c749ba818701460cac2d886c9037627fc3b18c470a920b6447281bd132a02b40d681890126176c3e4893b127a238c25184ad04ee30ec3748bce831318741ca871d037a26540db8aeb035a1e9c3728bcf187609dc2ec84ad110d061e1c586130f061f020c1c1bb026a27fc3b18c470a920b6447281b914ea06f44ca81b715d606b41c58613072a0a0c25c8a5101461f040c1818506460c9c0ac815d180e2e6c69d801911aa2d0a0c1c1bb13fe06f44ca81b715d606e41a9818703060d3c1a5809317b62f3c6068561002e00645eb8b42830b061425c8283110e0dec0ad815f02c231d40c7818102290616141818b031206141bd816118ea2c723b1c8e5026a06ec4ff81b9037a26540db8aeb015a258c3d782d5059a0b445a18c0d180e34743a58c45012612e42ed81bb13fe06e453a81b715d606b4398872d1882))) (q (ReplayFast.packedGroup 6 0x274c098815b02be050c2b286ef0a9206dc0dc834901260d14564834315be0be40de896b063a017c347860b035a18740c2878d0972016413786bb15f6016c2d782371216058445e88e3016610e4238807508262c0c37a849e846f06f40db896b09720e541c1870d086219543648ab5043f078c13440598972016411a887126aa058448180b70e1a005c00c865117ae2ad20c2c1b7037a25ac0dc86af0d622bec037805b19dd057e0de81b701460564098896b00be06e43f087dd0f1a2c7c35786b115f601bc02d8cae82bb1b9c3cf87d682b706f40db80a302b204c44b582830f1a017c0dc827b04de1ab43518277159215843134143836e028c0ac8131063a274c0d681b9028617e429e85430a922c4c58686ef0e92233c04984a305e21cac6874143836e028c0ac813113a6017c34781b902860b3416c82d115be1bbc569874b01261cb40e08d211a1e218c49189310f8e174c3a88b12828706f40db80a302b204c44b5831d13a6017c3478619035a06e430e889109464dbc1bd886f1176241c49792fb18ea0af457b815d0286057c0c288871a4216bc0ad85ab0726046458686af002e0eac3c684110ca202920c2c0a302b204c40db8ab515ee06f44b5831d00be1a3c30e83950be20614384878d0ce21c7c10f81c10f620bcc37286e713462c0a10fc1bd036e028c0ac813112d60c744e9805f0d1e06e435886af04de2bec02c82370ffe309c21d41858be201d40db80a302b204c40de896b00be1a3c30581b90c3a0e0c36484791606127c25084130d0a0f241e58b130ba6024c3eb879f0d6a2bec02d843882bf06b40ac831d26de0574251892f1122241c64a81bd036e028c098896b00be1a3c30581b90706057c05985f100b2016c13783930d761acc0e0878d0f6210c43bd82f30d921f5a0aec1bd036e028c0ac813112d60c7402f868f037212cc25c83930f1a1abc35981c104de016437f41598146017c0de81b7035a06e430e839503762bac4ff899502b2057410f86ef0fbe15243188cf10f02024c1a98185188a0c8c328871f0d020dbc61d86e10c4d0dbe0d680a3036e2bac0de8995037627fc10f86ef0fbe15240ae81590372017c3188cf10f02024c1a98185188a176c34784ad00f6057c13d8b9b0d6207042d888e31b4d057e4488887192a057c05943278b621eca191c7df0d1e24243b68c49123a1ac4251827b1735087e05189bd02ba05640de8995037627fc0db8aeb00be1a3c0d681b90c6233c43c080930fb6087c6228283030a128c2fc8543125e31043d9872b1891087e02f86310f0d05760ac81bd132a06ec4ff81b715d6028c02f868f035a06e41bb82cd05b20b4437186ef180e1d2c04985db0e5a1cc40e08c410b62150c06587b3061e24b402c805b11c62e6c1c984b90d6631120acc0a300be0dbc1b8832702ba0c8c0ac832b1736301c62486b1188a087c0de8995097206ec4ff8d3b0a86152462087310ddd087e5cd805f0d4e301c0de8995037627fc1c88395002e006400d8b43186207249bb821e814b0a0c25c80a48f03182c1c1829b0fad15ae25c8927187902b60db81b90146017c67887a10ad204cc3c080930b9a1f6c0de89670b4a1e940d681bb0e561cb40728ae715a2150c06582d1015915a605187a10f4a017c678868f037a06dc0d681b90376254c51487810b9e024c3ed87a30e561cb40728a7114be167c2a182d1019a02b669c856b0ad234cc2748685015a23249a68ce1105e236c05581188f4706dc0dc8a2906a6173c03087890b461e8c3d547a180be33c4051868f036e06e409c813f0f02024c3c585cd06921e8451d831f0f5a1e8e5da89228f4306dc0dd81b9136e1cac39680e5146228940668d388f1b06dc0dc8a9f02622c6a3c3c61d072a1dc414d871e8f03182c1c187d70e8e1dfe34089008ddf028c3778c468383028c0db81b903811d8e0988a608ddf06dc0dc8a8a8dc7028c0db81b9181a2b5c0998a628d6b1a0c35a46d38c7a32b2051c05f19e2028a34fc68119e91a6e29484dc8d271a045fe45678922302a2b0c61d072a0e0c371871f0c8609a2218c2830e110a6e3409308844f0a0c25c89328317152465b41418d0a02b62268426814706dc0dc814f028235ea02fc1b9086206f402f822900d1017e218805f085620ca02fc43110660e2c1ca8227048e017c05181b70372053c0de8613015a1f046bd818b053615843c3877f133115864cb878b13690a6e0c580a3036e06e40a78d7b0c260e2c3e0860b07061f5c32280a3036e06e40a78391071618743098395070618e431386891aca11742b38d4b09ee1cec3a484d68317028c0db81b9029e35ec02f8d55037a265417f8d58815b089c1c58395048e06dc0dc814f015a0a6c63b805f037a06dc0dc814f014635cc3458429031626bc2b08d770e0a068c6b745618d161bbc97840ad8862017c0db81b9029e028c0568d550c3206f40dc861d18ee01240b28d0d1aba00340008cdb0812264a1d0c0e918b102b605685cf0ef610c4029805f014606dc0dc814f1aaa06f40dd83a1127e169418e869302d10e8605685cf0ef610c4029805f014606dc0dc814f037a1a6c6b2868b02ca1e842148d5d03160e842d2831d02d215c4468883087430d1c2e7877b037a06e44ae83a10ae2235c06a819301d603a44ac875712a10e866b981bd0372168c2cf89610d3e) (q (ReplayFast.packedGroup 6 0x49a2fac3df1cbd168e12b82528b3f07cc013456b84ae3f3a2b4c5b30b76109a1fac6230c420fd433483130bc21bda2b2c3dd0789158e40388f08ac3120428ec441084912ce45183c48947042c013449f8a3a136224ac58d037611e6304842888e31d9c3ec4465975a0e9a225c25104a510ee0fa83dd0a6110e615a876088630f7c0f9853087db112c189418b8366062a0a1c543028504ee0d9813a860b06cc18243bf835e0efa1e5c1b317910e4e2548d0086e318e43f2436f87d60fb21b6c05909290dae3ef87fc861f0cac18741c18c7a07020d6c4bb0359044613c811086d3111440643258fba0c92119c4a704650d4e31f8616830f18fc0c343238d0a33ea10dc6370a120eda10cc21b071e086218fc68714010c761fe8c2c86370b7c36343198c5e119217dc62f111906ee3458610825306ec09442f98b62218a0acc63502b1093631a824c85e70d9c5e842f185da186a15ec5c10d210a1e31d83b4846f1714447422787c60e9a10fc42d2549078e19e85bd0f8107063878676835b12f466f418587020e3c164416191fa215a0afc54502bb194c3b6415b850a099a0acc24303a104de13c870a82231b3c38540ad9fea40342368ffa814b0a1c1ae81e304cd028e1c783890565024e0ec8117057e220441240618c4a188421e83b500bf12f4212405d8bc21f5a02cc60b036e06e41c1805f0d1e028c02c8111027204fc0ac8093026e02942f885f50b9628bc02e8a3b063e1ec4495890700c21f5c341879e80c306e40de81b712961b243728431146d01760db81b9014605640498059022204fc09c805f026e02942e48a330ea6158c2fa85f100c206ec4db82d9037a252c3ef868f035a02b434186b50c4e28b435b826f00de017421c88bf19de0be40af41378ef602b63188780814b06dc0dc80a302b2024c0308059022204e40dd813f136e15240de894b0fbe017c347860b035a0e0c052836906860d145138a23038202b451d87b1125a238c25984b9145a28dc350815c815b017c03087df014601640888139027e06dc0dd81b9136e1524052836902b2024c1a18a27068a288c0e0818510e60be41b681bd12961a3c0d68395070604dc46f890702c228b410f826f0d6228dc11380ad02b5087e02e823482c304dc34781b703721abc0b08a36838306dc0dc85a30b42167c51d8a2d14621a940e086f11229070630583830fae1d5435a4161837206f40db894b072a0e0c056870902b7287c364821e814b06dc0dc80a302b2024c0308059022204e40dd813f136e0b642a481bd12961f7c02f868f0c32182c0d6861d0706056c486816104de0c6c13d81850bf6168c2d0859f147628b451886af146e029438486510ca61b2451587d707561ad43258406830b24bc34781b7035a06e430087b1026e28ea0b0c1b9037a06dc4a581ad02c2180425984b9145a1acc51b4161836e06e40b0415b80c2028c02c8111027206dc0dd81b9027e26dc16c81bd12961f7c02f81ad02be09bc0ad81618b46168451d86bb1459056e05181b9036e0164088813f035a01843ef8139037a252c0dd89b705b2057c137854900be1a3c1c8839502b628ec09b88df120e1a9c35886b7146e0a0c2b580ad110e194450f8319144a0724313864d042d057e18d827b0945056e03080a300b2044409c81b7037606e409f89b705b215240de894b0fbe017c34781ad063e1ec4251892d050609ec4718a3704de12cc3598a2c82b301840518059022204e40db81bb037204fc4db82d90a9206f44a587df00be1a3c0d6878b0b9a0d240ac8a3b0b460c7c3d8892d125e238c25184b3097209ec5168a370d6609ba0acc111069201642e6878b00c2028c09c81b7037606e409f89b705b206f44a587df00be06b40ac85a1145a1abc35d8a3704de0a0c18d936682b3017c0518059022204e409f8137069217343c58061036e06ec0dc89b70a921f7c0d69384826f06e40de81b7129612cc25c8a2d0d5e28da088c059014604dc088414381960464275813da69a209a088c0a300b206dc0dc813d145102b632a8c3c80c3044402c80a3028604cc0db813915de169402f868f037218741ca863119e21e04056809300c217343c4832b0f66248c498815906da29e43e4866f0d921c7a0acc1430146016409c8133036e2bbc05680610656169402f868f0f66248c49881b90c6233c43c080930f1217340ac836b0f8d05660a180a300b204e409981b715de02b4030832b0b4a017c34787b3125e06e43188cf10f02024c3ed8111035a128c0ac834d0dc505663ed8631036e06b41ca838309460d4456281e3053609a2088c0590146050c09981b702722bbc0dd89cb037a259c2d2805f0d1e0e440d681b907062ab416a827f003218c46788781015a024c03087db0f120cac3d98cd9125224bc15184a3112e0d3457386e30e622b44064811101ce0014164414380b2028c2b481b70372270c09f8a388277152416c866a80b306e402c8a75014606dc09d8a34815f1d1c31340598146017c34781bd036e05644e9813112d6056c0af814306d60bec2b286ef0a9201640e08d2110c624a449582a3192a058408c8157008e02ba0b0c0a302b204c40db81bd12d6274c0ad815f02860dac02f868f05f6016469081c110c624b415e8af71256241c1a28ac906862b7c00b8019156a2f5c3288671187a1e3202cc0a302b2) (ReplayFast.packedGroup 6 0x35d610981d29ae70b2416e867c9ae301347eb4d6f8f6a4cea5ded36b177a0f0a6b6c0411e4932be657923695df1a2c57749958d1626526b5c7d10f3535961ee81f50cfd219e0e981d503e208a443381dc9abf152c3b04d5b83a607541018bc49ab31dc46abc4231aa70d4c33d84c51a99353e1a9867b1a9b0a5438e4d4b8e4e478a6a4c685034535163b8873a9a871a14344871c9a831a249844d3b8f6a1af269cc2430de530160f88c049a6f34dc3418685247934de925868b247134ce2608d2b8526030a3f9c6850fe534a612a90069a4f1ed43a14d258d164bc2690c10d01e5347e392928c9a3b010c7784d0f8e4a3b8a3f9c47f090e0c4c224857d084d070e3f981c29a1b1c8c8ed4d01808e3f5a351c6a3038533ee0f98cf58fe625f2650cca123512bde57b923499cb179c3eb4ce1809633760288fc699b71de433a49bb93761d6a665c77106a619ec14a8cca98db1d9c6364cd98d1610a2662c60f0c0e130c2cc842299731c8c91e4cb78e4e46a2659c0490ffd32c6028804b1f7932be02891dc994301448c94c89a5fe065c06a893c98e31c9c39191e298df1dc43a049b387c607e411389b31321315e5ed90ca9893013c026914e988f310c3928c4580a248d2621c051251931063b881d5187f1d040f1c1e30e7930f6907872523b530ee3a0873d0f6e142a589c04f162530c6392906c985b1dc43ad4c2780a243b2606c7252171301e0288bfd80963f3a35dc68b0d752fee02691da8fdf011c7e746d784ae0ae43f786d697c701448a84bdb80a2430a5e9c72721ed2f4639391f495431c9c93848fd809a424a42bcaa104ba23f442b445b88a6116a5e7c6311ee92f2631891cc977749045dac22d19692e66578912281a704340694a93809e2a4a5a1c3e31321297e3188a5e95db013c5764b3199ca32fa590c31307a613cc26b4b1f83f625f258ec05508512c6e392903a962701348ff4b0d87c607ec65f4b05a1b6014486b4b0380a2466a57ec04923352bee02890e695ef01448ed4af38b26050249fc93f20052bc6027805121dd2bbe2c9842695db01349014aeb8e4e48a2574c05123ad2b9e0218f1695bf010c7a84ad780962b4a56ac047009243a2569c04923b12b460218eea9597010c0268f149593011c8734abd8e4648ca55ac72700a2438a556c05120552a9602691e0954747840248fe48dc701247cf46bb8d76161c2bd86e284a707d412b82528d7710a435d842684cf0d741334aa185724b324ddc76106c226ea54fc3e1021a07e40134a9783f2077247ec8fd26d52a4e02691d8951701448f44a8180a2475253cc05121d529de382816094eb18ac8ee4a738c0a06aa538c72723d129be393925894d318e431590ce8a2b174428a4a6387ba1d2a530c6310c72455252fc62b24212966318862b253129463158631251d293e3159152949b01047a04a4b8e4e4a1a2cfc3df021a167a521c72722fd28e60228f42946f1c9c8a84a3580862432516c6390c6e431a515c0471e3128a631c862b230d2896318862b2489287e31b86311ec128062348aa493ff240c0fa8853258225f24e9c04121c5270e3158631226126f60218f4c936b07d4129cca104a526be39391d4921b013478841fd8c7218c479441db83fa076c48649a3843a073a4ccc4df0f4d265e23b8bf9177a4daa4cac5930851264e02691d4930f0134896497d854207124bdc725254125b60f9896b8fe60712394c7290eb5258e02690c492c31c944afc04d21a925768a4895b8e4a45624abc04d2199254e024915092a301248ea4871885621c24a6c04923b5250e02491e8927f01249044933a2c224be392918c925b48fc392929c92530124875492787ba22b445083c3041227f2439c42b10e5247612d8477177d243e02690f492131d9c32e490385722cc247dc29f038923e629087d891e70f7c74148f19cfa2692472c3dd1d252356392926c919f1c9476648c98e4a45ca45ec7251dcd22ee74587251d2922e6862889d809a45223fac3c30fea32fa44bc7251fed1a8e351869c91233e7c447c04d1f8d2236392900e90e710a4438c469254921a63928fee90c73f7c413c725201120363928fba8fff1c8c3938fe68ffb1c9c7d947e58e4e45723f1c3df0f6713843aa47b187be0f0a3c0c3e111721e023d7c04d23e91eb602691e886530ca444e47a787be2f020b0c6d702c2094a3d2c04d23c91e8e382822d19cd1e8627081fb0f1b04341f182271366009a3c4c04d20f51e1e31186210f9a2bf418f478187c207ec4c847638a220f1a225c44b0e011d561d393df0e951d461ee92c1257623840e189fd0d2a196a3a5c51107891c3627085110e130f749f146ff8a96142a37bc6030c1a14ca2e1c06900da170c0bc445b88b60c4a378c051009e3e72377c16d01bd1b8e09f831308fe1092363c60f0b7613d235dc487027d1ade0348c8900e11ad619a82468d631b0c206806c8d5b0b942a893108a630f8c0fd85308beb0f742fa466f866e0cd43378389066e0cd406180688d4f201442746a391d22132350cbdd078502fe05f806c8d23117427a466b828e19aa33bc3650eb919be03884c700d10fb61aa82f6827f11041f64133826604fc512813915a504fe09f87628267297c603813315a119ae19881788cd310a467987e28c371f343cc41a58bc6069230bcfa51f5611b47d1461185be)))) (q (q (ReplayFast.packedGroup 6 0x26024bcc983174a12e44bc4983803612d44c1497f9742006c4bf4d1385ca048a02ac4f900a90cc60a68331061933fe02880431e6533f60f0885901e933be1fc83b48eab0f7c3aa405589b201546e04a0580aa281227fc05509fd33a602a8dda99a301546ec466980aa19a20f6c05503d9333e02a8df888f3015423c4cc980aa37b2642c0551bad0fb602a83ec90cb01544324c7b80aa356a22dc05508b51fce02a87f29643015459046bb80aa1aea24ac055092904fe02a813e87eb01541fa4c7780aa33f25e2c0551789090602a82409133015444c437180aa0dc2304c0550c112b0e02a8ac286df01541b74aaf80aa2aba019c05500650f6e02a83da87a701541e943d180aa0f421cdc05507350e3602a838c870b01541c24c5f80aa4e52189c05506250bde02a82f698a31884163872f0ec1126602a8c5d18a2126262ec43d084931466eb842890670a4451046b980ca33fa33ec7310cf906e63e686450e0106de31b933680b31a0c99b405580b206dc0dc80550299126632092f2875b192c3ad41bd8c7607420b2c5291aa1056e1d68a6680b301640de81b9093231dc0b2815a893301640de81b918ee059424c4395888a1a1435e405980aa1ae4419805902b733a40218d5480b301640ad839490670e544198499809a01046774395872a12646ff8c511aba01346dc44998e4e378202cc49900b21a2c02a8426871718c46b743838d024c2a02cc38b07060c3402c48339066056e0ad8cd098a3163c35c4c0f87b2217a5d4d39f03bd217642e81e0969b14b426e4b398c7a4c0a58ecb3916be021455b47978c661b1236ac6db0fad1ae60db81b902991aa6222883c8cf31e5c36c461d98c6087230cc6450eba1b6c33a405980aa0162309c613181e03ac56c461381da03a457a441b8c92106a305c2070c8607ba24cc1b7037201540a68c7688371a046d543f784aa26d21cacdfb00a236e21c8c477078d056e1ce81b703720e2c30e86130706056c22f8391083601640a6830a87230e2c1ca815b04961aa4309861d073a2c7422f415b82b619e41ce8243169a12641c886b900aa186430581b70c3a0fdc02686d48d73186430581b70c3a344c02a804707ee35521c8c39d169a0e442488b1c87230e745a68395070609a462e83908cf3056c1ce8243169a126424dc639266d12661c58383083a1a2c186805882b7056c215838b072a091c22686a90d721acc5d4415b873a1874309841308ba1aa435c933702b50e4630c860b036e0e2c30e838300b20fdc185415b8c2618741ce841308be117435986b90d52090c215860b0706126462f815b190e126c3238c5104520e441c583950706321410a80511b32332463d83e307b219e46e84c878c8a1bea62fc6130c3a0e74209845f08ba090c114842b00020034628805118bd1266209860b037a06dc30e8395070609a4643809b001a126262fc39107160e541c18cc91b32317c63d4c858002321a5d4c2291b8a2ea40008c849753362c6d1933d199e0e7430c861d0812382c1ef8c1303e207ec5d48e1e9b47333c6c58391072a08546d18c7b07b20f8c1ef8e1f1c02382a707c11f0a02037a27fc4ff0a0a0c4a6bac62f1ae938361758e09851a0872703c5570249380e316867a9c03190433c486590ca155c0844b4b969608d43e04dfd8aa2155c26c41cb8392072c3a14df9897a0e341e484070c6e4dca6fbc71f0d3e4dd234cc62f0d31376e2a585bd0625337e97587d691a7337c28545a1882a168446d88d30ae121de130887712724bfa23ec3bd08f9366e3da873c9a23188431286bc9233000448c4c3589a215ba48cc4cd186921be1468d9a87e30fc410d486b8e4e36ba3b5c4fb01c11a563928dda84fb0004688423589e6136a02bc1f507ba4a943fc869507862f0425888a3115a4b0447092dd038a19740ef81dd06420b3c2a08057046a24643b5423584fa21bc483823504ae21aa34ad2a50d2a1fe21f6c2db07d937d612b81dc99e31ed43418cf10f3617842d985969be720144288027074e042c6f8c4df01c137be5f481f9273a2d0a6f6c5b30bc20c4a6f5c1f325c1379e29284dc9bb315a46ec4de38b6a106c2cd45c5899a1c7a0bdc5c502f52216442893c82f316fc0bc4c35852e0302145c80103e630d401341ed89b218dc6e041e58ee2193400581ed03ca1d740c386e706ca0a2c1364ddf840e4dfa17dc77905f5377603584c1011613d223cc62508f2109a6ecc54b0cd1186e343861a838f0ea411881c69baf16cc2a585dd062537066e083b69bab37248c94c7d98fa1d026e9c7252325373e26486bc85c30b6c170873c9b9b0c341ac814c9b931c9c8cd4dc18772226426d4dbf85ba0852502c3b7076a152c5024dbb8e4e464a6dac447076936c612a825b239d36b612a825d23c136a632086d89b4f192c9784da5856206426cfc48b1329332e0b686b6814f0f7c0534cc58c7e332a5ccc4bd1989050e2d58142877f1f6c1df4aed95da2e6224ac68b09290c3e3ee830e98c718ac6314d458c563512378c04b0de104462558110838318a40e043698d0a0da22b0c6890ac109663ee82589b2f05b40a54d958b2627226c9c6830c624cf26c7c28d067a092a6c6c32f061536263da87989b0b2eb41134d8389c21e326c0c04d008e3f2a6bfc1f5038535f602680471f7935ee2648d2e9af3190c6bbc68b0db1) (q (ReplayFast.packedGroup 6 0x31c5c28b8d13ca130c3fb8977170d0286252860f17060d1c09887df0362065405092fb11b6151429d8b85171a0e342658b8900f625d2050cb83068e04c40ca8193094a1f7c18b816902ce031c05289e5031615240878db10142246c4ba84cd09962e440ae8b8487cf2e0c09887df03620c5c5c5854111b6180497d80d502ce031c05280c882030cf4199833917060d1c19f8a4702621f7c0d88317071204045c683e70a4e20c497d893118b623440ca807500f625d406180170cb22e2c2a0857311b6279425480371709196619e833306722e0c1a3833f148e04c46428ce9171e179c5ca86118f161f24239857087cf0ce419e8101171a0cfc52385ab07ce152c5c5452786720cf40808b8d06662e0c1a3833f148e04c43ef81b1070e0c5c0b380c70a4e2e2c06485410fee029407380cf1b8225d2293c339067a04045c6833317060d1c19f8a4702621f7c1c383170b7a32142a58ce9171e179c5ca86110a9227943fb80e70a4e3022308c33d06660ce45c1878b068e0cfc523813103620c5c1c487cb15721f245c386c90d962e440b1c6af0e39040619e833306722e0c1a3833f148e04c43ef81b1070e0c5c1c4853b02c620fc62d80d525f618440b483931126014c5c284ad0956129c4ba8b91170e031444386af0b820402308c389062e0e1c19c833d067e291c1998b8302620d1c0b18841119a14ec2d58b8b07ce155c2a989e5170a03ac1de851687cf0cf419c833f148e16945c7859d0c220c4a0b1c53b0fbe06c40ca819300ea01ec07380eb12ea279406080c3006a014c00b803716522e1432c84a9077a0f9c457874525f6237c0b185ab018e34d45c547cb836224d449d92fb108a238c0b48195095a014c03a89e68c230cf4199833917060d1c19f8a4702620c5c1c485dd0bc22e345ca853b1bb61f2c49a893b25f621140ca819300ea01ec07380ef01d625d45c089e50182184402980c702c5376e19e833306722e0c19f8a4702621f7c0d8831707121b243658b910e3a1c7c3578651170e16bc253889311b60f2c62d92fb13ca1cd40524dd98b8e17ac6ebc5df172a2e3c62cc78b0f8d30260c9883f25f6316c3ef81b118b205a4063850b1812224c2a28549170a27941d5812b170e00dc02d8974981312a42538b8507562e1a4bbc0e7067a0ccc19c8b83068e064c41f92fb18b6129419f8a4703620c5c2d7816900b625d426684cb17222e143f0889312331514144c72b172506a6098813915762e3c2f181a8819f0c5c41f92fb02d2014c06a8c5b067a0ce406784df0192031c1c38389051204ac01b8b850a7e25dc30087e112322e424bbc33d06720e2425284af096a2e1c5c888878b821abc69e8cf908cd0a2630a855d0ab615440628b93170a2e3401a87df16520e4c16b8b8918120a2413a8b78814b2e0c1a38131070e0c5c1c48193032a039c03a812702460bc43fb86150a6a156c5c98b8d170a03bc5c080a512ea00d40608b2900a60b5c32c8976814b1f7c03a8b83068e04c40d7831700f212dc5bc88db25f605a4050888705ae02945944dd1895e236c97d816900a6016c4f3c0c112e9032606489e501962e2a064c0cf0192279a6e2c07904ee02d26e0c1af095a01ec414c5d9105136e6311873a85db0bb42ae9310967b0d640d54ab380624c4a555c5bb13bb130c18949d9898e1ae24e3c9c71556277407789d8955703a40758b3c938f2acc4e380ed155511f62e8847c9b6306cc2a488e29b5732142d984d5098a10942ca4c678fc2319a4bfc5d501de316225cc4b912fd368e8fb91f90e0a47ea3a1c0eb022d0636261818d0e85366610c821d051a1bca6c5cfc31b62466a6b7c25d04ae3f5a6aec32d06ae0bda476c7050d451a763828cbf0d3a23a4476470f8e1e38126adc1c5074e0a7c6f84b3183f62cc46394385870a109a6aac6891a5b111c55741ed89ee07b263ad1d303f64512626ceb907ba3aea5dcc1f51d360f7474e48e59d1e23947464a1b94362ede1f083e324352ebe27d84d8890b1214189457b8af6109a5d3c0491fc52e96197830b070209125d1c727235d2e863938ea6973b450c393913c97371c9c8c4430385fe3d6c17e8f2085ff0c0c17f8f1096f71c9c8ef4ac18d921f2255fc7271ee92ae62e584a70b4126168a889838e4e45224c0c7271e4925e63938f3a92ef05a49d6876c922f3dd4417c7271ead1ba606186e9011e024455c46e9957e02345bd437784f23132137c535036609bc06480cb171e2e2c5c28b910b9215543f088dd17264d6416c815e84df14d430a897904de005c1bb8bb713061f8406180c500a624842ea85d11582023c5d74377802e14d430a81b30b920ddc48b860100a620ec06288110dd225da1bbc10b0fc22e745dc81390aaa03940a88d2c84df14d40d9826f0b9220bc30087e106ee2e7409c80d6905f20ec417881102320b445c1426f8a6a18140d98b9b171e2e8c5db82d10fc2035c08c812d026220ac417826f192a0e4c0d48baf00ea023c4c0897f850602d24bcc53503661f7c16c8979023231d4151891b11ba17245d1815f176d25e63ef87670a1a14d43028615002e25e40298921122e17542e88ac113062ebc04780c292f306cc00b80c512fe25e44c185a50b9226143ef88db25f62e840648b85003625d25d0c36b01ce03ac0b3812d034e09ba4c2cba7003626124c1cba30036) (ReplayFast.packedGroup 6 0x2e4462f85df0d5e2e545c7871d0f162b02067c339067a0ccc5c1833f148e0e843028603170a0e243f087db0fbe2e445ca8b930d5e317c2f085e726ea2e240a78b8d0cbe0ef41eb8d60816b0cf419c853f0a8a0a245c540ab862e0e2441d80d502d2118c0298075018102a62e381b10bc617bc2f685e9171e2e545c48b8d0f161f6c1a484a901ad00de19c833d06662e0c19f8a470742171c0168b8503620e1c18b84b7006e02a44f2854701562aec2f185ef171e2e543c587db06924e12055c6050b8e180c1a380ab00f62e2462f85e5172a2e343ed80eb168902ae0ca884318b632544498379016902a618b833f067a0ce4523833317060e840168b850152059c0638387006e12dc2e381b10712040455d80a50156210c0678c95172612e405a8b9104fe1abc68d8b288203171c2f185ef0bd22e3c5ca8b8d0f161f6c1a480d78a724e12055c4b70c0a171c30181b100f602945c48c5b18be17945ca8b8d0fb614e444940a9896e2e0c52383a10c0a171c30181b1106220ec054893111a202ac55d807b1712317c2f28b95171a1f6c29c8600806f2e0c52383a10c0a171c00b801b13ca4c4409580e7018e059c41880a91262316c46880ab15760d1c0c9402d867e0cf419c8a4706662e0c1c383170f7e00b44ba803706260e8406b816702d2031c029805b170e040400b812b01920eac3de846682030c5c19c833d06662e0c19f8a470f7e00b44ba803706260e8406b816900b62e1c09985c7071204045ca85ef18be2aec5c48347032a12b44218c95097237145c88b790dce058a080c31706720cf41998b83067e291c0d887bf005a25d401b83130742035c0b4805b170e04cc2e387db0276178c2ef889915762e245c68c55020212b462d8b93112614dc3958b8a82770c5c19c833d06662e0c19f8a470f7e00b44ba803706260e8406b816900b62e1c09980530b8e2e3c3c5813b0ae2104c3de883882770cf4199833917060d241c488d71112204c49d84b90f922e4436481628267014c18985c702762aec2f185ef0bd22e3c5ca8b8d069204ca09dc3130b8e0d1c03d8b89071a317c2ef8b8d172a2e3c099c78b026622245e641338ade15c4268841318322e2a06bcb83148e0c4c1d085c7106224c446880a901562aec1a3807b1712317c6eb40ab8b8e178c2f785ed171e2e545c483490c2102a64188c5b12622e0c52383a10b8e118c55d85e30bde2e3c5ca834918b100de19c833d005a25d43df833f148e0ccc5c1831707120df430285350ab215342ad83e717262e344f282d9015201d401b88490232014c02d882b170e325425c8b910d5e4dd41fe8466815302640b388350546045440780e703562aea04cc12d035100de19c833d0ab627942ac8b9305b21f7c2a68b8d067e291c1f385350c0a06c41998b83070e0c5c1c4837d00ea00dc02d80a901562e1c04c8167102204b40988b8f1576069c073836b0ba2174c5c48b950f22378a04cc83505ea4bec151837b11b6203c1a285d115762de404c8b88806f156c4f280191652005c2ac8b9305b215345c683e70a6a05ac4188835106e21d41518c95022a063c0768b91170219c45eb821d14422de40eb86c9068a09dc130402d867e0cf419c8a4703620ccc5c1831707120df401b89e5005a181429a85590a9a0f9c5c98b8d0fbe0b6406b8017018a030c029816b106a0bd441d82a3101e2aec046808f16f22e241a283770ba20dec5c8860104ea129c5948b870ce21abc69e40d785b21f7c06b8849025a04c402981a91576031404681a700722de40738b29068a09d409d402d86720cf401b89e50f7e0cfc5238333062e0e24189802d10da031403a801700722ca416a8133018e062406441339706291c1d080d702ce14f44188b8d18b604ca1d0c13102722aec2f18b8e83130cf419c8389005a031401c8b2910da00dc4f2818906720b543df83130b8e0cfc19e8a4703620e243de872b09ee2e4c23387df0a922e1c1d086510eda246c47184a709622e245c884970e390e862e39375172212c432a83ca83130b543df83130b8e0cf419c83890a160eac42387bd0e562e1c9ba8b9317221f7c32a8549096236c40c4402d805a1efc18985c706720cf401b89e5067e291c1998b83070e0c5c1c4837d018600240058087001a01c41648abb18722e04098834701920e82099c5c7170617a42ee8abb0266118e1a38194806f0e1c1c4803726260024061415d82d2059c02d80c7019225d401b812a819f043c19e8339014204045c4833317060d1c19f8a47026206c418b883f108a4bec49d816902ce37640ae8b8507ce0c4c2e085bd170e2e2c02d80cf12e90f9e2a9855b0191057618b810f067a0ccc19c8b83067e291c098883f25f605a402980d5014204045c487df03620e242a28601096e12bc25a8975170e2e4406085c10d5e1c742488462821f0cf419c80a102022e241998b83068e0cfc5238131071216742fc85ab0b4a2e2c5c785df190a0c4c5c685570aa627945c280eb05b2064c42082a30e86005c00d89750116030a050c33d06660ce45c18347067e291c098837d0c0e185405085af0b4a2e1c5c7839b098e131425d8b8512ea2e445c4865300f60654421890717c21b243658b950f221f5a050c4a5067a0ccc19c8b83067e291c09887df03620e1c18b83e7014220fc62d92fb1126059c2a2853b0a92))) (q (ReplayFast.packedGroup 6 0x2e3c0548b95027216940d884cb09822e145c485450ca6238c55c890b0ef604443eb8b790c8a00da05ac7e10362016c0b4810725f601d446d8ceb0a922792055c5a50362031c40892fb11b615142a48b8516ea2792054c33d067202445c782890b9a0cf4199833917061e2c1a4833f148e16943f0802d094a06c41c3831701422aec05480c70f8e24ec4718db10a7627940808b8c815317343c5834901521f1a048c7b9012102a62d784a5036224d449d92fb11c620242a2897509962e12048c33d005a024426386070c1e0cfc3de80a90b2a13dc034846081531ccc19e83390e562e4c016809109862e1432984c712ea0a0c25d8b890c0e129419f8a4703620ccc5c18387062e0df420e8097122a2e541a485d70d96028497c8abb059e0b5c16c8b811652279407c81e90591024619e83390e562e4c01686150c0e183c19f8a47070e0df45c385af0e66024426a8595012e2e5405485f30a8a15240508b8513ca2dd455d40a9867a0ccc19c8b8306920cfc5238b870b5e1f8401684a5036202a420f8b890bae4e22054c33d06721ccc6a0833317060d243958b93005a1854252833f148e06c418b838906fa24540d19337084a1d64667826917022e145bc82cf0ca61b3413c92f8812f35043eb4091867a0ce45c987e1005a185430384a50c1e0cfc52381b106662e0c18b837d171a14ec0488b950fae337c98486890dd61bb42cd8b8916f204b42e8834504f20284300818b157620ec4f287350635024629d87e1005a129419f833d0672291c0d8833317060d242e9814f270e194c3658b85097a2e22047c4bb171100b619c833d067e291c01685ab17160a2419e83330672023c5ca833f148e00b42d28b8f0b562e2c2d78b870bfa17c42ce831707120df40878abb0bc60c4c2a9855713ca025c0488b90812f0b645c28b830692194c0af830512220a0c13c893112ea2de497f808d278502463578d3d0e3a18f448a8c771a861172047c33d06720cfc523802d0b4a2e3c2d78b870b562e2c1c4837d0bc233243c885530aaa155c3eb8b85172627940478b910d5e060c69e408f86fa0cf419c833f148e16945c785e10f221f5c32286c90b562e2c2fd8653012e09e45bc80378dda2452016c03701521dcc19e833901222e2c29a808f172a035c0168b85016a2e4425a803701560cfc52381b106fa2e4c32980c511c61804449891b121620ec46880cf171a03543eb86c90e160dd43b640d5867e0cf419c8a4706662e0c3bd8791171e04e461a40cf867e0cf419c8a4706662e0c18b855113ca03240728811019e1e445c740c5867a0ce40478b95006e0cfc199837d018a1b243eb8791171e17242e78b8d157614840a881a6818b0cf419c802d170a02d45c88b930ca602440478b9501ae00dc055833f148e0ccc5c1831707120df40628b8d0aa2279406480e5019e1e445c785cb0265033e83681351226410c97d830102cd031619e8339170a2e4c3298535096a0df42e485d1171e2e243c887d70dea2de409b80cf1209024619e8339011e2e540168b85016a2e4425a803706fa33a42aa80d50aae2e345c9879113ca194c3eb86c9012e0f2c13c85d116f21bd45c4408f867a0ce405a8b91006e00b45c2808f062602442aa8b930ca604ea048c037011e0c4c19e8339005a2e1405a8b91096a02ac19f8a4706662e0c18b838906fa03145c986530121031629a81b10a9e15745c689e50192174c46e860112420a8c41d805302ce04b40988abb034e039c0898017003603144ba408f806e02ac19e8339005a2e1419f8a4706662e0c18b83890b8216f42db8b8717162e3c29f808e81230cf419c802d170a151401b80ab067e291c1998b83062e0e2404883130b8216dc5c3808f171d024619e833902760ccc5c18349005a2e142a280b5172212d401b80ab067e291c0d8831707120df40a78b8d0aa2279406481190bae2e241828135050609e4489897516f24bec048809902cd046616c81b111ba062c49082a30506014c08c8975002e03120a7c5d311c6246c3b4413b867a0ce40168b85016a2e4425a80370b7a33a41898b8d0aae174c1e589e482672e2c29a8b83148e2e3c09c8b85172212d40d889e5019209bc4088b8d106e4bec2a7890711b62e4c5f081370b9e15cc4ba80170dd1035619e8339005a2e1405a8b91096a00dc19f8a4706660c5c1c4837d19d2035206bc02d016a0d4a06acb8d0aae09bc4f240b5806e0cf419c8389016a2e5406a86db0dbe035c0d19374820303ec3fb40d78d56189a06ac38906fa1f5c3dd871c819f4d643b4408f895e06c409c878b157217346e88b890c0201d441d80d508c605a455d805b011e25d205ac7c3016a00dc19c80cf0c7e18ac6378ce90eb5033e1c4871f26ea1aac14d40b5871202d43de9374816b00dc3df8779062502ae19c833d0fc21f6c3ef8b91172a2e4c0548777071202ac38f93750d021b7c31340ab8cce1aac9ba40a98f7e0c4a01bc33d067200b45c2833f148e0ccc5c183170712180c30283a1006e2e1c05a80a90fc21f6c5c88b950bde317c2f08b89171e053c20a8d671a861082054c4af0742171c0d88dd10c0201d406a84631576178c2f785ed171e2e545c4878b0b4100de19c833d06662e0c19f8a47074218142e38603005a2e140d88389006e25d40548abb068e02ac49e80b5019e180425484b51712) (q (ReplayFast.packedGroup 6 0xb0c5e241958f9a1a1c18f8b350e2a34f20c5c2e9043906261f086a118d1060e353802482d71dbc013416982d20f7468c4169994e445a0b3c14d167a05420b1c16d1392003459e814c82bf14340aecd63074d053e1ef81f3182904ee236821e827307d40e24137915621441e18209074904ce1ee8132826b11a44ca413387c63b42087c58f021e1372098c52d18a21c1a095c0bd00d5049e27c8d86823314a429690ae822713ec6c341118d5a037a087c6230b1e334426d41078aa2037a082c3e303f61d44259410180fa009207ec16d1bb903ee2c684da81f3174c3e340d7800606aa06ac24b256e0912067c7cd0d0e1be2064c68b0af5031616581d9057d02de25b8dc4816b06cc2d580cb0ff50076462801d0cae076a058c5db010a1b4464440ab8956351a054c34b0bb2065a052c37d071209b2050d37d050a0df413640999e1e0bfc790409189e2136a047c7230e4e440a046c32b064d01be0d885b10f520be201bc2950ce2288201ac3fd268500b600182f280370cf419c8333067e0e1c18b8b83148e06c401684a50c2a00dc5c585ab0156006c4ba84cd099613042638b91170a2e245c387e1073e01bc06380c9024e04ac05a8017006a237c59487450cae0fa2037c33d067200b400d897509962e1401b8b8b098e2e1c1cf84cd17221f842608317070e0ccc5c1833f148e02ac2d58607094a183c0d8806f0c02237441d88c702ce2044273812d171e133c2cb85990f261092037c33d067200b400d897509822e242658b85099a2e4419f8a47006e2e2c2d58607094a06c41998b83062e0df42eb85d10b9617645ca8b8d171e2aec3c887490eae1f5c5c98b810d920b3c329834302be4be4489827925f62de40b3808d0131006e01b802d06720cf419f8a4706662e0c1c3831706fa029400d85f700de2e1426184bd09922e1c5c48b9100b620242eb85d1050620dc5ca8b8d192a1d240c78757172601d45c082cf01320d0c48f406f86fa0c5c1c3833f06720cf41998b83005a00dc052801b148e02ac5c585ab00de02640b3883526b2231c0488b9101422e2425d808e81430ce419e85d70ba217645ca8b8d15761d240828b9317020b3c0af4091862e0cfc19e8339148e00dc5c585ab066600b4052837d170601bc04c8167106a231c1c380ab098a023e5c3839f09d501be1be8317070e0cfc19c833d06662e0c0168037014a006c2fb8607094a183c52381b100ea01bc5c485d70ba2172c5ca8b8d171e1e443a487570fae2e4c5c086c9059e0d0c0478b91098a1b9c5c38b9f16f2016c2cd8277025a247a047c2830ca64be2037c4bb097e2e1c5c8805b01fa202200dca4701562e2c2d58607094a183c0d8801b01ca01bc5c887e11242224c300805b118220ec5c381671022130c096813101322e3c5c28abb00ea069c07d9381171a104c04783bd08f501be04e8a47171616ac25284c9098a2e145c3806f073e016c49083b319ed006e52380ab171616ac30a80a10256279404887e119822e4400d84c91709024630a84a503622484300805b10762e1c0b384c301322e1403a80911b4102865238b8b0b5612940d8801701522e443f088df0c02325441d84b90142059a054c09d1716291c26484c5170a0ecc5c3806f073e016c77e40a5813a0df418b83871706291c0558b8b0b56185425281b1018e0324093812b002e02945c884c9097e13145c283b317122e1c037839f016a016c67b80a90c01029606483870c2a031c0958017024e039c1be8317170602ac5c585ab094a06c43f080b100b62e1c26184bb170a2e2405a889311be316c4658745014a2aec07d8b8d077a0f942708512816b17442ec8b8d01f62aea058c2830fc22e2c2d58607094a183c0d880a9016e180440592fb02d204b4098813901322aec5c780fb171a4e042e88483171102ae5c585ab0c2a17cc29f85410a8614dc5c28b9313ca2e3426184bd099613243a48b87171225d45c88b9506921b2c055815d101204c40638101157502ae12f8830806f00b419e8339006e2e442648b8512320cfc19e8339148e00b401b8b91098a2e1c2d784bf171213344ba84c9170a181c25281b1062e0df405580c7101220ec05886010726175c2e58b8d172a2e3c3c886d51b5502c619e83390fbe0a22055c33f067a0ce4523802d006e2e442628b870b5e13344ba805b097e2e242648b850c2a1294307833317060e1c18b837d012202a445f80ab11660e741f28233077a2e3c5c684d511a502ae1be831706720cf41998b83067e291c01684a5006e2e442668975098a2e1c02d85af070e18542648b85012202a425f8b890c1e06c4285872b17261f7c30083930b962e3426a8b8e815320ec40981690162028603a80988123005c00d812b13c900de19e833901222e3c016803709762e242e584c3170a131c4ba833f148e16943f08607094a06c41be872b1726151432988e312162f8436486cb172a1ee43eb4037867a0ccc19c8b83067e291c0488b8f0272169401684a5062e0df45c380370b92172c2e78b8d17122aec26084bd12ea2e1402d828302d2041c41b8075192a21f405b801b13c900de19e8339170e0ccc5c1833f148e02445c781390b4a1f840168615094a06c41c383170e562e4c0508abb015600dc4ba805b016a05a49af8b8c806f0df419c833d06662e0c19f8a47005a129430387e10122) (ReplayFast.packedGroup 6 0x56c1cb85a100f2032c0a3807a8293026c07681930292185c0ab8ef1047701447764193832628249b489cc832715c40658c7e80f30e5c2d080cb145e255403c8a5280f7288c03d894e82930e5c06585a0828f0e5c2d0808500fa032c4a540af9d62012472f40ab8c621ed439d8683015602bc3cd40f98a6e16da055c6310d06189c07c80ab06160a34142823b047a18c43da873b0ee61a0c35e8421066a0b9c347877b0e8e192c3a7874d081a101c2e7857f028e09dc096845f0566129406381491922319464e856f0a7e0efa0a4c1af064a290453f8a8914ce2a4454c8a57153a0b2c29f85d906961b3c12c40f981560c2c11e86310f6a1cec3b986830d7a1a3c3bd89a90e8e192c3a6840d080e173c2bf8149028e09dc22f8b15160228cc58c8af5162e2c2c25287e10bae14fc03740ab8c621ed439d86830b9e02bc210830b066a18c43da873b05ce08ec15980c71b0e04b4147828d050a09cc3b986830d7a1a3c3bd840d0b5e15fc2c58147062609dc1cd84a501561d3c31340ab8ba214dc0c980ab06e612a41a680f9126a24e469888c30b522be45668b0712de01f4368847c815714dc0d785d501de16dc6088b3f18362f1c614898f185e0ef436880790cae02aa0c9c537032612a40d785d50b6e306c5e3834f185d12a62548a268327064c1b9834d01f2174c29b8935126e34c446685170b522be41de8b068b5316a43d54373964e0c9451e41938a6e06bc2ea834b0b6e064c0588c5b0b5625fc1b988928ba317442ea85db01de0d2c0c98841108a220c49d80f916ce03145f945db94ca0c9461045d194620c9458845b78fba16a42db45cf86160e046c645cd85ce0bdc13f835b0ec9172e148871e880f101c2618dce8b931c9c7a645bd8e4e43d22dcc33504860aca2dbc8db1a621eaa144c537051107661b28032803b0b2c0ec801c8b631a0c3da829107a235ac17b45af8d061ed43cd840d0b6a178c0a485968b4b16d42ee8312880f156420345a186a2168457f807917c9168603d807d158d0d464d3835113150e5e4758947128202144a2415b9f2a01447c840ed82b60e5c07780ed136d16768098051202902c65468aa91476296c535834d016115ee10d885f05650c2e34186310c4e1a0c31887b50e760c2c2b9c7470f3515c606580ea861718c43da873b0ae21dcc18544a995b62b6457085d109521f74037430b871616d4210832d0c621ed439d86830d7e197c26283130c8a162c18545718d0618c4057840c89d70b2c275456f8b5616a454d430b86161c7a2adc7cf08190c2e1c0830a8aab351462583528a93192c65e44bd85860b0417b43698c66111434b83690979151e3c78cac88ff121c23f83130aaa076a25ec3b9076a12f427f425b84b60b3a2a2c3d309ad15060ac802b16f914ee0289086891b181c344848c8a730f7465f4535857237ba293c2f70522061a190c58911290aee0b68068856f163c211848708fe136c26e81670a9616fc189427b8e4e3f3a0c7c80125824aec013810b1ab500960fc83e10a221d2c33f88a305760adc40092c111c2009463481c50cb609ec0c783211a2913a63da8637076a0e2c41986bc85a31c8c7a9413d8f6a335208ac1bb0d16163443940cd819a0b44274813d022903ae07580ed15b914863938eca8a2748cc391922a891b123459a434f869e02c227cc4f911ca0f8c1ef917889f33a348b781f9227d13ae3ed8d1689cf17442e98b6086a326ac4b48949131a0d4407480b089a307cc0fa8eb0897312e463a8ea2897307cc0fa8ee4896b456c393916c8513032c14444b383b221da258c5d316b112be2e086a50f8112b62a684c30a4a35142e08312892f181c30a8532892727f49ef8564890b1e4c6dc447b887a0c4a231c7271d5d087e34588611b6a4b4425e821e884318c4693441f83ea25aa20ac7710c4618941a9867b052a0852206c6831b110ff6342846687db3a9c3928eb687d318f438743e788fe31721f2c2b10de63694706874087971d843ae835b19c90f26316805481bb05b406e43a180d616e4036439f8486114c1c543938c7213dc595885f0e7615641cd437b8c421d021bcc37f070e0c321bbc3b706a6131463b43558236189c325840e86930f740af856484fb120c212415d869236dc13e8cc702ba14341aa415d836609f466381b5069236dc1ef80231006226c0ae427d9b5e09f44358dcb0096370c24a869482bb21ac0ae8dca86eb17a459e435587be0d521a4c63710d6372c27b834886d716146f3434990d6372c1a487071a7d0d560d981b5078a1dbc0114349836606bc1db83d9103e21ac6e5850d09b10d1e1ec821a868b24243b043438926121219ec2071b490cce31f862b18090c9e400881a8637200c44d89a4862f1dbc3d8411182222eba182c64d256d0bfe3f484dc85eb182c179c35506be052a16ccd5d06c6052a16bc7271c890b3e23b8bbc859b1a0431a8bdf089a090c5be8491081a1b0215fc051009a2b9a144c2cd01da045213fc32d07d909de2ef84bb062509be3b8862b0c7e26ec1e48cc484d315546af42618e4a485a12fc63f185908ce1f08990843f1a2c63b83ab0b0e109a067c645019d07a631d81d503a20a7c0f880d31322137c60741db89b613642ba851b062506b62f48cba835305045ef85df089a1aa431981ad16aa154c9b98312820304040ee41a78582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c68288257205902be1ae867681571c9c8c540a9940a117a049cea700863912046c501003101e6248899480df0d7c3b2405b8e4e4a2a01ec0511e8d007e3938edc80331ed431886830e760c2c00c8291003e189c32f86e0803f10841858019052218c43da873b05ce0cd417b80ab04fe0d6401e801f099a016c32f8df680b70064210830b052218c43da873b05ce0cd417b80ab04fe0d6401e801f06b61a0c03c882d1a8a171201ec42106160cd431887b50e760b9c00c829105ee02ac1ad868300f219b401e8a20803f0c2c00c863108420cd43da873b05ce0a4417b80ab06b61a0c03c803d0f6a1a0c210830b066a18c439d82e700320a4417b8079003e02c404d80ab06b610341a085b10d661a3c3bd871f0c1e12943039337277a01bc313874d015216e4335808d138e042404980af0166016c05a87c50f8e1b4425840b596da2ddc27380f880b72cbc51f805b12e102ce78280491dd102c6210830b066a18c43da873b05ce006414882f701560d6c206865f0cf102ae34187b51ad501e61b283570f35007e18580190c62108419a87b50e760b9c14882f7003e1f4c01ec6451059007e18580190d6618c41d88421066a1ed439d82e705220bdc2d886830c4e197c38f860f0c0e1f44325874d0f36103405485b90cd60234084842500f216740a381f1007a0e5c0238613003e05a473d40a9866a0ac426c824517be165a00fc01f0c2500663da8d450031023617880030cc902163cf85e10f3501ee25d827718be1032037c1af036a2592018c35700650076777800b1e6100663da86830c621af4210830b066a1cec17393370ee6032c05582f70fa21e6c206830904fe35741ac85b504ee222c06793bd0032165c1cd845b06261c1c2a4857b048a035426382b10e9a0bc401e8079028e16741cb80470c2605a480d4019884218c43da873b05ce0c2c34193370d7a1dcc06580ab277a0cd417b87d10f360c24445840d0b6a09dc1ac8d5d04fe0d04347877b0b8e177400c807b011a0074037808501ce0bc417682b1002e0914032803101521f1c49c8c95120e02c457c88c5164502c60778bc7182202dc4c740a9985e03bc59340858a6e02c40d885ab015202cc5938c03195602143f084ab105102ce3ed87c7126e24ec466884511c6145c23584ab032e2c8a054cc1b191a2fac3e38885018901be29b85a9124624c462d888111961f1c054806f035e03bc0cb85b70a2e03142358bec80df1f7451e8b2500de2c22054c7dd183a29b40378c2a803b0cd417382f70682007407380a90b52248c4988c5b0f8e320c58c8bf7010a065a054cbf5162e32741a78c80803b0cd417882ed018e0ac4122805300ca00c405489ad17ea319464c8c2505060072054c5a9061e24ac5448a5712b228cc53f8c95010a09d425b80b2811b0cd417382f7068202d40548b0b1922323c60f8a91035e1f74046828105960cac6b440b5816a0b2c06087c7152a2fcc64b8c930656031444181b118cd030649a89371a62220c0628a5505f22fc205acc2315ba2f0c1a78c1681530cd417382f70682039c17880c7056209140298065015229941878c20815303bc165896914622c44587828311b101ee03d8b6316762ac4077809280f701ec3e38935127634c442285a916d62cfc55b8b1d16be03bc054407b96da2ddc5b08b73148a14dc3ee806f895601ba00cc4210c621ed439d830b066a0b9c34186bd0ee6032c05582f70fa210343cd83090bba171c3039337277a222c2da827706b2357413f83410d1e1dec03d8019012602bc3e38b6d13c22ddc5b08b730a7a06cc07540af926a24dc69882a30b522dac05889df05122cfa049cb6715622ccc1a78b5680331dec05781b30126005c00f801906aa27644ce899b1342267c0ad835081270b5405a80c1022e209449887c715c6024c56740c18a7a150c58540b585aa02d40608bd5126e0a8c08b853d0a8631fa060c2d519062fb460e853d012502d616a80c1016a02140cb88410546220c08b80c50a7a150c60f40b594ba300c5f98bff0fba150c25580b481832f541a789370546045c29e854317dd02be05789b7137226fc1a789c4815f03b405789ed14260d3c4e740af836216ac05780e9018214dc50b834f13dd03b60d88a0d141e27ac4f98a0b06561b3413a84ea81d312ac50c834f13e103062db83bf143902be0c989d080f7108431887b50e760c2c19a82e70d061af43b980cb01560bdc3e8840d0f360c242ee85cd0c96171c3038d5d019e222c2da827706b209fc1a093370d1e1dec07681b100f61ae403280c1002e4ccc22f8075138e0e7405780e90292050c0c9c9d713aa27340adc4ab01f1052650b8a1513ee27bc50482790d9e12ca0a1c0ef0a6e27cc4fd89f901d712ac2db40e993ea284407789ce815f0b540a180eb161603a460f407b8616108419a86310f6a1cec17382f70d061e6c184888b06b209fc076840d0b6a09dc6ae809b02920e5c05781cb02b2271c22f83b7073a103c00b807a815f091410b8459138e101c01e861309f2007c5dc80ae8293108431887b50e760b9c341879b1aba0c2c19a82f706b20c24445827f01be051e04d81090b7201e47c380511f01032e21f84490626161c2ad40ab86160e0431887b50e761dcc34186bd0156115422783130f9e1e6c206858b1b1901ee1cb85a105aa050a03cc09b0292) (ReplayFast.packedGroup 6 0x12c0058f9a8a8711b412b84b88a7f089c1d284df085600640dd90d1085a432a232c1df07ba119200dc01b16b914f626a86fe815b02b429e929108de4a0a29ec47708e649ca29bc7271fe503a62ee80e88a671c9c7c943318662054a298c38107120c32297c32d0619147e3928e608a2f014474f44f980a24702278c051245113ae15c82fe89cf1c9484e44d79f22011c83a42ffa5b6077a0d2c1a505fd1326277847e845708b41158f5688b311642848b54897f136c66884dc89730f849718a96896f19243bf44b3809a013c8f344b18096481a255c0451dd912a67d380411de51296025804923fd126638d8295194904966fe8124891b192c3ad828909b912263428796890318dc27e92d088ff076c2c084da876312fc34b438d8c6e13dc666838d07610cae241832a88fb1b246c5825d0ad50ade2c7842325560ada23dc7950b3502462ba809088d74b4c13c44278546109a22fc689084a109c24082a288930dec224873a87fb1c141fe4339857a1f0419c8c9a88af4014382900288930ce43e040978bde025a21fc4f709ad10e6325847f137510861468c4e856f122c15b42f18626101c178862d081d104631b84f719c6101c4ee83b685e313c4178440789e231e2193cd21064e26421feca9707f72dbc1c143eb87d60eda1fac3fb0625087e31b821e87cf110c23d43d787ae1a143f9842487af1a14224843f0b4a19a202fc05f07610ef622783fb10790ed62c78478832b0ef404f8195076a352a1dfc80513210ef604f8195001a32ca1dac723013d0ece21a832887574a7c392924086530ca41d2409f86de027a1bbc7251fbd0dbe34481a2813f0dbc006893f06de001c006809f1cba0124757409f813e1a243238489084a10ac1f18a7b11362154473837706de004c57e8d0286ef2a5c630838285cf2eb453d42a38b020b9a04fc4890c8e00341518bdf06ee0ecc1d58445087e3fb47af9263076a004c1eb91b7000e0f647658411013e07e42ac843917510ed615183ab0a3e14bc1b9c44906e50ece1d986890912302c21285810aea10fc189851909b10ece24486470d12364460584250ad216041b9c43f06250a8e151836f89121a2421284890c8e14a41eb84c3181616040c981da8547122460583ab0912191c34485b506e616241d983e706de0a8c18943b3801a250c7f64373875616d40ca8647001a16642f0848d06e644240238fec875712243448424832b12240ca43978e4e3e7a1c9c049009a3e9a1c1c1f90cb50b2e7538e5504aa3a620e2c1f30389065634484250f060b2c0ca43778c520e0a1b9c3ef0c5a0edc34484890931080e100820305ed0dc610082030c7231ec1b2c2af05ed0d46228806c868b1ee439e433f9486457a0fec04d1e41062613c8bdd195105ee455885102be0f12072c1fb07c2262465440db81b62a1a066c50d0689009e50f839706e218c40138f3706ee0d441f181fd03f603345f488530516063c78040cd85323d5a01ec0570311009e318803d06e6039401e839706e20ddc1a883e303fa07ec1c98bcf09b2143465493e31146200495d802714f6169c06640e58c620e5c1b8837703fa3d5c1508f0109f62afa01ec351072e0dc40fe81fb0c6200f426f878d1e0213ec48b403d872e0dc41bb829f06a20f8c0fe81fb0c62004c7b483651146200495d88e11686009c53d865d1e02042c215876701ca1cfc19f823702f62bbc01e8f6e86cb0e5c1b883511952298c2868364872f18c448b8631000e3da47ab863106a20f743928f7d075614349f184df092a361c1cb43ab8c62354445b83979e3a013c7b743958532077a1bbc1fd06a218c429884df06ee3dd41c9c631105d0dde0fe82791096229431884d90a1a32a42948f6886e73c240088f6886e318c4726436589b22f3a1acc4d909ba18fc31581a304be01743b884ef0db63324201867486ab178412f435186a229440288a5e86a3289452f804d1386043c3938a58869f15442d2434d8b7630641d583fd0851078626385a480cb019445840838a9a14ca040c44d173d01fe03f8cfd01061f9a03fc07f115a02041e3407fa5ba01fc0f0434b99e6109c2248312868315a42a9832b891e0c4a192c4ef0a36135a187c68b26290c2e2238b9e8607014417cc0491fb90bc622b83b285d72a0490e40d98c76036468982a726260eda088c11101c50b9e2ba831285b310b495783a509be0f642aa42d589be006202ec77104be1d841b0805c8597191c3bf42a38a3e0f5a0e6c71303990a262a98cc881330c0c04c8f3b06023d2a142cef304563ee2141c0f310b20782140c7710c5618fc0c3867b0992102213cc1fb038909de1c082d884eb188c30c427399e2006212cc50118f909160df84b8819b150c06641958c8a065210bc2eb1b3107965db8c4c836718ac6624037806e326a0d8c2b106e106be3198394832f18ac63741938aa62aaa0aec15d1b79056e1f983f482931dc4315873b067231ba0a3c63f03ca07ba0a1c7610bce1d7208bc459048600dc1264039899600e46954037837a18ec5aa82870e6e1b0c3628681006d041e1f081f902d632a207cd39f03b903be2c18793072503b61da863f06ee0d4c3b886071a9a380a075c04d00a24482074c54f062503560288fb0819f01348ca40cb8e4e4692062c7272189030616d875c816f01447ea40b58a96041a059c2c5092d)) (q (ReplayFast.packedGroup 6 0x2c37845d58a1a32a22e9c4d90e5e1f620b0c1611609174631b93088897215445287cd0d0e077c0ee82b504a24c14500870082c3112c0b045cf8c6e189c3ad87cf0f1e31dc39d45cd8e4a3eb2242c3250ee612122e3c3e106ab11b43fa416182c20d5408045c5a1fe2ed473c435983460d642848149095e3512159c76f1321030631680550ee213dc0a48d45032e0acc2a380c08b73043409289da8b6f1c9487a45b1a2661c9487e45af97620e0a2d5ce850e4a39e22d0d1370e4a43fa2c1c3df051515c60fa85708af707d487390f10ae30f7423683c300ae1fac451416182c20404028855a8ad7447439290f68ab743cc39290e2893313ec38344658a52017434d416182c2112e55a8100872b1c9c87141618202058453c431f87ba27f4952889b08d2239c381831e85c31c1411686a282c3058487280510201058608082e117b611940b089a909321f343118c2703ea0e542168afb0ea24a94429846908950e560fa911907ba05ec87f884f10b60e5409c4161a606189c3418499221a4414885910f02c2439224cc499085a309c0fa855b045a304c35183dd0e0a446a2add0e721e2128e23692a4893344c489a911921de11ee236825700ae26d2232c101001a1bc2170c10105c229e221dc89b11ea0b6220ac29f18c50b8631581010aee4c0c170805115e2439487390f1085a11b44798e77009600047ce43eb8c56046c27d93070f263512170c62b02361dc4008852904be1d843e8878f05c20b221edc80309450d66284935082c31c14236825702c10d560f68a78860b13dc1f583da85c718ac33d427987c609e40fd829f1be50b1e897872521f50afe32687610286003c24b8083140900ee158821b0076089a14ec63b056214240cb83e4820f144408342758c7e1dc40d184151c060dfc16e82e302861d7413a8c630a8e1f5a113c50901c10406080872721f108961c3931682030a7487c843b0c721c94893930d224a441c2329113044e44841ee8101223e089426c84df178211dc2b542278202447c112813186b21372080d11f044a3334112911f020204c483c8e7f08ca444c88383df044e102c2d5901d021a448487c843b0c721c948938305261a448c87491250e0a13647038a0309320afa113d11f044a040421d8465040e11ea098c64d0e0e0b1c09884dd0eca089c31341019cfe0a7408042278bc2156a080d11f044a168486d810120f2441c87c843b044a119488f85710af504062329113220e0f7c88f843b044a1c1c26e84df06aa44840fc82271782226c4018855020200247d24355825e097c1aa855b8f2a367221dc55b21f2447c865822508ca444c26c84df0b5e44842d5901d0542160c21d800521b516be112911f09ba0d642adce7f21f2447c865822508ca444c26c84df0b5640741508583095a10c445090db1032003c2ad45aba23e08945d7435986b216a60d1879504bd16865d7901c895b0f7c1d34403800a081c0f6828081cb03946368188844b0894874804900163e921e4c4df27c508961129107053b07b488f4225a1f2100c1e4912108ca444c86d850d07ba15946b2867f10ba22a486581f110f6064414f829d044a43a2201d0db223e100c87c4107821a041a1e4c3c921b5100e15c852d20f107166358bdd03890f2631f911f0792432c201910709ee2cac256885e88071194286911f0a3643e429690790572100c889807f0ad5100e1ce91131cfe0a041ef81f10cfd0f2688f850d0a5a146c292907921f20ae4201910709ee0f2467c901d19f639fa201c7710c56447c2329113014e39fc2d084fb09e640741898cf50806335a2d0c7710c5635140cb829f12d61c940f891270cf61edc2b7c40306250efe1df885a88cb447c23281ed220d119600985a10ade436c32584648b4b36145f44465a1f21c9489389a918a6449423290e88b4343e4865856f2242447c00990db0a522ebc80e89ff002241e22cec227175a2a5a2ccc815103515be2b7801321b515be0eb911f0ade432c00885290b3115be88f85290add160e66691068adf001c73f911f002241e45d780130add15ee1ce82b917d2448400b81df03e211ee0d1825f05021834302847b064915c683c90db10b615c42bd8def224218fc2c145998c82160e3b8825f0ec20d8468382c88ae322ac2868c6b0a52444a2b7d01d21b607cc2bd857110a64b042b7457b857243e22b8c1f303bd15be4be90f88ab7034c83c4465a246448412b85511cfe11942ad9113059e15ae0008fa48ab7095c2a880071cfd11961ee84648aa30f8c1fe4465800e444a1f4c7cd07d1076e2a890cb0ab6434c0ed84648ab729a42088e75145a156c86483dd0c62434400080051f3643042b4c25d059d15465348569082239d20edc56b0b02076c7cd8b9f218615442b084c9027d076e2b585750b0200fc7858561062613bc0ed456b8c4612fa2b4c04b00023e6a2adca690822001c73a43f587fe0fd22aac7252189153e28687671312159229fc50d199910462088465818a4332208d0c50e4a435420890c103f214fc2a7907300221c1c45b8ccd2192137c86590c707c22f04232846d056a4c14869454f975e405c29a8ccd218d14fe0fc850d0a5a14a483990c9057226c2208d0c50e4a43542a7850d0a52146c29290c907c232a445192bb0a7e431c20890c30aa3010c785454fa18a1c9486a88b72196) (q (ReplayFast.packedGroup 6 0x111c14c42d78b2626545778609091648ac215846911e6000475f429980863d4a0b1c495025a018c87d409f892a058c09680630d160b5c1e68fa7132a2bbc57984690856111c8028fcf1fda08b404f8ff3254a068c801409f83ae027c803800708fa39740f98deb0532070a1e6c063025a058c4948aef088e250c031812d02c624a40248aef085626542348af30d160f348fa92a5072d0f3690581d7013e483423e8a77072f068c90442d7929a3f7a0b1c06305ae2bbc2c989950c1208ac0b142d7825a018c24a82d6872b010c7b943418bf6482216bcf19007e3e9a115c04900863bca0b1cfcf007e3d0a031c22b0682265457784690856111c0318163072a01e400482d72296456c8b886ab20fd0b5e00082d6872b1c9c031865513050b5e39388f31d15058e0318341132a0b5c031822b06822bbc2238163229601247da41638e4e018c1a0822b13062bcc7d9916522ba09540ca80070a3a459c745855122c5018e115834115de111c4ca846915e61a2c031816300f20e544d787272446489412b8a77034648821cacaef08562654234868b11e64a9400087270cb1058e57784470856265423481630d160e5439392a50092068c7f04395a54a1aa20b1c397135d018e115834100c62654245807915e600042fe8727245e3aec918822d08cd018e115834115de111c1ca806302c60e5e393867a82c726542c9868b0bee121c00381631b520e5c39380491f263e0c3d08fe0872f1c9c03bc0491ca9018e115834115de111c4d7839506822bbc2c9899504561a2c0eb85fd032a121c003826b02ce018c1e68ba103e636a4305821907c62cb44b9807709a10e5600885f6868319dc1a08397000239d434584110346433a1a0c22b043e19dc11583970c0216f41a0839489d70f7c2f8434180020eec34585fb02d204dc42783410e4e1714040910086830d041ef84ea8c030e5c33b800d17a50e5e351867700920e5a2f8c13703e6194c42d85c984420772275c13703e617c2233c1f3196a4b7c6fa4253a1ee0654880422b8456094c300846709d6265403c800908d217240218f2b0d563c0a2e4c0431e49119e115898284a718041158253132a0b5e24587e484a718041158677001a4322115c60105ae13ac5778079088a119c34580430f0a1c9c1158f5504a63d62233c97905ae13ac57784450856180403c868b0f0a2dec39391dd08ce4782275c6770d46010c9b643418e4e39e216bc6010d4e265457784690682000416b84eb00861722275c00108d2475475481f30012423c28884ea85af10ac47986af00860b5a357c42b11e62e82355c2570d291aa62fd860a86831a9c300899509160d043538601132a122c02185fc8d4f180433b868b0d4e3c4c0068f151e1e000472083df03e6194c09b822d10b6009c6fa930d1e3d1a9e02186a28d4b4b4c49346a38cee0e52350c9790e4e0124777469585721444553468180863d3a300c7270c0119ee0248fd88c03180433cc04900863bba300c6011f8d0e0e1f083828cef1c9c096889c8ce30f7c09b465fa29219560248fb28bdf192c152418f80924532096c6550bde032433a86710caa17bc064818f025a1a2c32f84810f59197e00481a30002197c1ef8137009a216c9048903212919c632a85ef019219c433ac58d064919c60c78bfa8cd7095c53b40c98d16032421284290b0e04fa064c48f065604fc06446678f0648322f7c18f092a17ba32fc04d1d5d11c6238865c8cb3068c760418f8e4e19543458667025a19ac32f8659009a14448ea80011d4e07cc1ef8c6b031e228a335c659009a1992334c0471f8d197e32a821f0cbd199e1c293148cbf04b432c85fb0cbe264c000804d0cca1f8c3868eb08ccb0024846465f809a40aa32dcf8b009240d232cc047111d195e0d18f548c5318a408d46558082195402684951e851956020804d12f1194e1ef8cb5026e213a311c68b088a13a230cc58d2635185e63593df0959184e986929a8c23143426f870888971914225460b8e4e4772300c03f1e7517ee34581a288cf07d423345f190b637d2096c04d025914763208d76825b17c4096800d008e13463938fc687ef010402680471dd908f611683f6825b04b42fd86011b0208f40eb800104320c3c02682a50002102c34591f71d5613448f283e30a3a158424887868c0308f44d445fd8e4e475a2fdc68b047a1b622fcc0491fb50d063938f4e847b08f4096c12d00822b2c79f423d847a01342fc423d8d1636041a087a50c7e1a2c6c083410d92075c0008219081601343458eab09a247dc1f1823d0a3b368c5a78b7f0a3a1c621c2c341070917e632291fa8bef1c9c2f9cfdb0092475a1c2c62114fa111c1c288608683188453e92d110c201841a0423d889a08f45ef4467846223b211ec7b50716344411e86e080f7163434581bb085233cc192807b0c061edc59087530f3101ee03d84668be312543d7800d0bdf01343f745e98092401a2f3c10100aa2ad453c45b78a1200622bdc5b72221124e286842d092501562f381610202315c2bd8c2700a217bc028862121ca438c02a901913fe41d400486f08af717a4028857b0bdf193486b457b8776309c322857a8bd3192c57d45e78c7e05822efc3df0f620a2c45142c7808a0144787408f811e0b1a2edc63700a917662e68f9e8aab155486a45d7914a1ec20b0c1610202) (ReplayFast.packedGroup 6 0x1c9c041c06301062bda0aec3f90625020e0a7810302ba0024006800100c605ac02880630182040c000800d0012075c0218f5102da1af431f877104ea020c1fc85ce82d73a9c8ec91d7211a07cc0b5839d0d0e13aa0b5c5110c5a0e748f0846d09d60bfc3128771056a14243ae85470e7505760a7815d00a2040c031877b09c61abc3c282d91a6d05768ed814f0206002437080010c120e740eb815d03e640ac8468511021a13ac343827523c20f640b592a882bb1aac081414f80c614540ae828b079e053c3938394829f0304081806307d21c9c02881f3001a47d41ef80451e86060c215814f074a0a7c44d83db01b90fa639391ff001a49c41ef80431eda060c367842b0442322a1e7c3cf0e4e014475743cf8e4e3b52145c28b00c60baa145c15d0a2a018c57b80c105160fa420b8051079d060e0f9816d0efa01ac114809d030632d21e7c103082a002484685110eaa0f3c0e24417820601442d34415808a3cea1f4c28b00c61b5c8ec82d924721ed400c84df082a10c216cc1f3045a32d4411884b04ae112c91d428b85161b6a0aec51500c6057433b82d9072b2a2c92c42d980c60b641ca83e90dd20a842ef8417029d0fa682d91ff1c36385c15085df1bd611a4219825707d10b660818063072a07cc37386eb12fa213c426805110a223a48fa86410aee0b62375c06302061b9c374c05120651b9e00692708cef05742e4c06315ed0e5675780511da90576393815d1502018c1ca415d8a2a19dc0ae8727051601440f9902b09c2177c256846d1136112c8f0428b80a23a9a0aec72700c6057482084e10db607cc1ef828b086e214c2e446db80c63af233bc6770db51b862d381028db71c9c36bc10300c6138a365c45b0d7b162c0d0814c879f137c1e746778206014439385a7801a475a28ac0010205138e006922882bb17c48ec40c182ba1b2c31f80c08967010c7b6415d82ba018c2f380630965057603185e7009e1b2c35e867700c6179c08183bb00020134549815d1b8e3ab431f857715da10cc1f59030886707cc2ef82a119ea053c21881c5057210cc2d384e30a291b560268a4c8da722ac428848718d51b4626c850d18d5120e23684831be91b3e1ef81f31bd6077414f8df310b51b2e33b80631626179a16cc2d924151b0e03186c1809e179a35ec0630bce013c03185e70206013435cc00d23e51ace031804d0bcd19de39380630bce013433b46af80023af2355c0011d4d1aa60008e6c8d4f18ac20080ec85670acc3a5467780c6179c027860980c64762268d201206227fc849412d86ea416a081c60902061344031812d0bce1c9c33b805106ea3fe233bc3751f9d19ae0288ff08c5301447fc46098092040c031812d0bce1824025837523fd12ae8fa837589ee361a081c4d100c604b42f38375095601447f5866b1fe2040c7fd87270cee3fe2081c7271ff235446c3850d09be010c77881031f0e0a840e28e5b000618a47ca46a38f6a318a335c72702ca3fe2255c37509563f242688063025a179c33587271f9e3f4433bcd510c22361a335c063025a179c304866a8cb326d480144ab8cb20dd47e484d100c604b42f386090cd612ac7e78d511b0e040c28684df1f020a842188e5300063e44314c2b919ea07c431493e28cd73f2c0b28fce8cb30dd40318fcc86eb01241ba43e9a5120fa4945437580c60dd4329c04b23cd0dd602583748c530f6461b4601a0660594817437580c604b42f384d106ea0a8439391ff1aa214343008ead038a05948f94601800e000c8f99093057201fa1bac60100c604b42f38609206247fc081c16d0b22354418889c902060dd2304c72709a118060248063007e012c7a045f78d0618a22f8c72723fd174e39390648b8b4c3476245bd80a23f72275c78523a913462688cdd009613460318fdd00c62b4a1ccc63f0731122e3938ff8890f14346b184ac82b7056c2a44483a5aa1ec2233c5290ba50c163168304882314345d743cda16e240c94843998ee2097c1cc875c872b1c9c90e43418d0e1742170c6870da508c6912922103ea112a096c063008e013c096416380a23f22096c04d1f99027e32589a880c7125404f806302c608c41a082e1025a461c1ca90cd132a01e457984690012462c8c490830e0a1b5a1cac04d02c50d06031809f02c60c8e0248fb885c3027c03191608463058c04f806300863c9a0b1c09f00c64542096c65100c6027c3458a290235027e031809f025a2654577859300f211a4245842b0c12058c118844715e617ec170926724ca19ac93142e185c24a9447980011db90b8693d927f24fa07d4170423182c604b42c9899515de182404f846900f2018c11885fb06820c8c1ca8f771ee619ac7ba43958086058a1a0c0431ebd08c60b1812d0b26265457786090856027c245846900c617ec11892a5072908c60218f6682c704b42c9899515de1824215809f091611a403191f502c6111c8f488f300023aba0b1c09f025a26542c98aef0c12018c241848f02c63d0c1a091e90646482c0048231212a0ae46bf81c3241207cc63b8cf91d5d0d0604f812d132a122c2c98aef0c12018c8fa842b08d24a941a042d78b1a0c94064412d892a027c096806305ae442487580431e32120406442d7813e04b4031868b21d6003488a84eb00023a020b1c09f00c6058c4ca8aef0b2618248ed82d7243e)))) (q (q (ReplayFast.packedGroup 6 0x14a426c800709be3af42ce8127246d1126201834d083e0d342018013089214a426c800709be1c941a691c9252e3b6c12e859d024e4a4a224c72524c110e63929184886301248a744279fba107e3929000882f4204012908a880712541a68013020605941f4c04700a9040e7e081031f6d0f9614986b6869b0d340258cdd07b7012c02883cd8e4a3f5a1d6c1d31c1207521b0c0e30687074c43781d485130a9c9bf42698c8e119c98141278c9600440ad812684cf1c9490c415b82b6189c29480070d3613642d9826726960d0c36e8cda84cf1a6c29484d90a920fcc144848d0eca19b40c282670df9056e29480070d3613642d9815b26960d0c3bb8269075a0d843728d7282b71a6c29484d90b66056a11dc045009608ea0b1c04b02c50d360b286f086971c947df434780963efa19cc4ed084d0cde0ca843880bb18fc02e43118026100a182c62108910b66261834c84ef0dfc13b42cd89de121214ec03b0539017e21e805e812f0d9c04b42c78b820ce2145c685069509d602782c684a316cc29e403b8076369211ac4450911076e31c81da827b1a0c09e42318a820b3206dc33701b500960df8024837318bc62040ed8c5603b20c4c63907c905c634184e882d71c9490a412d80963f42093c64108c9042e2bc823481eb181c34840f38c0605c42bc816681d70f745de40c784ae0ff205ccdf516de32fa01ec02517c500d61558ab2804b00d4031803d0172480405c803d006a040c06380eb0d8600946a88d87024e000428684df23d6185c75840eb817200f40b58035020640d418281f319ea002415c9096818f02e401e8035020600348fb4025817200f40128035241102e601e8025006a040c0318051250e02e406386b31aa2361c09380010a1a137c92d86171dad031e012803500c600f4028928702d6040c82e86b31aa2031c29690b4818f0ae467a81f3068d02e601a803d00c601449398025250e0594075403d80c6040c05c803d018e002484940c7886203cc01e80c70172018c80a804d0226179a079c063004a00f408180b905b100f60818009007a02e402886a9020500f605c8051018e03d480980f303da423c2b8803d0d9e426c2348251037103d607a80f300c60f6c07a805101e6031c24c902e81eb014405c8103001a4242063c0b9020603d4004810b02d6031c01a806309a1042e0318103006a05ac0fa897d1096042c0048855079a112c00690ae8217212c42a85a281eb0144079816b054202e40818063009e179c6a8850d00121aa40b28189212103ce08180250172014413a40b982d600d4081806301ce240c42d80b901e603d400088ab09a2003475691f30baa2eba07ac0f30172009403191fe81e702e40b5890310b6208445582b9083e0a7c6bf822913fe00940818063009e01142f380f31aa2143407a817f0622042c0898ef8821705b400086011952398a079d0331e86093c15d877d02da14042838509017a1b2c22e40b982d6240c42d88210572107c14f8d7f045227fc07380250206018c0218051009a088411685e7017235446c3850d09be03cc085812d02263bfa096c00101ba399c096859d209502e682d8f6d25120aec06e87b50c6202e4176873c80430434010416b87d205ac01a8063051611ec20b84eb03da48742a18231244a212c34f8c73244513ae23d810300c60144357447b85160fa418fc1ed23a90a2e1f4816b07760a2c01a810300c6075c1ce831f09d607d41ee80010432102c23d803d08d2014428a86cf04a2095c0dc923a8a2b039c2dc904088f70f740fa8ebd08f601cc762869f1d8513ae1e7923703e60f7c2418073248e1a7c922431f82d600d403191d923ba07d42b891e1063e10b4271c69f23bd06e634381b8895701148ff4433808a4762218c0090205105e01a8063195d0fa601285c887b714ac6a886c085ff014417f40258e4e00921e7c0011d810d1e0008ed6860b00047584025851600d40818063060a014403a8de51bd248dc02186af004a138a182c07510d636cc8ee91d9001a475c02280250d550a2e14580510cca040a17fc0451e890a2e08180630507002485041c580a248720b5c4170dad03060868282810730dc6bd8186806b030401a8113018200d42c8931b0106030401a810300c601446a88d870a96137c286800105160bfc18282a102d63b240f98cf500120ae4854416b877614340e2852d1ce20ae40b5896a860b412c30b8e6685ff0bfc1508d5102320ae44b681651d9d0bfe0b290548517361c26f8d510a1a487475e800d0c2e48a20aec0431eb9020e06080350b224c6c04180c1006a35446c3854b0a1a040c0ae8515051607cc00482ff0572029c67a902c85ff423c80982a103890a2e1dd8e630a5a39b415c8cf502d707c4140415d89be475400086171d4d020e0608035099e020c18284aa8107145408180c1006a020c2d38d8709be057400681f323ca40bc1508a07085a18fc2bb91f882bb0594755414f808a3cfa041c10300c61ae201ac1030182018c0a78001010605ac006800905160144316872700863db40b686bd0a12086c01a8c7902b90a2e5e887271d5e47fc84a81f30572077c42d88ab0cce11b41a383c282d7020c081806302d60a2c02880011daa416c0f98cf505720b6600490b2851705ac0418103000240cc75781f319ea0ae413ac0092129060e15c8cf482d7) (q (ReplayFast.packedGroup 6 0x45d21dec561077a197a2bcc64f26290ef62b08727077915de028915e8ac3003404884b4893f024428c806f093d152e1d0917e8a8b18dc63c8d4502921f0225cc72522f9127e24f917c896b45743939176893f1c948ae444b83f2171a13ec44104f90fd61ff83f50a4a151217ec45119dd055e2c784be815710b44794091889602448ab80ab092a0bf2048c0ab089602440ab8495229e127c0258fb0893f12548a7846d2296127c8aa86830032068c26f8bcb22a5127e24a914f08da452c21688f300023a22225c15712b910e6277849e82af01440558157096a112c21c84b90a7b0f7c2748126887310e48af44b5815614f425a45498ee206cc6ab453d815614f44b1849512c114f600080ab0b1e12540ab853d0e4a14a4745453d8b1e3a54294c3df0a2b13741e484da89d335446c383c98a1a0f2225ac049092a0cfe4068fb282af02ac048815722d50c8e0d9842282af456c24a88c881bf379c09f40ab8156037c274915081bf260c06f80510e4e14548af40df800a02aa062c4091a9d02ae055898500a2037c4ab804d0189037e19f809102ae037c19180490ff9037e25a800b01be45848a18063125d037e06f8063132a2bbc2a18e8681bf22ec29483bb07be14f40b6872720fa44f40ed87550a22095c26f885d01be093c15a863f0ee21ab43b04547932a2bbc2a1c4690a7f10ac479453d8e4642143f190228a53010c4c041578012003c0ab80631739055e02481571f65148e03181568a3324cc1cdc72707350bf6028918281230bf48a4805105fa02448af44fd8576021c6cb42fd83da0bf2225c0491f6d0bf651b80910e4e0926028917e815702ac8b3409181221a1431993370895024628c852301222e6c246804d21a108be27e850318ee05de195858719b1024629185190896024431b848f02af1c9429440918c6e13dc9688249092a176c246863709ee4b44048817701121c942aa90231e5a0bf40ab822f149114ae3bc8d4e8a47146451b8725092a456228cc44b229201240058fb2891f1a2c99b444b891e45148b380630895123e28c913d091e1c948a3821f00863c8a28cc48f00c614648b4806300863cb4223853c8a33148c247872512c618dc0218f251b6a4b441ec83f918ee0f2c28c8fb28a470eec20981db091e018c291852b12bd14f63938ce3231914ae031848d0a531c9c8c643fd87c20ff2291c3bb08261c940ed448fa292123c89d451988ee09741e18399114e1f0c2ff448f80c6256a1e5c48f06410e363b883ca86731114048838c83b70ce48af81db0a2b44f4031839a89d701248ac41dba2c21a24984810f03b635b4264c6890ac20a8e25f84c905450e361c6869689d301240008fb88673457c89e806307360ce2268c72322b10ce619c915e87f70fec5f444b980023a4219cc8b9227a45841da810f22ba458c8b383391f6645242c7931b22b6095c25c80011d1512e6676859c8673458c19c915b07ba15a4313868522c912661ee8568891b163c98d43bd92a63ee202fc4f70c6e017c23f433988ee458c12e84b91d1612348b28685088a0ef419c8b54891b097423b87050a7e2efa244c44719c50dce342832b06e61092242c32b08450e860378be300a201bc00983a1233511ee01291e288cf1c8c7f3436185620d82224c7251ef1109e392872724d1100e39291d087af1c8c92643a1804a30f21cdc72322d101be006806e869b014419bc0451e5d0b9e67f9198856f01440228f3c82cb0b9c5f4412780a20f52073c2950fd9036e10581d08133067c0a9406f802201bc0b2849501b61764037888f00de059424a87251ae101be1a6806f008e004406d907b0e4a41da03ec725215901be1a680e701b601bc024855a80df039c06d864b0a5201bc0b28195069a004c135808903021a6c26c85750b020cdc2a48d9107360a8c265807d008202645d783a080fb2b14572807d12cd01be5a9806f264d036e0b28cbb02ca043c15b858f024e146429183d7027e059c26d80db06850fa601f80491e1d0d3624a816484a700fc0248f2e82cb0d341298fcd02ca094c1a6842682cb0d340b283d5809a040213cd20704d31c948ec4253869a094c56987250092481a12ac2a705ed094e1a6816515a9049e0f6812682b71a14480412780220d34093819504a63f7400991a9243a191c29484d9000e056c26f8ebd246e167412a91d884a70d34093819504a6004c081841e84a71c941298127069a004c13481950022105a134c195002242e2129c269024e06541a6825302ca10e2129c12704a61c9415c802503ae0d3407381950c8e498429484d9000e056c26f8edb0b4a4a4a129c1270e4a094a134c127032a0fa2129c195069a004c13491c8824f049c13c83d507762a94224825287ab09e409383d50d36163c44843f3809a3e7a1eac2790026049c20183d512a2097402384490c9614a434d84d9000e15d426f8e79066e16742a48d9121fa0fcc15143d5808e112486c4279824e100c13c83d488971c948c843d5901a1c94023844921a90b8e6b88fac84f3004c201844b0e4a3fbc7e28011000e3e6473082b903e625b40ef8cf5053e216c4298f8d258209e46f98baf09f6038480783d90a320f5409482ed05c5112e39281270806112a232c0492139112e2248049008e43ca224c58f0d35049e0098403069a112490e91a924763f7412e834d2352) (ReplayFast.packedGroup 6 0x3f74082845704f60f0472a84870b1e12346918fd9022a226c4528c3309b9121e22b827b0782041472a8fdf090e348c7ec85370ffd121e13d83c11fbe04143ff8aef088e3bbc0218fc68783012c08284870782147c22b827b0bca186c5698685022a2f6444d84690bad186e29f921c8bcb041475e853f8d0a055a243c3c10d3e121a29bc99515de11a421588f0890f0f0428f827b020a115c243853f07be14dc326815b0bd514fe2e5877e8a6f0eec00c853709be2f02243c64f1d790f06025827b020a0f0424385e515a5121e13d8ad30782147c13d8457020a186c3c1899515de11a42158951254a121a1e0c51f04f6115c08283bb0a7e188431286a5243a2d6c1ef83c1178223bc26f87590c560522352c58f09ba143435283c7078a11dc1ef92248d4b228c95d811512a1188631284950c4114fe13d853f0c3519a61eb92428a7f147c13d810508ae0eec29b86250cd248ec912853f15dd19a622b8ad3077614dc6bc8aef14361c0c243842b114607ec95288e1197e488a312c0491d4d188618e921c8a3f012c0f6827b0a3e186e4a6804918e1185e3bc8ebe8bd732e491a451f84f6147a29bc469132a2d6a28fc64d061e2b4a243c04923b909ee28f8487020a115c29b805104f60f340288e53063a3f2229bc51f090e14dc27b8051020a361c1e645378a3e121c13dc05104f5147e29b8105090e115c28f8e5b0bd63fac18e841e8bd713dc6c3841e8a3f1254246858f09b6137426f850d0a3e1c9430b8fee8a6f14dc24384570bd6122c3938e5d1fda1ae42e58d790d164014801822d0d4917ae29b84870916121c22b87271cba209c36d85cb1af2401c80285a7200514de13d84878096121a256c6f90e66186a243c049095a041422b87250a6d05263b8873b02922d2a1e0c3df1156214424383c08a6f07b429b862108ee17ac903462183da14dc903858f09b647c44cc8eb68bd748642f2c10f0f3d14de24a871323cd12b6024804b095a14da2ecc03f1e8117363938d0e895b17c422b81051af226545778469085612b436d8161254a29c2256c9950d16164c67983bb094217942f58799091e188439441618e4e482208ac58f19da12b2082c115020a0584371417ba4961c8c9204161809a045608290e30cd2041622b83bb020a04540b087270b9a3e9c7288d790b1a3ea4983931b1efe3e8458f889f02f504560828115024e1bc47e64115820a176422b804d079a16346bc931b1fa204547e445d9820a013413d44b78e4a404224fc725240d04163c38049020905ee6bc849f085606ea082c0470c4a115c3d290e50f2e39dc1ef8689096e1b6487790ed020a05ec286884f175e17623cbce7721e21e5c2ad88a30b1a35e496093070bb11e9624483e88f431c948f8479f8c921a24313479788ee1ec2312c0470e4e24a21c2c62507091e5674083df22111e1e02381608be71c9477b44679db60f7c930445788ce17cc23384570f0e225a01ac5090436093c01a86ee8f1f13ec088478b8a360a023c3c45708ce1c9402491fc8edf1c942d292808cab1c9494244678caa1dbc0378fdf08ae119a3bfd2270e46487a323c64718891de63918ec68edf01243b747779fce1c8c7ef476f8ede19540378d0c8edf195422b91e28cab1c9432a476d80a2347232ac65500de115c39390088cab012432a46b98e4e209a32ac06f08ae14de3938c3c88af1ae422b85370ca9193e326815a8a6f14dc22b876d1fb514de22b86b91b261db47f1822d0a6e3f640288fdd032a35e47f28fe10e0a339c0038e548a6f193c18785bc88af14dc22b86b90eda19aa29bc4570eda125429b4557849e155c06e4579888a2bba22bc06f0eda115c39383a11ff1115e3b6806f0d7206543938fb9200e15e47f68d931af2115c8029003045a339c0038e5c8edb012435c47698ed23f1a35cc6b90026475a3b4c04b23b11d6691b923b247248745868ebc8d731d6435c8fcb009647ca35cc06f0d711d66009849517a115e634585788eaf00fc515474f80de1d36393905a8e931c9c73446d98c861b623a2c593132a05342f681668e8700fc7e746b98e4e1ae239ac49523e51cbe39290b08e2b4aa41e28eb507be47ba389c31d1d591b2e36590f28e1f01042ad470b8b1e1452381ca1b07851c061de917a8df3192498144e9812245d218ec3df09d10bc6037831d05e11bd639292788ddb02ec2e146eb80a22b7c8ec46e7877a459a372c2ab1b351b86074879c8dbb02448a640858d0600643da808518ed12ce02884b28db7192466146d780321404283817706e5172e32689a8846b08d42e581ae8d4b1a9463441b78d1606da36ac4df09591b3e342933682c319340b046cb80823d2a361c72300861c9c7ad46b9874247fa359c05124e11ab602786d48d533aac53d91f68b8f4a842e3929c8d37168c9074697812245da348c0511ea119de4de91d48cdb06842ca4225861a0cb411246678e4e347a323c051197118b66388c3c8c1301443938ade8c03010c7b845ff809a023a1ebc72707ad176687690e320322c7c73b45d58fe234822e4c72712f6490a2e3cee316624a7a128c25100b914ae315852a8b8316942dcd22b0e4a4a022d2c72715790a662d282988b4f0f8459845a58e4a168e0218f78862b054c18a814c893f05a41d243bd8d920ef40378091093e453403784950ac1161e031856180a2))) (q (ReplayFast.packedGroup 6 0x85c1a28369801a218a1a2c00d0ffd085e008862d042e0af60288358842f0044316804903ae0af410b8862857b1ffc10bc0090002085c045818883c711dc3d341898562369437986390372078c0c442178de6369415886390986056c6a482590d0a192c0c482170a0e1cf400a832b057a10920f1c21703c50bbe1c48387055a08fc4d142eb87be3ac2146c16d1b9a2722118c2ad047e0752008c639002108262358a9683973f742b4923a8023075c00884fb1b4a0ac40e58189005e0382062c31d07a90046062820900220ac46d286f3261a478402482311fc900461588da50de6082406285ef0022475c024825905d63f6a008c0c50bde36940f886f305620824008834504ae01240218df510ce214c02682ef11c20a3436b808b1ddd0a3634581a303e20a346ca90f521fe14e487e43458d16068c0f8801123aa477410d82591f8e0bae06486d705190826062872704120ac46d286f3261a48340248231200d082606282090562369437987270bde47d40248ff304631b5c14682590191082639382311b4a07c4379822905620eec062868b03460bac045820904ae37d4433885b009a0bbc09b8d9507ba44a2104d20b072e1c141ee87f904121a72175c0c50d161c9c6d282b10de6189c14686d70f6a1ce43a3840d0b260da2146c28d0d16189c1258d8f084215cc1a242318562031400891e904ae010c4338f5f009a0bbc6ca9108811708c45ef808b16f9031606282eb0a0a2ba4295c00d19c1141606282eb00a21c9c8fa800d17f9130e146824b1b1e0e1c30e42eb818a0bac9148395a3b201240068fdc85d70314393927123fe01240068ff8818b130c3798da5048607c4062839505d6141429580510423477410891e08a5736940f8805123be14ac8ee4505a46e476491c83dd042202e491d42eb80220baa1cac0c51b4a07c426186f304861c9c1ca85050a6e01442a5c7272412084490645379b4a07c4028920b0a564822282d1ff25124a1c28283dd01710e5600883948a570f741aa4505a50e084494544c389861bac26bc41523b1130e39384b30e4e12d651c91fe818b00441dd82b10d460312254d1f9085a1aa21e7c3cf1fc111c68f3846d23dd072e27d93070de6369415881cb0e821e4c331862688bf0bdc1e88459833e365a217c04b1f8d009e216842f004d08d626b804904690fc600681b086db2f140e8423184622f7c5be8b970281086e10d8bf8853b4c349334227a61a49aa108c3dd0c8a1f3410882b5260a153c3ae421183be19fc429850d11c211c20d8c45f044d03166d2820d04260ac4108862f0c7e065c3b880c50a021f641a287cd05ee1d7416281b11a160db2062c63f032e1dc4280834505ee1f4412f875d01660312008c5db0022009414e83f10a3212d221ec7270a09106612b8d2887e30044012843d053b075c14e41778c0a05da1ebc68b1a590f0e228812a875708e45e283d10336365a14ac2950439036637780d9049d00462ed801086ef1c8c1eb87270a8a1ffc2d2856924910da63ab84a886b3199c2f5421ba5aa2a3a0c5c46d078622d420c401b88d21a52008c62d00220da400d8c46807701247ef401b802211643614011831618b41bb8359002200ec116801b125a18dc284821b124a35040fa92d107b210ac34e80431eed006e01d801106b208b439387230c6e086c4928d41249249341ec842b03ea1a72008c62d003600421bbc5450755006e62387270bd6012c00087fe80230d64008803b0a6e18dc284821b124a130c2078559075608b439d8741053e006a008c62d00220654006852b0076086c1f883d91966171c0248376802318b4008800d08bd151639187272495004600881268a6f1c9c323452b87de086a243c6f52451112622783f91079063608b84490a121bcc10d892505620af40c642758d5a09d4080423b80a201247fe4227847617647e6403b8076121c11385190e461a7c34b44878076463c28c848722f914660068102844f1c8c8c4403b83ae1a3c01d85188317075c01dc03b0a56062a066c64503f20f840668ca883171bcc6d28227051a062a295c5090436369449282b10ce60b1c39f43f78c2a14aa1f4c3e907ed147e213877e8a0b01bc2a544ed8d0634ea173c34d05cd11fe031805488bf01243b6445581221c021f4c04707d1089e1588226886301bc6814289836a450a108c21105110cfe0df80d4836b002c06a418f836a334a081c18f1f62063c19f80d502063eba19fc18f067d040e03180510205063e218818f12a503d630180f48863035421880492275112631984548863112403184308023004401a445588aa14141dc443d868202421d7c6890c8a189c1d7847f0c2a10f422f43af89da0ebc22f44ad89ee15120c7c06f095a063a275cde702cd12b62568495086112b621880910c8a1a24313810f008e1552243c69f012111ae96e834888af161c8be4449809213421fbc3f71f390ec62358926846b01347c741af8e5a125c37b86e0820b178c0d540fb835e0ec411a40d5820a197c082844901f603547db40fb820a11244068449020a115c048872701f63ee2224c10508921c942754449820a11242438431809610c2243c457020a03ec0484349914222b41a44449820a1c9c4a943c18e4e112213dc04d1f590456024865281f7163425680fa820b001408283c104f63372082c27b0782) (q (ReplayFast.packedGroup 6 0x7fa170cea715260c7487141e9822e0b8431c82fd072e341c0288ea723c211b4549804b21c63f1c004908d06ea476c2888763114622a4400881511fe07a46908bc5056a153a1cbc699042635d467c84011a5e19f2108cae9072e0842221c04b078b00047e343558c724c32108cce106aa0c5c02891dd1d4e47540fc83c523b60844270843388da1e9a1e2c009078a42321aacce100020b1c08b8639062e01448ef91dd1d4e07e41f08355261a47821edc72523fa01247fb431787b60c5c392805123f90ffe3928587250a495c29a90b0815711b405543e784fe0e321edc3e707b60c5a1f3c00107cd0fc602486b887cf0da418b82c707fe0f6c21983e71a0e075c00483f107be0144392909d0c7e1dc415c85d50a1a11cc12f87610faa0b22219c11709590ffe18b81ed07fe00241ed43ff87ce0fc40288725242a14d484e43f180a20fb21f3c0510f410f1e02690f6862f2ba418b83978002338218bc369078e0e5c1638051062e4234004842e862f3a9c1ef83e702b21a4c0f891e1132211b418b43e79d4e0f7c31c91df180206e4450829f1032034c26f8148878f0f1c00080510ed10f1e1cb836900a2477475383c5211a00243b443c5953e201c1a443b98c5a01243bb4397950207b41b4c0510c590cc63ba8c3e861f0184022830e841f083c682430f8dd63cea09ac7251ed503ae09a80ea80f7001c03d427580023bba125c0031f31022e2a0808a83ef01242f240c7809a44a48958e81222a1e54063418f88964832045c08b16fa05645ef800d1a65008e08688ab100a205c42887b118d6264401180d3134a129c23a850f03ee13940c7416580923fba066c3dd085a30040b2889b056a229447380cc845f23bc29c421798d6143423941c18b1a09d20bbc689194505160a2809a81b72f1437682f6815b0f141e380ad07ba32a472b82171d91024e17b8bc501b501ee02480011fb5018602f80070c72024c0f6805f012605dc03d87271e8601148ff80610e85024e02f807b02ee024c24a810681271c9c8f491f5096a024c90481c103772bbc438899482ef01ec392805f0c5a47f40bb81ed23e105de29b862d020e024c90a83dd0985024e6a4809280f718e4163805f00f607b4393804900863bcc2d18061861e1a2c0308aaf045e110c0bb824a80f7017c1638331008606ec03d82a483771c940dd43318e4e010c02480011de50b1e083805e85331d4c206424b87720edc1ff83e6839b084c0418698838300041f4409384261a640498082837701240008ef6820f00040d8409384261a643b889c1039a0704125405f80be041c049415d809a16aa083c05f03761c9c0838ea903da3aba083c10703da1c9c28241078086391a02fc6390022017c0dd867702ba40ac79d8299020e17bc21941079e76475c0f691db008a4764345878523ba00fc08386651f8d0a660f6862c82bb017c024815d00860034777415d80be06ec33b815d03da012400886eb00861a2c77d8f4f1dde3d4c0048f07020e195a0aec1bb00be19dc2b986eb091a28d202fc05f0e4e01bc0ae8f43001a1d0a0aec727009205741f8804d00860a620aec06f06d1017e0ae872700be0b1c0f6930d1e8648348fa804523fe1a2c3c283970c460f8401f920b1f9e1c14004833107f50b1e392872703da483a02fc15d00be4c3416386190d161c9c02185431ece3ddc7ba87851ee612ce0fc83e101710b1e39381ed0965017e0ae85d70b460ce402f84f719c60b1c20e83b71b7210fc2ac852507cd168e39287270b45175e393872503da310a0aec7250e4e06ec0ae91e923e212542eb415d8376057439385eb008612547af45eb8e4a010c7b1415d837605722f2c04d15a1176e98690608bb3046c92945d7856e479a1f7c3ef01d91696344863d25e1153e31f8771267d150e3428445155d135e85d8009201106ee31c8543037616942a785d70bde135a2ebc5ef0dd516962a187270b4a01bc2eb8f430bde12aa2ebc5a50a8617bc2d2806f0e4e12ca2d2c7270a8606ec2d28f3f23ea171e02287348b4b1c9c2d28043092a3d9a2d2c04300a23d922c3c5cd0e4a01bc76945438376150c2a7806f0c5a15ce02182d185a23d6a2a7c68123ad150e39387250a8601bc34d45438e4a47f4237c0431ed50a660378ef31b3e3c620fec52d08e506ee14c81bb03fa390c72287251c9e014424a8e4883fb06ec14c81fd0086011475641fd892a010c1f641bb853211bc0dd81fd063a09d20fec5370d221c940288f7083770f7c0dd853703fa1c2c51a41fd8e4a1c2c0fe45379e961c9479d446f853211bc18e8275037716340dd854319b111be14c8011008611bc21983df09871c2c387446f8e4a40ec2378045240d11be1ef8725007e01047eb855b0012163c237909c88e7017426e446f89ba0ae428685d485330a642378473096612d2239c29908de11cc26185058086392a261c5470086013478c44739e863abc2a3804121d511be393846f0c12135a237c72701261c9c2a38a350e4e274c79d42998c5a1b0c14c4345a1fa352487f433185724252175c3dd05d506b60248fa280230044094c639025102fe22080be82530d1409440d78b1e0cc40d680d688d71c948fe412989f60ac46d28259025203820aec05102b91096296870708431cc43af434589f60ac45d780ff01c1085e237847324a90046008862d0092) (ReplayFast.packedGroup 6 0x34603409380960144049805b00de1c9c0068fce812714ac02dc2c70156016c04980b30c7e4adc24340b383ae004491481190de9024e163805b02b2030410981e901da02cc0f8811701561c9c1ac92591daa0f7c0494119822e04b40c740ed80b60304349863f256e07f405980ab093e016c0608693058e056410980b303e2045c055872508ce3b6c94b90b9077e37d2060c0b3058e016c0ac81f103ae045c05586390536063c060800904190306163805b03ae063c059815903e2045c055831503ae0b1c02d818f016605640f881170156072c060920123ce08ec10d8fcc81830b1c02d8117052a02ce163805b022e02ac90e815903e202cc06081e904263af41ef80ec818302ac163805b23b2045c90e80b300923f7491a92370e1a0a0a059c0ab058e016c08b921d23b205640f88639053648ec6fa885b25ba22ac1a492370c7e084c95b82171d79016e05580b324522a8405580b3041e016c0e68ecf058e07a409792770ee218fc34691f30fa2082c12b875d0a1a046415a80c081670b1c02d81e9041e020c0f881b304e21dc431f86390fa2082c049875d07b202cc6a7427181560d640d9c20f00b60b1c097868d010607c40f481cd0ee218fc31c81d70fa2082c049875d0a5a0f641af835d06a6353c0d984cd0136005212fc63f07cd03b61ac80938ee218fc3e8820b05a61d7202dc0ab041e016c049927524ee49cc8f9924f04ae15440248ecf00023fc2049c0ab00b6083c04980ed240a479c900920307ba15a47e6823b815648048f380090002424c29a8eac81db083c02d8093015603b411d8271149602ac3939259251212647fc423b81da083c02d8317012503b610780ed00b602ac12f835504e20c9c382823a864f02ac1ea8d871aa2137c286891d0e123faa138c0ab00923ffa12fc20f01da016c04980ab001200040e58257009a04046c38d5109be143412f8ed7018a496a12fc70924ba0ff476441cba522497c76c8535216d024e0559239246e48ec8ec921d04ae0f742a886af0395016e07680ab00b648a48f98aa106ea0f5202dc20f058e02ac0f6825f0be20b1c055820f03da097c0eb833104d60c9c04983810e36292c13880ab00b6095c39392891ff21c1423b8be6864f02ac193835580923fea193c32700b50cc616380ab041e07b412f83178662000418b43318156292a18bc0ab062e0c9e12b872725120ff476a43178156083c02d425f83ae48e491b923b23b21c1412b83fd1d7a024c1c080010e3609c41358b4117cd072e91c81cb246d03b6055848701da097a18ac001041b1c949309293252e086c80040ed841a083c19380ab247248dc91d870501da48741ee85691fba02ac91b80090002428475e8a9f0ac60e0a107c6390c8a4c0c05584870c8a18e4163820f03d21dc43ea875d0eb64c0c28682c703d20d7c16282b50702341c055863906620c54392920721720c5c23385d51db50c568ec812706b2052426a8314866312b41ac420f8c8a18e4107930304bf02ac13c420f86aa083c12f8327852a0c5e05580010e4a0be60249000852b0124392829485e318e40ea833107590a56055926125263b6c8008535001242e212fc0ab243a48dc12f8ebd0156000417c425f81560d640fc80ab00923f7400490a10692201c5a1420f8c8a330c1064093841e18e45e28093055e326a106c0ab01db07b41ac40ab858e18e418b80ab041a0e7c163831700a202ac0f480ed030f18fc3b881cd0fa2082c3ae850d056a020c0f881df10b62154455871523ca10ec8fc40838c72020c0e840ed8c720b1c18b839f00a202ac0f482fd072e0e0438e863f0ee203b42e787d1030e0f64286875d03e20ad4162867f21220c9c755420d8d061ed40ac82430d7e198495b420b8fa2097a0ffc52505e107a66838639178a0db40ea820d06c903be39380491fe502ae163831703ae02ac077839f031e01448f28da300963f2c00091f71d5612a41f185ae831f18e414a412d8d0e18e43da8019049a056412181ff03161b142dd82af0552082c28580930c0a1f4c206879b07a2165a077c0ab03d207b40288bd0815707a431c82c7062e075c02880ef015604b40c782958d061ed4126815904860fd435f82a90529063e0b08a710e4e482c09d920c825b063c00081610d9229c4393854b03f23aba055c0ef00a207a41638317073e039c0558001025a0edc0258fd502763f4a1dbd1ed1f9247bc23888570006423a055c0e7076e47ac9088eb10156484a1dbc0e707a60edc00482eb0a2a164437840e78c72039a1e9c3b707a610b4759853521310f4e4fe92a5113611b44018eb5153e426a1dbd1ed1d52112c8f7439f8c724c3418b418b8c724c0c34387b50032090c1cf86bf09de1b7c1e9840c81df01440f482c7062e03bc108818b031f1c9c5fe418b800203be163805103d20c5c07781610c724c3408b87272416063c75740ef8c72338c27b8375085611441db83d9081e153421f855f01de062c2e8804f21e10fd631c86830f6a0564121839f0d7e082c38f42e18e4e184a108c63919c613dc203845107ea0eda0ffc6870c7207fa073c6830f6a4adc0ac824301ce1afa0ffc7b5049a056412186bf05521c4410e41e995d2014422182c7062e08440f4805123aa3a9c1ef82e123b613843aa908d03fe10cc8f041ff8ee218fc47c87cd0fb20a043ae850d03e2))))) (q (q (q (ReplayFast.packedGroup 6 0x407c0b480b9204102ae3928e6a8077122408c401f80b6017c0458011208a40ac823903f0966399200dc63900b6006c00685ef00de007c316806f07e1007e02d86390bde01bc1dc401b80b600ec00d801f092a02ac0b080c58e4e012480140ab80b6017c31c8d410036007c24a83d70d1600ec04580ab08c607e4393818f23d102ae055804900b6017c045872701de106480283fd200d02ae02d805f07ae04bc290401f803e18b400f801b07e200ea00fc1d700be016c04582f105520abc31c803b0022122407682f7012e02aa00dc03b00b6017c06280c90cea036c00f801b02c2016c02f83d7011618e439382e124f6151c063401b80b6017c064867507ae1a2c31c85d924c6089c8f58257009a442c0048995003642aa06dc05b018a017c06486750d1600ec31c8d410116036c0fc8145030e1c9c0c7d1f524164834338822e830f1c9c1f181f900b6017c045818724fe02e493e418780b6017c1eb808b0a8e031c4c3414580b6017c064867507ae29c402d805f019219d4393805b00be0f5c045863924ca0a74259925081b7016c062805f019219d401d86391a82036c231812f8e4e016c02f83d701163b447708edf018e095c07540db80b6017c064867507ae1482062c03b018a036c393892c81b7016c02f81d701160bc406281190c72350401d85cd03f2109c29a83e300b6017c04587250012036a08cc2a90c7236d42408119081e2f1405e8350818b017c02d803b09120024055c0ab117a235432a816b07be016c026870b0b6102ae0eb805f00b6022c178801101da342431c8d410552048c244840b007602ac0fc80c513b6043439280dba17a427405c90be818b0f841ff40ab80be016c244803b119e0ffc1ee87250e160fb40268e848077016c31c8d4100be00440eb80db018a00ec1eb80ab030e04bc91f922d1d82491c7f084e103c504be15482af00b618e46a0805f07ae02ac205808b0022075c0f2812f03f205140e8821d0526170c2a3922f23ae02e4918414580b618e46a0805f011608e438d8144830f1a2c97886391a820eb40c8877505ba30ec1bd87390c1a185430286ff09421d7c3c88428828b075c02d86391a8209ac02f82a903922f143e88b4f165a2d446d686cd1fc904be75d85c51caa3b0c16582ce8077031406d805b0c72350430b812f143600ea097c05b0c72350406d80c500be36d41ec803b80b6017c045862d06ee00ea096c0491fc1031602d849500b618e402f80110116075c17882af055203b417b80c5012f1c1c29682c5084a025c43240ed85520abc31c838104720db414985c301be01b206dc05b0c72350402f801103ae03b454281d503a20abc0f8821d07020a4c06d806d001210ac22380ab01be04bc0f28187074a226c40188551322063c54b40df8b1e0c9406f40ed80b618e46a0805f047203b40a2868b07ae4bc406480ab0ee600240978187025a0dec26f89b30b3a063e8468257214d04b60558009025e075c684812c825f48fc916812f1d8104b6004840b03ca061c0fc80111a2604b44ed810d2119061e0558ebb1d7e1c340048e6e828b017c02d823901da18e46a0808b03ae0bc41548d09178a0464055840b0c5a185c50d8009025a48fc916812f8fc6428a096c1f900b6017c04580111a26276c08690a50172429a08cc385088e4b446da84810a061cc4207832b015e0f0c05e8b99028a108a076c05f00b6002416b80c580b618e46a0805f01161c6c0eb82f11a1200440eb805f00b6022c1788d130c72350424480ab081603b40f280c503f22d3c4ed810d214a1c1485340ed80b618e46a0805f091202ac8ee922d1d82013450d870b21f9031602d8ebb1d4e1c2c0ae40ab80b6017c04592231d72486c8ea922509664882030c7050651017e030805e81271dcc277873a80bf017c0498f3b007e0f12049c049008609d202dc0930022016c062801100b6024c820874d00b6024c0089055015641040308117209603b40ac82131cce0f7c0f8824320621a4c83082571bea03e442d809d115621440368c6b085614346b183a281db016c0498011208202ac0eb82c702321c9483140938156016c008812d00de03b432089a90182024a096c0ed01560c3c1218159025a4adc330813c825b004402d80ab01da1a4c049830f04861a640ac81f1022e1c9482c9053207641c42418e6a81db024c008805b03ae0c3c05581190e4a0044028903a818b1d3c82040ab8022016c05590410e9e016c00880ab20aa03b4008805b0156410431c87270e4a416c8318b39039a01848188e6703d20314105904b05fa07fa076c05b002202ac820874f0156016c00880ed2096417482a83dd20be410431c872520c6176c818856901723e1c0fc80011ccd03b602d8011015641043a7805b0156004482a80ed20ba417c82086390e4e1c9482d90630422176c73384b3206103b6008805b0156018482040ab8126016c055806f00221c9c819800d00923e22055c0ab01da0c3c049805b0e4a07a40288639002240ec59c81868157024c055805b025e0044096412f81da024c02d863900221c94028902d205e40d481d842d261a128c81c412d80a240da060c727018103b604981ed00b6004439386e881831c94835409380222ab402dc05b01820034049805b00de17c4049805b00de012424540c180b6024c1ca40b3853648ea055c72700de) (q (ReplayFast.packedGroup 6 0x15da04cc16d000200243c7409788260dbc0ed4093809209ea041c78b08e501ee2c1885280e318c4008829b0121006e00d867b0092006c03d8011020600947f38071091a12242f2407b803616f2038c01102061c8c31b8d41083201c480281a91a920a1432c407188320044081868f045a26d441190030d4e397202fc0490cd5006e00d805f00e2009428f407180e2000403d8083004a19a430b8257104608b403a81a90a89020e9218ebf03e6010c6fa8f5310a606a49608bba80f70c2c03ac0250ae501c601282bc80bf006c008915b22ba02448b085d10d0e0e6a02dc63f071900ee1b985750515006e00d803b137a036c487403b89ee123419c84890c6e00441d7845500c6333400081490a1a010c0268acb1c82039478d401f804a00441a08454803707b40e240118022016c02f801b000e19040ca806f03d20e040458639010617bc1f7826f0372072400686b7046e35142df8d9110fd004600f805b0076004402d805f0036075c2d2808b039a01c2008c011003e016c01dc01b03461a2c316401180be006c02d80110047022c00085a5091207a41c08639010612540dc825f039200ea00fc01f073a017c00d81e90702016c045863903ae35040d181cd0c7e020c34581b90392008c35b82371a8a16fc038887f0aa60fda038c1a30d1607f400a4023803e016c31c8d410022017c045801b03d20e740e681a30d160e040dc825f0106072401d80710ede004402f863900b6022c00d81e9003e0e746a081cd03461a2c1c081b904be020c0e4803b00ea006c02f805b0116068c34581b9053e18e46a0808303e200440e680530e4e1c9406085c90b9a38b46fa83df09ae008c42d4071802218e402d805f0116006c0f4801f073a35040e681a30d160e040dc825f0106072401d851300b618e46a0801b00be022c04181a30d1606e40e481f1039a185c1ef866904ae37d407c885b013a21445a3806c8077068c34587710c7e35041be803b0b8602f46a784090c1a1f04049403b8b1e026200fc07100b618e46a0801b00be022c04181a30d1606e40e4803b003e00e4213401f80b618e46a0801b00be022c04181a30d1606e40e481e900760df4008801f084d01c600d805b0b4a017c244803b1a0e07a40458011039a18fc3b88083015e12540dc81fd053e072409188cf0e4a414c93790ad04ae0ae408688790446278a01dc05f0036016c04586391a82068c041868b0372072401d805f00b618e433d8039888e36d401c806c8077016c31c8d410036017c045808303461a2c0dc81c903d20e0412f87710c7e02bc0e6837d1a0e004400f903d244a3ae412b8009213e048c08689e3044627a200fc44725a2120417e850300e20cac63b832102f1006e00d80070022007c03d803b0ba6410a01dc07b0022016c02f808b0c72350400f801b03ae00ec04b80010e4e419c82b9069209a11f44cb8f88812f004402d805f043e030201dc01f0036016c31c8d4100be022c0089045208e40fc01d807b0036017c02d821f000202c203dc01100b6007c24a80b900b618e46a08495003e006c03d872500b6017c244808b002241bc82c907120a60f742b480011f1901ee02d805f0912022c0089045208e40fc01dd03d07ba15a40008f82803f016c00f803b23ba01ec24a816a80f705848ee403b803e016c00d807b092a00ec00080c480f701ec392801f00360124000900e80f7007c01dc01b002e01241e7401f80b618e46a0805f0116075c01d801f00f6025c1eb84950e4e3f3c8fa91e92416483423e8996812f01ec316805b00be01ec00f803b0912025c392805b00be022c8fe8fd7242e47c46b78996812f016c31c8d4104cd01ee00f803b00b601ec24a809704ae016c02f83d701161c9c07780ab0092013480280eb1f4d02ae39380491fd9025e02d86391a821c9c2f4407b803e00ec1f8801f007601ec024805b0e4a3fdc02683dd0e163eb203dc05b00be122439281648077006c02d86391a82017c045803b23be475c8f080011f8e15a41ec83dd1b6a475201dc05b00be006c01d83d70002125433d85f900920f747ef87b300063e4a01dc05b0c72350400d801f0076025c058867b00f60f7405540b180b618e46a0809700be36d41ec80ab80b6017c045837710c616e42b49240812f016c31c8d410cd100ee00f805b00be122433d803b009a17e402d805f01160f743858f9f0ad2168201dc05b0c723504551401f8002006e02d86390036007c2f7800d002201bc0608011205601247c1401f8022006c01d865b0076004402d805f0036022c31c8d41003e025c1eb84950e9202c41f180ab206e40e481785691f0102ae0fc80ab003d025e02d86391a82006c00f80110182075c02f805b01160bc415482af0c7200ec00880ed05ee025c00a403b8022016c02f801b0076410c06380c90cea174a063c011003600ec05ccc31208500ee02d805f003618e46a0808b0022007c01d90372072398c817870507c20fec15c8009202500ee02d86391a82017c00d801f002200ec1eb80c90cea1d240fc80ab8e4e02aa058c05b00be022c00880b1209e41441fe90488157004402d805f0116419c8269069026602e201dc05b0c72350400d801f00220304008805b00be075c04582f1007618e46a0801b003e02ac0fc804d018e036e085858f01be0c9424240c78022016c02f808b2036) (ReplayFast.packedGroup 6 0xa342da8239048608bc22e8589027e02d408e811f022203746cb827f021104760b6806500d203d411f931f0445019608e80650de5047607a877d0486047411b800f031103d607a811d82da2a0a07ac22f02da03d408e860d0c2a13d411d81670b261174121815907ca0aea11dc16d1c1e047607a816d046e04741d5877d01fe0c4c2dd85b50dde08840a6411d823a0a9c06e423782da0ac46d280dd05d24c5a07ac22f02da162c0a685ed132a34e407a40d982da08dc27f83130dde047c06c423788a201ac2658286845f1424113c2b1049d066e00a89c91b2e16cc33641218a021bba00ac4fb0029044607b819b04aa037207fc2bb098e1df2017c175009607fa00ac24f0dde0b940b6801505761df411084c7029a0d3c26c401582da00bc00a800902210056017816d002a003c0884015805e1bbc037801501fe1362017cd87049e0cd414685850dde05b40008003005200bc090806b08b6088c1c08da5048d088e1868104844303dc0b682bb02e6021c35b9311070229ca10ec5a72395084e22e8204835706ac00085ac840b05b4035828f0ef900ae102828d0c5e00ac17741cf809e05d20b9c029057500ae0b9838706fa2f1415681cf005601a2108c16d05e60b2416f82db01b9079e2c8919a82eb079c085ccb7238e05d408541e7842646d20e6c62f042646d40f391c1196e471c8d48725239217dc59c81cd0421079e03781e6842f18dc27687170109084e0f681e682eb0004074410b80de470474f839d23521c940ba810a84233a7c18e810a841f0124056415180a60b9a0a5c001015904160a88105029508368da80512329079e65b91c683a702448a0417d86d20d62099c0250c59042e093919881d304cc056402181d2001406a86350252082c0858c9f0042081c18c81591382074c120817d04ee0bd2074c0e90171058e207885e81d31a0c06a8635266d02b60ff8fc30e4e3efa04ec09d01530144036409d83ee107a036cfc703ee0f32010c02109de00440ff820b0a7e06c40ac824d0486079c0f587370e621ac40a1845a804300440ff820b001e01bc20d853f025207b426c850d015206c40ac824300da07c404e812f015a228c400802102c601442fa8f811ca626447c840219f0e396c0108f948153136426d858500de00440ff853f03da102c0fb810b0152114c0d840a98c7202a407481b902b21cec1be81eb095e4bc2105c1f711221c94171420987c20aca102c231051907fe0fb834b1f8907de03781f7016e04be7f880511f9502de05b812f02c60dd4378412f83ee3f347f58375024d02de097800503ee02dc7e6853d1cb502de09780d50c9a4bc41668311000a17d40ff80b708da2f0426f8d870de107fe09780d50d0e192497841f98c721e7a0fbc12f0d16126c06a412f825e07a600880250205078e10281d283bb471c008802522fd076e06b919683ab340487941cb83ee0fa20e2c04321ad06e631c8c9f06e20db20d9c01100c5063e1a391a8803f00940088063003e453a0c3c4950af246da0bdc7250e4e42e4859831d11fa04020bcc1b5227505be00f80450a6d058600f80cd8022256a00fc161004a004404886870776040c00f9309229600047448a4f019a29820b0c011004a1dec06b8413087901ee008806f231a4564393807a82bb013486c41398e4e031208cc13903ea0a7c32e876706f5035e008914d004a47f205fc7250189015602a806f1b9201540378727001a046202ac0bf00aa1c9439381bf01ae466c8d1848906ea057206bc1ed0e4e03bc10f8051238d0156392872700aa465c8e191c5092a13e202ac7250e4e06fc02a8e97232a466c8d180d7063a0576360919880ab057439281bf02c2013402a816f00a205d68da831d239105be24a858f0a5246fa02ac055092a43820b0cea5092a145a0aec72701de47348e78ea10b4e472c31f80510c560a948e34145809a4372099c0491962466205fc00300021c9c39280bf1f863f14097c49519623f0205fc001037e1c9c57e812f017e01240259198825f01246be90d681af12548d140bf8b1e03cc24a832509d6379c06b831302de0e0412380be824713ec31583eb029104660248fc281f301bc1d091c681df1c9c20140ed808a390a062c07b004a006c037800d018903ae02890008163014476d4099809218a203dc0110dce004400d81950aed015e24882630df5006e00d805700f60094289409780a249e203dc01100eb45dc008872308ad015e00d85f900ae006c0218f4f01b60f1a02bc4f10037006c04b807500f6026401280c5004a17fc01280b1045208b40bd8bdf089a3524234877d093a015c82185df0c2d02c601280b10cd2095c41180010c2d02c60128b9f0856000464586168133025c01282bd00f701ec00d8075013202c42c7851507b20f741ef80490b1e12fc344853f079e037c1914099860601ee03a801b012e01ec06d8001004a0574063804d044208b4104834480f7009403d8baf260e026400485dd000205d42cd40c783e60f7c65a84371096137c45286d080f7000405580c703e60144110904100f60772063c001001202ac65a80511096410485088030b3d02ae0288ebc80eb025c0558074818b012405cc7ff10c502c602483f2815719e400d80430dd628d429f810b0b1e0ed4087870b0ace0c941ec83dd065635647aa4097802202440eb80970022))) (q (ReplayFast.packedGroup 6 0x1bc40d2818b0c7200440ba8fcd0202424c37c8181000a022409492071d5a04948ec9031060204344e5419780de00d48eb418d8e4a076a0c5c1b50bce312402681cf004a013c13c4189814244ea0c3c4b71fc505f6128814882bf07d41ee87510a72228c477856510a2057a0b9d175004a1bd20b8c06f1fb505b601280490961059e012816d1fed03ce01280f302ce0124907416781e601bc0b6816701e6000c012846482cf03cc0b3804908f5059e024802513fe0ae403f850d02624852079c0f3000200948009009000e000c7fb8f991fce27fc15c900f19ea18ac0f88d49186e04c40a483d9079103ce0008025037e104c02590091fce013c0b385e70496000c07982b919ea07c461b836b080a15ba0b6c04901ad059e0128001049627fc807414d800209f415185cc829707cc3d887a71146137c96088fb032d00fe05c803f024104fe1038082827b1c9407e412b8e4603f207fcf35002a40a207ec0fd01fe468c8e8812b00863ce406d820e8257013487040e78316039a049c09303a904861e082d0823f041420b411d803209ca088c5b703190426008847e820b00440ba40fd81fa05d207fc727236503668d1804901b103f602891a281ef040c2b3845481eb07b48ca40e983da469206ec04d2325036600680ac81871934152851e817b002c60340bb8af61c9402691f0816b010c79a40a18022453c0b0914881371c9c04ac0431e61023613680a1040206f2043c01f09cd021684480c5211901ae98684d080c701240a5403d803200f40e28f0c807b01040268f2e803317dc00c401b8022006c8a44019813e02142e5801900c6004401287e50079018e04391a6806701440ba40198066172c03191ad194200640dd91a480c71c9c2e5803300d62bbc215899508d2061c95291ca8067172c01280330e4e00f60088063007a0772019c011006501ae0ba802b8e4e00ac0358b02805700642c882d5011a0eec0288cb100020024015408d813e172c043c727238602162c8806b9aa21a0c14c890080d30214227821680331a0c03480190f6a31dc2c587cf0f3101a6224844f068205c2032c0110e4e409a02bc0c523b100d606291a68057465c8ca8e97210e1d548cd40298b9219a200ac015057603fc01a80290056037404381731b2e14c4061805706fe01a202bc02b002a03740b982bb02da021c07f80351b2e14c40618009044900ae0148035002a03fc3be82bb00ae16d418985e31b2e0de42978381005605cc03480c2805705b401a8057002a03fc014877d0b6a0c4c2f18d970a5e0bcc2f082bb03c210843774029824200a46cb801500ca155a014c02b006a00542ab82bb0a5e0e042808ccb00521bba015c02b0241015e01a89c9065a0a32015c55d0aae00ac0da816d016a00241088015006a13f4297835b0ebd00d600a80ff0efa015c2da858b062601ac27f86ef023e00d2035c0150efa015c2c980ff0b6a162c189808d08b9015e0b6814d010e005402b850900d5021e00a80ff0efa0aec12780dd0aae16ec0b9831303420674061838f2621015e0b6814d002a015c035c6ef00cb0b94110405793920c24183816d029a005407f877d057616ec15582f7052e140409e831308ba17b44ca4033818a452200ac03306fa00544e483090519005600a805700ca162c0be406980020024988406580ca15fc02b801502f9019602b802b00660df41c0824700d20c243418d9706ce2eaa02bc02b00660df41c0824702da05042268bdf0afa162403580fd098200a40908312806705b40198057020a0cbc186874500ae05b40198015005606d4082832f061a07a40ba80511ba9015e019800300ca015c337808680af02541558065006605b417b8e0f040a067409f800302da015c18986c701ee1bba02bc02b036a183c02b8069802a01a204ac065010f03dc06e40698b2a0a32032c02b036a00cc0b68d97029a0cbc186859300af07a40744033801205b402b806500d202f403584bb055600cc04d406982da015c0a680011b2e08942bf86bd0b260194034831280af05b40d080570c1a141c0d54057834200ac0da8065053e0034114816d00ae044404381ab0626137c1e180bd00d60aac21584bb098a00cc04a80bb004a4f2410640bb89d2014436e40958d0e321a043c0570222019430a8069811a00ac35a80350425015e0d08015005606d41088065066a05b41468595010e02540358bdf027e107435a850105221bbc2ae830500ae1f5c30f4065800200ac0b6824f01ba155c2838009262e0bb41c78387048e18c4372830d1b2e066c0d08372805705b40328001005627240a6819f033208943798239178a15b4153810880571bcc01585e31b2e162c032800102da08fc186837f00124c72015c02b0b66089a015c0d90efa019403480bb01ea00ac00a85950626155c15383d108b22f1206cc06500d202ec07a802b000200542da932913b216541188a8508bd01a607a802b00ca00040b6806900d6090c2da80d908b903d6032800102da185405e806b001212ec2d680f50213037498c8da4805701940b6802b0b120424220812a82130424015c065001605b40a6802b022302544ca41098afa0c4c158855681eb05b40348065054e2f140cf82770135019600a816d01ea0194034806b047e0a340888a83021104462da860708821652084c16d00ca01ac07a8069047e) (q (ReplayFast.packedGroup 6 0x2ee24a85e6803f007c06e40b78012017a017c02f00220334048404f8b1e481a017c0bb00fa02dc0178175196200bc0ba84cf00023a5c1ef804f0e4a145486b81e701f902ee03e80bb016203d205dc05f0176024401281fc819b00940fe805e8177004403e80f5002202de03e80b180be0124054c009015901f6007805f803e06d403e805f040e060418c40a78992009a02fc0a70092017c00f800b03ee07b443440a7803e002c05380a900be029c0f68114814f017c24a81ed0f41017e02f801f001602c403680b7000a12541758047014d02de058805f016e0f74392804b008e14549038591020102de025920081630124058801f001607dc39280ea8163007c02f800b000a125402485f50e4a1c2c04940a18092008204bc113036901f603e801f00be010c0208097014212540da864d17660014053811305d5029e385855a8143028400f4097803e025c050c00b0361025e03e81ed008612543d0407d812e01f40f68f3c80fb025c03e8f4500be0f7439285151e9616440e0407d803e06d40378005040e07b436c807d05020b340414097803e017c024800b016e17ca03ec00b0d1206c202fc06f012e017c03e8495026901f605081290142017c00f8005001607b403e806f014e163c1da80b11976108c2868ddd09b6055426f84ef03720c4416180cd02a605fc1b181ef03e202ec06f80d100923e12068c10d01a1037e0248e5881a303442cc80f0819b007c037805f014e163c050800b000a07b426d84ef03720b0c18884df076a01f41ab81ef03e202ec0248fe91cb23e143c68ff4817701bc8f28eab205e1e348fb40b1814e037c02f40a780de007c00580a7009a06b2053c06f15923f2a02fc01f00de029c005805e814f01bc8f9800b009604ba050c1b5003d025e021809700de171a04bc06f008611aa043c64d176502060df81b4803f01bc040818d003e021c0408097036601bc02687250ad6059c06d846e812f06cc008806f097102060f68087003e06cc04080bb0e4a06cc8f8804300923d8c06d8fee81030204043801f036601f404b810f076a163c05087250a2a0f641ee92151a821522050c0110b1e02c40d980430142029a058c1030ace0242053c2b90e4a14547be83d907ba08b47bd833303850286024858f0366004403784cf002a03dc392852901b63e340798e60812f0204043801f0366004403e80970142013400085550e4a16ac89b822d018d02860d980a10e4a1b2a050c1b3019a00040d982b9029e1c9475b903b0822029a04bc087003e06cc0504081810e007c0d98685012e113440e808101431c940494081803e021c03e80970e4a05042ba8bdf06560ae4008808103521a140d98dfd029a07cc4b681df10b633d414f86710ed6414a040c1030102024204bc7250366025c7a5804d0a7e3c8204bc043008214fc879403b8b0200ea043c01f005f125409e401f805e00cc017801f00de021c3928025012d021e0378011003e1584017c01f005701bc0c6401f810e007c0158e97000200ba00fc0870056028400f87251d6e05b40008fd6810f00ac0198011004e02440128725010e00040584087804a0124075402b80fa021c013805103da005c01582b902c207cc67a81df10b622ac42887150a1a2ebc26c86d5205900ae0f6801700de46548d083df08da013c1a687b121ae0054451902510024aec4c88c0103e2467c0158159010602443c0919c810f04140ba807d057207b4085809103e6077c42d86d323ce02fc0cd407d810e041c03e8e71024a07b40bd90a880fb12540f6807d024a021c24a8725213a39cc1ef870b0f11049603781070249047e02481f6810f047c0b781b5010e421a0b7c011000a421a092d0af092a1cba08fc725009200040fb8f98820f041c028804b00163e42083c107002214ea083c051036a421c2098189004a139a054c0a91f99028e315843903da01bc29687710502048c3b082dd042a0e240518b4b0e7903b601380110012003c0ff804b0209009e0858051004d027606291a48113031489e4027823e07b4076810b023e02740c48027020e02240378125031a04940b7813d0f0600646a8919d0926467a0b7c01f02de0ae4273416f803e2c6c0a7c01f099e0a844b6872501e60fb2092d08d2056464c271806f23ae10b40258fc700023a9c18d859e820f10540b7833681db46548ea801f0f41009e04e811f031202240138015020d009e0448015021603b45d7850d0112005427d810b00de009c3188693029e039417f402781122ebc286801509f6047c04e810b03da118409181ed00de0864205814f05fe03940fd83e11692009c15b411f836a0276008810b013a464c025800b1f8d027608580890e4a047c025800b0139047e00881ed00de465c8ca80fd0f0635446c386112339044e1038639023d042e089810b0c72041437c8278823f0c440a48553186d042e08991d903da479c0da810b003e127a089c06f024a062c0ba80c502e607b40928089031605d4062811f0e4a066c0cc8113002a18020cdd16b004a49820ccc0c505721c940cc802520c60124150900112da000476d4199a30a1e0c2c8918107ba145208fc18b02ea031408f8c0c831706d4092c125020a18e437c82f90e4a0c0a0c0c1a7028d049600581048113062c0088089024a002c0ba4125809e062c09380890022002c86b4089824e) (ReplayFast.packedGroup 6 0xec02a8017005e008403891af2362007c0ba842d009611b405688f300023a6200fc017007600bc038805500460e74037849500fe007c04181851b7d01fe8c98001009207fa03ec017007600bc06291e10042477c216804b08da3f1c47986aa80e3007c1ce8017007600bc062862b00460244012802100aa0ad40428123029211cc128850d0a5201fc1e28ea68047004402a8017007600bc010806f232646bc0f691a5004e014479881cd009202b4094802280ab06d400b80210db20c441668112808b00848ef91d5004e3cea01dc055002e00ec321802100de003c02f862b0ee201449148495022611cc0a480d50a4a146c279804509aa121202ac03b00de003c02f91d6808b064c6a9403b832e017c00fcb4d0a5a005c2d481fc802f005c00f803b00aa002c0224055803e005c0cb4045809205c201dc01f002e01bc8eb401f816e017c00b801f0ef607dc024806f001e076a00fc01700de0f6a00bc04500aa00ec00f801703da003c02f802100de3f64911922104b600140f240558016011600f80450122004410781ed0022005c06640458076007c00b8021008a07b48dc91bb0b4e018c74d4045803e005c06280b703da1c9401281648077007c00b81ed007646f400880c501221c94012926e8077003c02f9224803f07b400f8091002e00448ca800f00be475200fc01f002e020407a802503da037c8ea401f802e07b48f5401780de007c01d9213008a4674008809100aa09ac7e8825d002e3ac40018094802f00441ce801703e60f7c20582191659015601d801f016e4772022c01f0076003c04a403b8076007c0228495009202dc44640458076007c05b804900a23fea01dc01f018a46b400f800b0259007e00f804500760154038807d018a3cc203ec07100fa02dc0248ef480fb01c41ee825b014602dc05640719e92028c7974055803e00ec02a807d1e75015600f83dd008a00ec03e8f5902763d4428a858f1219007e03883dd008a0154024801f00161c2c105401f8092024c06280ad01b64364004801e81271254049813d014700440af809081270f7428a804d0e4a163c89c4073818a46c202ac07100aa104c1ee8515008e013a02ac071092a01141ce802100e6024c04880a301be0152051d19302be4782049c011015a02dc8c94073801601b2038c04500e201cc0058093009601b2049c07d23b101ce1ee807302ea024c2b4920480e710b4025806d094602dc8f04071808a01c4039804b020a05d411e809080e701c40228093014602b400880c50122017c001807281470114000807301220044004805f027646c2039c42d07ba01cc2518244812704140ba809102be015c05b8ffe80e300840da800b0c7201c40fb868d266d01c61ee80450096096c03e923a80bb0cfc0564045808a008402e807100fa477a038c04500ba008403e800b174d01760088021235e02c48cf404580760e740108091036a011402e91af00aa3cda02ec021004a017406f91de80bb009401080c5016e012425b40458042484492280b70092402a01dc03b004e008402191de8083010c8cf403b8e4a01f402f80270082008401d852d169a35442c78045252900ee01090df021244da013c045007601c427d8041073a024c26a80270b1a0dbc1284027804204042c8863f00ba04c40768027036a028a049c03b00e213ec21a84df0752226c452804300a6024c81880ab01da47648a782a1038d02ae01791d881270dbc01791e106de1374286862b09e613bc010839100da0cac211847905b21dc46a9403b8086010404983dd008a00ec26e852d012b017c8ee4093808a010c0208515009f024c027858f04d1024e080858d0ab501c621a8071074a226c4528c3309b101c603883dd0086136c0208021008a00ec31581490f26068a038c3dd0086010402984db1a8a0bfc01d404f8b22013a01dd2010b1e43b2010c0210076065c037818d00de02ec010803b032e017c038804900123fda038c02100761c940cb403b804201bc007805f23ae1934028815b2451008601d807d004100ee010803b01761c9403880fc810f01440824021807601bc00d8087227a008402881750d0a055c0458a34810f00840da86350126021c02880b2812700140da80210126021c05540938d9206d401081ed017601bc02881290126021c09f9236812706d404380930692201c0da80212082003c850823303e20564375409383da06d431a802100a21b3c90e402180764524037801b2326021c56b800b004100ee04a8093018a00ec8ee869f23c207b48ea80bb1a92015c025846d1f8e052c00083ec8077025404980c50d3e47840f691d503ea0f742b8821b23b23f1c3428927026e4b4c28a88ef120200ec277811881271a7c392809503da034405d80df016e02ec0248051012614fc80040df83ea02dc392806d23e2086c90c40d1805e02ec0b5802f016e02ec3928049201d025604a81bf036a03446a48032812b06fc0da80d101be02540f681bf036a037c34f91b10c6246948d683dd01ca137c1d3889b114a2fe405680011d321e9c234846d17be05d2072c1bf036a46b426c84db0e0e143400f80e521b23a642c78001031d037e05d813c81a302ec0df81b51ba603f205dc683017618d400893370bee12540ba80e70699033605b91a48177006405d84951892179a05dc0190b96009405d8495039d)))) (q (q (ReplayFast.packedGroup 6 0xc31c80c3243900b601680190006004406591b6805b0064008802d01fa00cc01d81050d1600f46d3802b001a010403280111a4a191431c87270d1646bc039811b235a0f74386825b01520212020c00d0022349432286390e4e1a2c37982b1235e01cc11482590bde046c01591ad07ba1c1412d83b3015a0324798403d802203f4082808b007900ce0198087001900ee028800c806700440198001015a00d6024800c8067000c006801101fa1a2c7508da70056151c0a2402f80860032016c01900371c8c00180110e4a46aa00cc00d036a022400180190e4e0a2200cc01900060034124800d0006148c062401982720036016800d005e008c016801b0c16000c0068da50de600cc64f800f05624c5c19d8203040207c401d8035003237cc477865d0c5a1d9c25e93408037003c00d802b005a00640208727211a1c348154041801e00ec00d802b005a006481a87e3212d00ee0198ba1005900d60068033003600ac00c839d07b20bac17d8207050100360068983005900ce00680330002040a019c02d0e4e00140089192803700cc008801b005900ce0068518805b000c00691510022466c31c864d005a47fc152862c805b000c0069151002202f48cd4019800600640168f43001a4544008919b23d218ec31693370d1612aa016c003003200348a88011233647a40058fcf0c5a0f5c2524019935e18dc00c802d005e00cc00187270c5a123c8ec40338e4e10ba016c019001600ba00cc019001a01ac36e4019801a00b40bc801922ae1c8c986807a805f00446dd402d8022006e0098dba80330ef4006c003037e06d409980078006001c0df800d233646ac00c80f91792000c2f780ee801b1c8c0038ba301fa36ec04f8018800f000c00d800d000e46dc393809c803700b4006801b00560124218401b800600b400d8f35005e05d40018385001a18dc6da92d10c4e1a2402691cf0092437402e83cb000231dc75083f9043900be028800c805b00340df872301fa00b4019400d80063752003c0031baa0064003801b073a1a3c39387231e62036401981bf0a3a0032003c003037e46ac00c800701f2065475091cf0f46472c28e80ee803705440018043233604ac00181b31ba900360ca802f036a06cc00386bb0432185438c800d233e46548d0919d1d2e1c141f181fb169e154c2a68b6509a62da2006c195036a06cc107800d003500be00181b50366466c8db91cf239a472c3d180071d41006e00185fb036a06cc017801b2336473c8e691cb0f4600ea00dc727036606d401580dd003500be001802b005a06d40d991b7019e006a016c6370bde06cc0da834103a606d410f81b304a60174006802f005a464a017c1b3005a00ba00dc01b0122040c03c90c08037006c6dd402f8006372200dc3bb003300ac028802f0e4e006c016809d0056014401781750e4603f434581a3235a0f740ae801915de01e48d7842b00e608b4030402d805601440178175008206fc39180fd0c6e3504345821f005a01cc3c291af235a169c02480351d31010601580510e4e00ba016c44515de00b45d2838a805f000c0ba91ab005e0104001821f01dd01060018053008203fc0a24041800646dc150872501fa1a2c0d191cb076200ee0248ea1006b000402e402f800602d2016c003068204743da806901f500ae001802d005600bc03a914c805f000c01680250b8100b6001802b036a465c8e18727006900ae001802d00561acc017802b15d500be028802d800617f48fa402b800618e400885c10d1634940159337234d00ae00187270c9a470a013c003036a18ec02c930d000a009c16187d1015e0d5c3b28773092e103c685885f0e561e72013c0a5036a18ec101826d011a0e3c1b64023836a081c0a382c10586377c157852706310086001804d02d20e9c44d88a5009208d41c98fa314c63ea200fc63b0a1204441b0401786864c5a001c023002e000c34481570992072a001c003005a007c02580568007007c023801f0096017c001804f1699007e001802300d9000e02481ed005a008400f8027018a02fc02f822d004607a47f780c70006398200fc023005a07a4037801f1f9602fc7fb401f803e065c024801f005500860118021005a07a40c380210092477c010802d0092008c0f48260805b007c01180ad002e012c0ba84c904a5009e00b80230206004400f802f004600b40814023804e07b405b803b00460112013c06f0076475c037803b004e1c9406b403b804e02dc06240278042007c013802300823cda013c1ed004602dc00f8027234900be0bb8174805b005c20980ec804f007c7988027032d008e00480a7002d007e00580d5002e07e4076401b8092017200bc017003e047c00b801f003612540058032802f006c00b800500c6007a00bc023003e006c00b803b005e3a6400580768047008c00d8017007600bc01081ed012e4692011c03b073a0f7c28a8017004218ac091817c803f006c00b803b005e464c0028ea7001607b47e391d500960f7c8ec80470e16438a00dc01b002e0084091401b802e00ec01780c503da4754037801b004200943288a75003e3a9c0be8528803f005c01d802f018a07b48ea806f003601f402b802523c2007c0008fc71b5a11dc02390e300b60e642c7802d02a5007e00b803b005e007c01180c5063d008e00f803b00aa005c01780e8803f) (q (ReplayFast.packedGroup 4 0xb60068067088e09dc0934027801614ca011c00d036a00a40e4800b0092000c00980211fbe193401181ef004e209a014c00d000606d408b800b003e18ec5b88ddf03c607c4017828707b2004c015800f0052012401690031cba3e248028f97197e158c119402d801a06d4009802b0092003c5b881eb001601440168d250ffd00a600181b516e207ac0188d251aaa00a2018c00d0006003c009802b001602640068051005b06d45b881f10c76078c6ef800b003e00d4016402f801a000c0da8b7103e218ec0f18ddf0016111c009800f005600d404c800b003e00ec016cf871cb63fec1048f94803f06d449285090de60ac400f806701c500860058021058600340da81b90cf100860da8021001a000c393822a802f005c01e8019005a00bc01086a1000600d47794017805a003c0068019005a00cc01e8031040e07c400b8005008a01240068003005601043938e5d00a23fe41c9854701710116009802c8083000c72a8f831fbe3f846c18f928063000c64f80130c7200d405c864d001e07bc0c881d103b200c495181af0ec900f6005802c80430b0c0dc4017801a005c00580a0802f003c00b80130055005e006833d077618e41588c9f03c6005c00a800b0042137c3a082ed01c100ce0068019005a0144001803314de000c31c80c28067) (ReplayFast.packedGroup 3 0xfa007c00f0006004c0da8021000a0c6431d88f719360afc01b8b370e62113c0b1400f803a06d400281bd06321c8400181b5000a06f464d82af040609940078645002600843ea87650dfa125c37b8ac2803b06d4326800f25e21a340018013036a00140de8c9b055e080c01083190c7623dc3e887650eba125c59b873102c500160068049001a00140eb801f00861c9c00e401f801a000c002804300163bca002c1b5004200a400283d9050e217c228873118ee19340a14005801a01240078023036a00a40e480130016327c00f800500560a7c5e280210c9a07bc013874b114620540168b2b0e4e137c72a80d31f05))) (q (ReplayFast.packedGroup 2 0x34007800300020fc2008c7270015003e00380250009002e00380c50019001e00580070009002e0da81bf000b003400c8017000a021c00b80190022001400583d701fa005c00c80050035002e00680190022005c002809b001a000c00c8011002e02d4002c00f036e000c0da8005001e002c0de863b0072) (q (ReplayFast.packedGroup 1 0x1c009800103e600443928049018240240c180092175004e0068003001e010c0268121002a023a000c00f0006001c0068001002202fc77140018016) (ReplayFast.packedGroup 0 0xa002c0068003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39445 : (runProg 6 (evenMask 217) (s39445,get4 s39445 0) p39445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h67 h85 h89 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s39445 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3351,Z7151,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1016,Z5015,(R Z7661 u85 85),Z1016⟩,⟨Z1860,Z5585,Z1860,Z1860⟩,⟨(R u48 Z2471 48),Z6544,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u5 Z315 5),Z3572,Z7312,(R u5 Z315 5)⟩,⟨(R u32 Z1219 32),Z5152,Z7781,(R u32 Z1219 32)⟩,⟨Z2006,Z5826,Z2006,Z2006⟩,⟨(R u113 Z2708 113),Z6786,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z548,Z3826,(R Z7440 u89 89),Z548⟩,⟨Z1485,Z5286,Z1485,Z1485⟩,⟨(R u122 Z2178 122),Z6076,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z2839,Z6912,Z2839,Z2839⟩⟩,⟨⟨Z735,Z4808,Z7540,Z735⟩,⟨(R u96 Z1645 96),Z5431,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,(R Z6354 u85 85),Z2332,Z2332⟩,⟨Z3109,(R Z7041 u85 85),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3428,Z7198,(R (R Z162 u2 2) u3 3)⟩,⟨(R u5 Z1045 5),Z5058,(R Z7691 u89 89),(R u5 Z1045 5)⟩,⟨(R Z1918 u97 97),Z5691,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3641,(R Z7345 u89 89),Z356⟩,⟨Z1315,Z5184,Z7829,Z1315⟩,⟨Z2028,Z5865,Z2028,Z2028⟩,⟨Z2763,Z6811,Z2763,Z2763⟩⟩,⟨⟨Z606,Z3868,Z7462,Z606⟩,⟨(R u32 Z1530 32),Z5306,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u123 Z2225 123),Z6148,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z2892,Z6945,Z2892,Z2892⟩⟩,⟨⟨Z765,Z4866,(R Z7574 u85 85),Z765⟩,⟨(R (R Z1733 u33 33) u50 50),Z5467,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2350 48),Z6416,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3157 u121 121),Z7072,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3463,(R Z7240 u89 89),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1139,Z5082,(R Z7713 u89 89),Z1139⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R u113 Z2604 113),Z6716,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z403,Z3680,Z7398,Z403⟩,⟨(R u123 Z1395 123),Z5217,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2065 112),Z5963,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2783,(R Z6833 u89 89),Z2783,Z2783⟩⟩,⟨⟨(R u5 Z638 5),Z4734,Z7492,(R u5 Z638 5)⟩,⟨Z1572,Z5362,Z1572,Z1572⟩,⟨(R u48 Z2254 48),(R Z6246 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6974 u85 85),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4915,Z7597,(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5524,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2388 112),(R Z6460 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3208,Z7099,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z287,Z3510,Z7268,Z287⟩,⟨Z1173,Z5122,Z7747,Z1173⟩,⟨Z1973,Z5767,Z1973,Z1973⟩,⟨Z2661,Z6747,Z2661,Z2661⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3761,Z7422,(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z5256,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨Z2819,Z6865,Z2819,Z2819⟩⟩,⟨⟨Z689,Z4766,(R Z7515 u89 89),Z689⟩,⟨(R u96 Z1605 96),Z5396,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2305,Z6315,Z2305,Z2305⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6996,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4951,(R (R Z7639 u85 85) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5555,Z1828,Z1828⟩,⟨(R u112 Z2430 112),(R Z6494 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7122 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3392,Z7157,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1025,Z5030,(R Z7667 u85 85),Z1025⟩,⟨Z1866,Z5624,Z1866,Z1866⟩,⟨(R u112 Z2475 112),Z6568,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u67 Z332 67),Z3613,(R Z7321 u89 89),(R u67 Z332 67)⟩,⟨(R u96 Z1235 96),Z5166,Z7798,(R u96 Z1235 96)⟩,⟨Z2015,Z5834,Z2015,Z2015⟩,⟨(R u113 Z2719 113),(R Z6794 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3830,Z7446,(R Z561 u73 73)⟩,⟨Z1508,Z5291,Z1508,Z1508⟩,⟨(R u122 Z2182 122),Z6104,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z2864,Z6927,Z2864,Z2864⟩⟩,⟨⟨Z739,Z4812,Z7547,Z739⟩,⟨(R u96 Z1649 96),Z5435,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,Z6368,Z2336,Z2336⟩,⟨(R u57 Z3117 57),Z7046,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3434,Z7220,(R u67 Z172 67)⟩,⟨Z1095,Z5062,(R Z7697 u89 89),Z1095⟩,⟨(R (R Z1923 u69 69) u97 97),Z5703,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2549 113),Z6632,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3647,Z7354,Z365⟩,⟨(R u122 Z1348 122),Z5192,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2035 48),Z5870,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2770,(R Z6819 u85 85),Z2770,Z2770⟩⟩,⟨⟨Z616,Z3876,Z7468,Z616⟩,⟨(R u32 Z1534 32),Z5314,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u123 Z2229 123),Z6168,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u122 Z2983 122),Z6954,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z774,Z4882,(R Z7580 u89 89),Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5473,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6432,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3168,Z7076,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3488,Z7248,(R u5 (R u1 Z206 1) 5)⟩,⟨(R Z1144 u85 85),Z5091,(R Z7722 u89 89),(R Z1144 u85 85)⟩,⟨Z1958,Z5745,Z1958,Z1958⟩,⟨(R u113 Z2614 113),Z6723,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,Z3715,Z7402,Z471⟩,⟨(R Z1407 u89 89),Z5230,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2073 112),(R Z5982 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2787,Z6840,Z2787,Z2787⟩⟩,⟨⟨Z660,Z4744,(R (R Z7501 u85 85) u89 89),Z660⟩,⟨(R u32 Z1576 32),Z5373,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z6274,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 Z3031 123),(R Z6978 u85 85),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z920,Z4923,Z7611,Z920⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨(R u48 Z2402 48),(R Z6464 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3235,(R Z7108 u85 85),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3521,Z7274,(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1196 u85 85),Z5133,Z7753,(R Z1196 u85 85)⟩,⟨Z1977,Z5785,Z1977,Z1977⟩,⟨Z2666,Z6757,Z2666,Z2666⟩⟩,⟨⟨Z518,Z3793,(R Z7426 u85 85),Z518⟩,⟨(R u96 Z1456 96),Z5262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2159 u58 58),Z6042,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2823,Z6885,Z2823,Z2823⟩⟩,⟨⟨Z695,Z4777,(R Z7521 u89 89),Z695⟩,⟨(R u32 Z1627 32),Z5404,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2314,Z6320,Z2314,Z2314⟩,⟨(R (R Z3073 u58 58) u59 59),Z7004,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z971,Z4968,(R Z7645 u85 85),Z971⟩,⟨Z1844,Z5563,Z1844,Z1844⟩,⟨(R u112 Z2434 112),(R Z6503 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7128,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3397,Z7166,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1030,Z5036,(R Z7673 u85 85),Z1030⟩,⟨Z1870,Z5670,Z1870,Z1870⟩,⟨(R u112 Z2479 112),Z6584,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z336,Z3617,(R Z7334 u85 85),Z336⟩,⟨(R u96 Z1242 96),Z5172,Z7804,(R u96 Z1242 96)⟩,⟨Z2019,Z5841,Z2019,Z2019⟩,⟨Z2748,Z6798,Z2748,Z2748⟩⟩,⟨⟨Z586,Z3858,Z7452,Z586⟩,⟨(R Z1516 u85 85),Z5296,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2204,(R Z6121 u85 85),Z2204,Z2204⟩,⟨Z2870,(R Z6935 u89 89),Z2870,Z2870⟩⟩,⟨⟨Z746,Z4848,Z7563,Z746⟩,⟨(R u96 Z1653 96),Z5439,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2340,Z6384,Z2340,Z2340⟩,⟨Z3134,(R Z7056 u85 85),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3451,(R Z7230 u85 85),(R u67 Z176 67)⟩,⟨Z1114,Z5066,(R Z7701 u89 89),Z1114⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6656,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z375,Z3656,Z7369,Z375⟩,⟨(R u122 Z1353 122),Z5201,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2044 48),Z5887,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2775,(R Z6823 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z621,Z3880,Z7474,Z621⟩,⟨(R u96 Z1548 96),Z5332,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2235 123),Z6196,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u122 Z2988 122),(R Z6960 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4900,(R Z7584 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z5484,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2364 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3182,(R Z7083 u85 85),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3496,Z7253,(R u5 (R u1 Z213 1) 5)⟩,⟨Z1148,Z5103,Z7734,Z1148⟩,⟨Z1963,Z5750,Z1963,Z1963⟩,⟨Z2628,Z6733,Z2628,Z2628⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3733,Z7406,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5236,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2084,Z6004,Z2084,Z2084⟩,⟨Z2807,Z6849,Z2807,Z2807⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4756,(R Z7505 u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5381,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z6292,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u123 Z3035 123),(R Z6984 u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4931,Z7617,(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1800 67),Z5538,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2406 48),(R Z6470 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u123 Z3250 123),(R Z7112 u85 85),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3533,Z7289,(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1200 u85 85),Z5141,Z7769,(R Z1200 u85 85)⟩,⟨Z1992,Z5794,Z1992,Z1992⟩,⟨Z2673,Z6771,Z2673,Z2673⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3800,(R Z7430 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨Z1472,Z5266,Z1472,Z1472⟩,⟨Z2167,(R Z6056 u85 85),Z2167,Z2167⟩,⟨Z2831,Z6893,Z2831,Z2831⟩⟩,⟨⟨Z706,Z4785,Z7527,Z706⟩,⟨(R u32 Z1633 32),Z5411,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2319,Z6328,Z2319,Z2319⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7015,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z989,Z4975,(R Z7651 u85 85),Z989⟩,⟨Z1848,Z5570,Z1848,Z1848⟩,⟨(R u48 Z2456 48),(R Z6512 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3324,Z7137,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3420,(R Z7190 u85 85),Z158⟩,⟨Z1038,Z5053,(R Z7684 u85 85),Z1038⟩,⟨(R (R Z1892 u33 33) u53 53),Z5683,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6602,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z346,Z3632,(R Z7338 u85 85),Z346⟩,⟨(R u57 Z1258 57),Z5179,Z7818,(R u57 Z1258 57)⟩,⟨Z2024,Z5858,Z2024,Z2024⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6807 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z591,Z3862,Z7456,Z591⟩,⟨(R u32 Z1520 32),Z5302,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨Z2887,Z6939,Z2887,Z2887⟩⟩,⟨⟨Z761,Z4858,(R Z7570 u85 85),Z761⟩,⟨(R u96 Z1657 96),Z5454,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2344,(R Z6402 u85 85),Z2344,Z2344⟩,⟨(R Z3152 u121 121),Z7067,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z186,Z3456,(R Z7234 u85 85),Z186⟩,⟨Z1133,Z5070,(R Z7707 u89 89),Z1133⟩,⟨Z1948,Z5724,Z1948,Z1948⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6676,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z380,Z3672,Z7376,Z380⟩,⟨Z1374,Z5208,Z1374,Z1374⟩,⟨(R u48 Z2050 48),Z5951,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2779,(R Z6829 u89 89),Z2779,Z2779⟩⟩,⟨⟨Z628,Z3884,Z7485,Z628⟩,⟨(R u96 Z1558 96),Z5338,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6230,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u122 Z2992 122),Z6970,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4907,Z7591,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5503,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2378 112),(R Z6454 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u122 Z3191 122),Z7088,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z261,Z3503,Z7264,Z261⟩,⟨Z1163,Z5110,Z7741,Z1163⟩,⟨Z1969,Z5759,Z1969,Z1969⟩,⟨Z2648,Z6739,Z2648,Z2648⟩⟩,⟨⟨Z501,Z3756,(R Z7412 u89 89),Z501⟩,⟨(R u32 Z1432 32),Z5248,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6026,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6859,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z677,Z4762,(R Z7511 u85 85),Z677⟩,⟨(R u96 Z1601 96),Z5391,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),(R Z6306 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u123 Z3045 123),(R Z6988 u89 89),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z941,Z4940,(R (R Z7635 u85 85) u89 89),Z941⟩,⟨Z1818,Z5543,Z1818,Z1818⟩,⟨(R u48 Z2410 48),(R Z6480 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3264,(R Z7118 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z308,Z3555,Z7299,Z308⟩,⟨(R u32 Z1210 32),Z5145,Z7775,(R u32 Z1210 32)⟩,⟨Z1997,Z5813,Z1997,Z1997⟩,⟨Z2677,(R Z6782 u89 89),Z2677,Z2677⟩⟩,⟨⟨Z544,Z3816,(R Z7436 u89 89),Z544⟩,⟨Z1480,Z5275,Z1480,Z1480⟩,⟨Z2171,Z6064,Z2171,Z2171⟩,⟨Z2835,(R Z6905 u85 85),Z2835,Z2835⟩⟩,⟨⟨Z720,Z4803,Z7533,Z720⟩,⟨(R u32 Z1640 32),Z5418,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2328,Z6336,Z2328,Z2328⟩,⟨(R u122 Z3092 122),Z7021,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z999,Z4998,(R Z7655 u85 85),Z999⟩,⟨Z1856,Z5579,Z1856,Z1856⟩,⟨(R u48 Z2461 48),Z6536,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3352,Z7152,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1017,Z5017,(R Z7662 u85 85),Z1017⟩,⟨Z1863,Z5586,Z1863,Z1863⟩,⟨(R u112 Z2472 112),Z6548,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u5 Z316 5),Z3575,Z7313,(R u5 Z316 5)⟩,⟨(R u32 Z1221 32),Z5156,Z7783,(R u32 Z1221 32)⟩,⟨Z2007,Z5827,Z2007,Z2007⟩,⟨(R u113 Z2712 113),Z6787,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u67 Z556 67),Z3827,(R Z7443 u89 89),(R u67 Z556 67)⟩,⟨Z1486,Z5287,Z1486,Z1486⟩,⟨(R u122 Z2179 122),Z6084,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2840,Z6918,Z2840,Z2840⟩⟩,⟨⟨Z736,Z4809,Z7542,Z736⟩,⟨(R u96 Z1646 96),Z5432,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,(R Z6356 u85 85),Z2333,Z2333⟩,⟨(R u57 Z3111 57),(R Z7042 u89 89),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3430,Z7214,(R (R Z163 u2 2) u3 3)⟩,⟨(R u5 Z1050 5),Z5059,(R Z7692 u89 89),(R u5 Z1050 5)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5692,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2507 113),Z6612,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3642,(R Z7347 u89 89),Z357⟩,⟨(R Z1329 u58 58),Z5185,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2029,Z5866,Z2029,Z2029⟩,⟨Z2764,Z6814,Z2764,Z2764⟩⟩,⟨⟨Z612,Z3873,Z7463,Z612⟩,⟨(R u32 Z1531 32),Z5308,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,Z6152,Z2226,Z2226⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6946,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z771,Z4867,(R Z7577 u85 85),Z771⟩,⟨(R (R Z1734 u2 2) u33 33),Z5468,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2351 48),Z6418,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3158,Z7073,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3464,(R Z7242 u89 89),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1140,Z5083,(R Z7714 u89 89),Z1140⟩,⟨Z1955,Z5738,Z1955,Z1955⟩,⟨(R u113 Z2605 113),(R Z6719 u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z404,Z3684,(R Z7399 u85 85),Z404⟩,⟨(R u123 Z1404 123),Z5221,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2067 112),Z5964,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2784,(R Z6834 u89 89),Z2784,Z2784⟩⟩,⟨⟨Z647,Z4736,Z7494,Z647⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),(R Z6248 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6975 u85 85),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4916,Z7598,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5525,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2389 112),(R Z6461 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3211,Z7100,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z288,Z3512,Z7271,Z288⟩,⟨Z1184,Z5127,Z7748,Z1184⟩,⟨Z1974,Z5773,Z1974,Z1974⟩,⟨Z2663,(R Z6752 u85 85),Z2663,Z2663⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3762,(R (R Z7423 u85 85) u89 89),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z5257,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2151,Z6036,Z2151,Z2151⟩,⟨Z2820,Z6868,Z2820,Z2820⟩⟩,⟨⟨Z692,Z4767,(R Z7516 u89 89),Z692⟩,⟨(R u96 Z1606 96),Z5397,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2310,Z6316,Z2310,Z2310⟩,⟨(R u123 Z3050 123),Z7000,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z967,Z4952,(R (R Z7642 u85 85) u89 89),Z967⟩,⟨Z1834,Z5558,Z1834,Z1834⟩,⟨(R u112 Z2431 112),(R Z6496 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7123 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3393,Z7158,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1027,Z5032,(R Z7668 u85 85),Z1027⟩,⟨Z1867,Z5649,Z1867,Z1867⟩,⟨(R u112 Z2476 112),Z6570,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u67 Z333 67),Z3614,Z7324,(R u67 Z333 67)⟩,⟨(R u96 Z1236 96),Z5167,Z7799,(R u96 Z1236 96)⟩,⟨Z2016,Z5836,Z2016,Z2016⟩,⟨(R u113 Z2724 113),(R Z6795 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z565,Z3831,Z7447,Z565⟩,⟨(R (R Z1513 u85 85) u89 89),Z5292,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2184,Z6108,Z2184,Z2184⟩,⟨Z2865,Z6932,Z2865,Z2865⟩⟩,⟨⟨Z740,Z4819,Z7548,Z740⟩,⟨(R u96 Z1650 96),Z5436,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2337,Z6370,Z2337,Z2337⟩,⟨Z3121,Z7047,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3436,(R (R Z7227 u85 85) u89 89),(R u67 Z173 67)⟩,⟨Z1101,Z5063,(R Z7698 u89 89),Z1101⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6640,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z366,Z3649,Z7356,Z366⟩,⟨(R u122 Z1349 122),Z5196,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2038 48),Z5871,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2771,(R Z6820 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z617,Z3877,Z7469,Z617⟩,⟨(R u32 Z1535 32),Z5329,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R u122 Z2984 122),Z6955,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z775,Z4888,(R Z7581 u89 89),Z775⟩,⟨Z1749,Z5477,Z1749,Z1749⟩,⟨(R u48 Z2361 48),Z6436,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3179 u58 58),Z7078,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3489,Z7249,(R u5 (R u1 Z207 1) 5)⟩,⟨(R Z1145 u85 85),Z5097,(R Z7726 u89 89),(R Z1145 u85 85)⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6724,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z472,Z3716,Z7403,Z472⟩,⟨(R u32 Z1418 32),Z5231,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2074 112),Z5992,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2795,Z6841,Z2795,Z2795⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4751,(R Z7502 u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5374,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6276,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 Z3032 123),(R Z6981 u85 85),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z922,Z4926,Z7612,Z922⟩,⟨Z1797,Z5532,Z1797,Z1797⟩,⟨(R u48 Z2403 48),(R Z6465 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3236 u59 59),(R Z7109 u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3527,Z7277,(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1197 u85 85),Z5136,Z7755,(R Z1197 u85 85)⟩,⟨Z1984,Z5787,Z1984,Z1984⟩,⟨Z2670,Z6763,Z2670,Z2670⟩⟩,⟨⟨Z519,Z3794,(R Z7427 u85 85),Z519⟩,⟨(R u96 Z1457 96),Z5263,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2162 u58 58),Z6048,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2827,Z6886,Z2827,Z2827⟩⟩,⟨⟨Z697,Z4779,Z7523,Z697⟩,⟨(R u32 Z1628 32),Z5406,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2315,Z6322,Z2315,Z2315⟩,⟨(R (R Z3075 u58 58) u59 59),Z7008,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u67 Z972 67),Z4971,(R Z7646 u85 85),(R u67 Z972 67)⟩,⟨Z1845,Z5564,Z1845,Z1845⟩,⟨(R u112 Z2435 112),(R Z6504 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3399,(R Z7176 u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1031,Z5041,(R Z7674 u85 85),Z1031⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u112 Z2480 112),Z6588,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u67 Z343 67),Z3618,(R Z7335 u85 85),(R u67 Z343 67)⟩,⟨(R u96 Z1244 96),Z5173,Z7807,(R u96 Z1244 96)⟩,⟨Z2020,Z5849,Z2020,Z2020⟩,⟨Z2749,Z6800,Z2749,Z2749⟩⟩,⟨⟨Z587,Z3859,Z7453,Z587⟩,⟨(R (R Z1517 u85 85) u89 89),Z5298,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2211,(R Z6122 u85 85),Z2211,Z2211⟩,⟨Z2873,Z6936,Z2873,Z2873⟩⟩,⟨⟨Z747,Z4849,(R (R Z7567 u85 85) u89 89),Z747⟩,⟨(R u96 Z1654 96),Z5440,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2341,Z6388,Z2341,Z2341⟩,⟨Z3139,(R Z7057 u89 89),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3452,(R Z7231 u85 85),(R u67 Z177 67)⟩,⟨Z1116,Z5067,(R Z7704 u89 89),Z1116⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z377,Z3660,Z7370,Z377⟩,⟨(R Z1354 u89 89),Z5202,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2045 48),Z5895,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2776,(R Z6824 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z622,Z3881,Z7478,Z622⟩,⟨(R u96 Z1549 96),Z5333,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,⟨(R u122 Z2989 122),Z6963,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4902,(R Z7587 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5486,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2375 112),(R (R Z6451 u85 85) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3184 u58 58),(R Z7084 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z247,Z3498,Z7256,Z247⟩,⟨Z1152,Z5107,Z7735,Z1152⟩,⟨Z1966,Z5751,Z1966,Z1966⟩,⟨Z2645,(R Z6736 u85 85),Z2645,Z2645⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3735,Z7407,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5242,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u57 Z2086 57),Z6008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6855,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4757,(R Z7506 u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5386,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z6298,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u123 Z3042 123),(R Z6985 u89 89),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4932,Z7619,(R (R Z933 u66 66) u81 81)⟩,⟨(R u67 Z1809 67),Z5539,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2407 48),(R Z6472 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3252,(R Z7113 u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3534,Z7293,(R Z299 u66 66)⟩,⟨Z1201,Z5142,Z7770,Z1201⟩,⟨Z1993,Z5795,Z1993,Z1993⟩,⟨Z2674,Z6778,Z2674,Z2674⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3810,(R Z7433 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z5267,Z1476,Z1476⟩,⟨(R u122 Z2168 122),(R Z6058 u89 89),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2832,Z6894,Z2832,Z2832⟩⟩,⟨⟨Z714,Z4789,Z7530,Z714⟩,⟨(R u32 Z1635 32),Z5414,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2320,Z6330,Z2320,Z2320⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7016,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z992,Z4994,(R Z7652 u85 85),Z992⟩,⟨Z1850,Z5571,Z1850,Z1850⟩,⟨(R u48 Z2457 48),(R Z6516 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3422,Z7192,Z159⟩,⟨Z1039,Z5055,(R Z7688 u89 89),Z1039⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨(R u112 Z2484 112),Z6603,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3633,(R Z7339 u85 85),(R Z350 u69 69)⟩,⟨(R u57 Z1261 57),Z5181,Z7819,(R u57 Z1261 57)⟩,⟨Z2025,Z5859,Z2025,Z2025⟩,⟨(R (R Z2756 u50 50) u53 53),Z6808,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z593,Z3863,Z7457,Z593⟩,⟨(R u32 Z1521 32),Z5303,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u123 Z2218 123),Z6138,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z2888,Z6940,Z2888,Z2888⟩⟩,⟨⟨Z762,Z4860,(R Z7571 u85 85),Z762⟩,⟨(R u96 Z1658 96),Z5459,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2345,(R Z6404 u85 85),Z2345,Z2345⟩,⟨(R Z3153 u121 121),Z7068,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z187,Z3458,(R Z7237 u85 85),Z187⟩,⟨Z1134,Z5071,(R Z7708 u89 89),Z1134⟩,⟨Z1950,Z5727,Z1950,Z1950⟩,⟨(R u113 Z2558 113),Z6686,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3675,Z7382,Z382⟩,⟨Z1377,Z5209,Z1377,Z1377⟩,⟨(R u112 Z2058 112),Z5954,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2780,(R Z6830 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u5 Z632 5),Z3885,(R Z7489 u85 85),(R u5 Z632 5)⟩,⟨(R u96 Z1559 96),Z5356,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6236,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z6971 u85 85) u89 89),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4909,Z7592,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u112 Z2385 112),(R Z6456 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3193,Z7094,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z262,Z3505,Z7265,Z262⟩,⟨Z1164,Z5113,Z7742,Z1164⟩,⟨Z1970,Z5760,Z1970,Z1970⟩,⟨(R (R Z2651 u50 50) u51 51),Z6740,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z504,Z3758,Z7415,Z504⟩,⟨(R u96 Z1440 96),Z5250,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6028,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2815,Z6862,Z2815,Z2815⟩⟩,⟨⟨Z678,Z4763,(R Z7512 u89 89),Z678⟩,⟨(R u96 Z1602 96),Z5393,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),(R Z6308 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z6991 u89 89),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4942,(R (R Z7636 u85 85) u89 89),(R (R Z957 u3 3) u17 17)⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨(R u48 Z2411 48),(R Z6489 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z309,Z3559,Z7306,Z309⟩,⟨(R u32 Z1215 32),Z5146,Z7776,(R u32 Z1215 32)⟩,⟨Z1999,Z5815,Z1999,Z1999⟩,⟨Z2678,Z6783,Z2678,Z2678⟩⟩,⟨⟨Z545,Z3818,(R Z7437 u89 89),Z545⟩,⟨Z1482,Z5280,Z1482,Z1482⟩,⟨(R u122 Z2172 122),Z6066,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z2836,(R Z6906 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z721,Z4804,Z7535,Z721⟩,⟨(R u32 Z1642 32),Z5423,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,Z6346,Z2329,Z2329⟩,⟨Z3105,Z7026,Z3105,Z3105⟩⟩,⟨⟨Z1005,Z5000,(R Z7656 u85 85),Z1005⟩,⟨Z1857,Z5581,Z1857,Z1857⟩,⟨(R u48 Z2462 48),Z6538,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3357,Z7153,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1018,Z5020,(R Z7663 u85 85),Z1018⟩,⟨Z1864,Z5597,Z1864,Z1864⟩,⟨(R u112 Z2473 112),Z6552,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3579,Z7319,Z320⟩,⟨(R u96 Z1229 96),Z5160,Z7786,(R u96 Z1229 96)⟩,⟨Z2009,Z5832,Z2009,Z2009⟩,⟨(R u113 Z2713 113),Z6792,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3828,Z7444,Z557⟩,⟨Z1489,Z5288,Z1489,Z1489⟩,⟨Z2180,Z6088,Z2180,Z2180⟩,⟨Z2841,(R Z6920 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z737,Z4810,Z7545,Z737⟩,⟨(R u96 Z1647 96),Z5433,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2334,Z6362,Z2334,Z2334⟩,⟨(R u57 Z3112 57),Z7044,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3432,(R Z7215 u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨(R u5 Z1056 5),Z5060,(R Z7693 u89 89),(R u5 Z1056 5)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5696,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2511 113),Z6616,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z359,Z3644,(R Z7348 u89 89),Z359⟩,⟨(R Z1333 u58 58),Z5186,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨Z2768,Z6817,Z2768,Z2768⟩⟩,⟨⟨Z613,Z3874,Z7464,Z613⟩,⟨(R u32 Z1532 32),Z5309,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u123 Z2227 123),Z6156,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z6948 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z772,Z4875,(R Z7578 u89 89),Z772⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5469,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6420,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3166,Z7074,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3465,(R Z7243 u89 89),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1142 u85 85),Z5087,(R Z7718 u89 89),(R Z1142 u85 85)⟩,⟨Z1956,Z5743,Z1956,Z1956⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6720 u89 89),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z405,Z3708,(R Z7400 u89 89),Z405⟩,⟨(R u123 Z1405 123),Z5224,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u112 Z2070 112),Z5970,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2785,(R Z6835 u89 89),Z2785,Z2785⟩⟩,⟨⟨Z648,Z4737,Z7497,Z648⟩,⟨(R u32 Z1574 32),Z5371,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z6264,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z2998 122),(R Z6976 u85 85),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4920,Z7604,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5528,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2390 112),(R Z6462 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3233 u59 59),Z7106,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z289,Z3515,Z7272,Z289⟩,⟨Z1192,Z5131,Z7749,Z1192⟩,⟨Z1975,Z5777,Z1975,Z1975⟩,⟨Z2664,(R Z6753 u89 89),Z2664,Z2664⟩⟩,⟨⟨(R Z511 u66 66),Z3763,(R Z7424 u85 85),(R Z511 u66 66)⟩,⟨(R u96 Z1451 96),Z5260,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2154,Z6038,Z2154,Z2154⟩,⟨Z2821,Z6870,Z2821,Z2821⟩⟩,⟨⟨Z693,Z4768,(R Z7517 u89 89),Z693⟩,⟨(R u96 Z1607 96),Z5399,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2311,Z6318,Z2311,Z2311⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7001,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R u67 Z968 67),Z4953,(R Z7643 u85 85),(R u67 Z968 67)⟩,⟨Z1840,Z5559,Z1840,Z1840⟩,⟨(R u112 Z2432 112),(R Z6501 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7124 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3394,Z7159,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1028,Z5034,(R Z7669 u85 85),Z1028⟩,⟨Z1868,Z5658,Z1868,Z1868⟩,⟨(R u112 Z2477 112),Z6572,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z334,Z3615,(R (R Z7332 u85 85) u89 89),Z334⟩,⟨(R u96 Z1238 96),Z5170,Z7802,(R u96 Z1238 96)⟩,⟨Z2017,Z5837,Z2017,Z2017⟩,⟨(R Z2731 u85 85),Z6796,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z567,Z3832,Z7448,Z567⟩,⟨(R (R Z1514 u85 85) u89 89),Z5293,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z2866,Z6933,Z2866,Z2866⟩⟩,⟨⟨Z741,Z4842,Z7551,Z741⟩,⟨(R u96 Z1651 96),Z5437,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2338,Z6372,Z2338,Z2338⟩,⟨(R u57 Z3124 57),Z7052,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3437,(R Z7228 u85 85),(R u67 Z174 67)⟩,⟨Z1102,Z5064,(R Z7699 u89 89),Z1102⟩,⟨Z1930,Z5706,Z1930,Z1930⟩,⟨(R u113 Z2551 113),Z6651,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z3651,Z7361,Z372⟩,⟨Z1350,Z5197,Z1350,Z1350⟩,⟨(R u48 Z2039 48),Z5872,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2773,(R Z6821 u85 85),Z2773,Z2773⟩⟩,⟨⟨Z618,Z3878,Z7470,Z618⟩,⟨(R u96 Z1546 96),Z5330,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 Z2231 123),Z6175,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u122 Z2985 122),Z6958,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z777,Z4892,(R Z7582 u89 89),Z777⟩,⟨Z1750,Z5480,Z1750,Z1750⟩,⟨(R u48 Z2362 48),Z6448,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3180 u58 58),Z7081,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3491,Z7250,(R u5 (R u1 Z211 1) 5)⟩,⟨(R Z1146 u85 85),Z5100,(R Z7729 u89 89),(R Z1146 u85 85)⟩,⟨Z1960,Z5748,Z1960,Z1960⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6726,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z475,Z3719,Z7404,Z475⟩,⟨(R u32 Z1419 32),Z5233,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2076 112),Z5996,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2796,Z6847,Z2796,Z2796⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4753,(R Z7503 u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5376,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z6280,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 Z3033 123),(R Z6982 u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z927,Z4929,Z7613,Z927⟩,⟨(R u67 Z1798 67),Z5534,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2404 48),(R Z6466 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u123 Z3248 123),(R Z7110 u85 85),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3528,Z7282,(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1198 u85 85),Z5137,Z7758,(R Z1198 u85 85)⟩,⟨Z1989,Z5788,Z1989,Z1989⟩,⟨Z2671,(R Z6767 u85 85),Z2671,Z2671⟩⟩,⟨⟨Z522,Z3795,(R Z7428 u85 85),Z522⟩,⟨(R u96 Z1458 96),Z5264,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨Z2828,(R Z6889 u85 85),Z2828,Z2828⟩⟩,⟨⟨Z702,Z4780,Z7524,Z702⟩,⟨(R u32 Z1629 32),Z5407,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2316,Z6324,Z2316,Z2316⟩,⟨(R Z3077 u59 59),Z7009,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R u67 Z979 67),Z4972,(R Z7647 u85 85),(R u67 Z979 67)⟩,⟨Z1846,Z5565,Z1846,Z1846⟩,⟨(R u112 Z2436 112),(R Z6508 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3320,Z7130,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3412,Z7180,(R u67 Z139 67)⟩,⟨Z1036,Z5043,(R Z7677 u85 85),Z1036⟩,⟨Z1873,Z5679,Z1873,Z1873⟩,⟨(R u112 Z2481 112),Z6600,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3619,(R Z7336 u85 85),(R u67 Z344 67)⟩,⟨(R u96 Z1245 96),Z5177,Z7811,(R u96 Z1245 96)⟩,⟨Z2022,Z5851,Z2022,Z2022⟩,⟨Z2750,Z6805,Z2750,Z2750⟩⟩,⟨⟨Z588,Z3860,Z7454,Z588⟩,⟨(R (R Z1518 u85 85) u89 89),Z5299,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2212 u59 59),(R Z6124 u85 85),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2876,Z6937,Z2876,Z2876⟩⟩,⟨⟨Z748,Z4854,(R Z7568 u85 85),Z748⟩,⟨(R u96 Z1655 96),Z5442,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,Z6398,Z2342,Z2342⟩,⟨Z3145,Z7060,Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z184,Z3454,(R Z7232 u85 85),Z184⟩,⟨Z1119,Z5068,(R Z7705 u89 89),Z1119⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6670,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z378,Z3663,Z7371,Z378⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z5930,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2777,(R Z6825 u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u5 Z626 5),Z3882,Z7479,(R u5 Z626 5)⟩,⟨(R u96 Z1556 96),Z5336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨(R u122 Z2990 122),Z6964,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4903,Z7589,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5487,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2376 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u122 Z3189 122),Z7085,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3500,Z7257,(R u5 Z249 5)⟩,⟨Z1160,Z5108,Z7737,Z1160⟩,⟨Z1967,Z5757,Z1967,Z1967⟩,⟨Z2646,(R Z6737 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z497,Z3739,Z7410,Z497⟩,⟨(R u32 Z1430 32),Z5243,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2110,Z6012,Z2110,Z2110⟩,⟨(R (R Z2809 u51 51) u53 53),Z6856,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z671,Z4760,(R Z7507 u85 85),Z671⟩,⟨(R u96 Z1599 96),Z5389,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),(R Z6302 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u123 Z3043 123),(R Z6986 u89 89),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4933,(R (R Z7633 u85 85) u89 89),(R (R Z934 u66 66) u81 81)⟩,⟨(R u67 Z1811 67),Z5540,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u48 Z2408 48),(R Z6474 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u123 Z3255 123),(R Z7114 u85 85),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨Z300,Z3536,(R Z7295 u85 85),Z300⟩,⟨(R u32 Z1206 32),Z5143,Z7771,(R u32 Z1206 32)⟩,⟨Z1994,Z5810,Z1994,Z1994⟩,⟨Z2675,Z6779,Z2675,Z2675⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3811,(R Z7434 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨Z1477,Z5271,Z1477,Z1477⟩,⟨Z2169,Z6062,Z2169,Z2169⟩,⟨Z2833,Z6897,Z2833,Z2833⟩⟩,⟨⟨Z715,Z4800,Z7531,Z715⟩,⟨(R u32 Z1636 32),Z5416,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2326,Z6332,Z2326,Z2326⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7017,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z993,Z4995,(R Z7653 u85 85),Z993⟩,⟨Z1852,Z5575,Z1852,Z1852⟩,⟨(R u48 Z2458 48),(R Z6520 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,Z7139,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3424,Z7194,Z160⟩,⟨Z1040,Z5056,(R Z7689 u89 89),Z1040⟩,⟨Z1905,Z5686,Z1905,Z1905⟩,⟨(R u112 Z2485 112),Z6604,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z353,Z3635,(R Z7342 u85 85),Z353⟩,⟨(R (R Z1275 u9 9) u17 17),Z5182,Z7822,(R (R Z1275 u9 9) u17 17)⟩,⟨Z2026,Z5862,Z2026,Z2026⟩,⟨(R (R Z2757 u50 50) u53 53),Z6809,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z594,Z3864,Z7460,Z594⟩,⟨(R u32 Z1522 32),Z5304,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2219,Z6140,Z2219,Z2219⟩,⟨Z2890,Z6941,Z2890,Z2890⟩⟩,⟨⟨Z763,Z4862,(R Z7572 u85 85),Z763⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨Z2348,(R Z6408 u89 89),Z2348,Z2348⟩,⟨(R Z3154 u121 121),(R Z7070 u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3460,(R Z7238 u89 89),(R Z193 u66 66)⟩,⟨Z1137,Z5072,(R Z7711 u89 89),Z1137⟩,⟨Z1951,Z5728,Z1951,Z1951⟩,⟨(R u113 Z2602 113),Z6688,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,Z3677,Z7391,Z383⟩,⟨(R Z1383 u59 59),Z5211,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u112 Z2061 112),Z5956,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2781,(R Z6831 u89 89),Z2781,Z2781⟩⟩,⟨⟨(R u5 Z633 5),Z3886,(R Z7490 u89 89),(R u5 Z633 5)⟩,⟨(R u96 Z1560 96),Z5357,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6244,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z6972 u85 85),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4910,Z7593,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u112 Z2386 112),(R Z6457 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u122 Z3202 122),(R Z7095 u85 85),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨Z263,Z3506,Z7266,Z263⟩,⟨Z1167,Z5114,Z7743,Z1167⟩,⟨Z1971,Z5764,Z1971,Z1971⟩,⟨(R (R Z2652 u50 50) u51 51),Z6741,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3759,Z7416,(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z5251,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6030,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2816,Z6863,Z2816,Z2816⟩⟩,⟨⟨Z679,Z4764,(R Z7513 u89 89),Z679⟩,⟨(R u96 Z1603 96),Z5394,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6310,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z6993,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4946,(R (R Z7637 u85 85) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5548,Z1821,Z1821⟩,⟨(R u112 Z2428 112),(R Z6490 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z310,Z3564,(R Z7309 u89 89),Z310⟩,⟨(R u32 Z1216 32),Z5147,Z7777,(R u32 Z1216 32)⟩,⟨Z2002,Z5816,Z2002,Z2002⟩,⟨Z2679,Z6784,Z2679,Z2679⟩⟩,⟨⟨(R u67 Z546 67),Z3821,(R Z7438 u89 89),(R u67 Z546 67)⟩,⟨Z1483,Z5284,Z1483,Z1483⟩,⟨(R u122 Z2176 122),Z6072,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z2837,Z6907,Z2837,Z2837⟩⟩,⟨⟨Z723,Z4806,Z7538,Z723⟩,⟨(R u96 Z1643 96),Z5427,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,Z6348,Z2330,Z2330⟩,⟨(R u57 Z3106 57),Z7030,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1014,Z5001,(R Z7659 u85 85),Z1014⟩,⟨Z1858,Z5582,Z1858,Z1858⟩,⟨(R u48 Z2463 48),Z6540,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3359,Z7154,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1019,Z5028,(R Z7666 u85 85),Z1019⟩,⟨Z1865,Z5603,Z1865,Z1865⟩,⟨(R u112 Z2474 112),Z6556,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u67 Z331 67),Z3589,(R Z7320 u85 85),(R u67 Z331 67)⟩,⟨(R u96 Z1232 96),Z5164,Z7797,(R u96 Z1232 96)⟩,⟨Z2014,Z5833,Z2014,Z2014⟩,⟨(R u113 Z2718 113),Z6793,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u67 Z558 67),Z3829,Z7445,(R u67 Z558 67)⟩,⟨Z1502,Z5290,Z1502,Z1502⟩,⟨(R u122 Z2181 122),Z6100,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z2862,(R Z6921 u89 89),Z2862,Z2862⟩⟩,⟨⟨Z738,Z4811,Z7546,Z738⟩,⟨(R u96 Z1648 96),Z5434,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,Z6364,Z2335,Z2335⟩,⟨Z3115,Z7045,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3433,(R Z7216 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5061,(R Z7696 u89 89),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5697,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6628,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨Z360,Z3645,(R Z7349 u89 89),Z360⟩,⟨Z1347,Z5189,Z1347,Z1347⟩,⟨(R u48 Z2032 48),Z5868,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2769,(R (R Z6818 u85 85) u89 89),Z2769,Z2769⟩⟩,⟨⟨Z614,Z3875,Z7467,Z614⟩,⟨(R u32 Z1533 32),Z5312,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2228,Z6166,Z2228,Z2228⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6952,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z773,Z4876,(R Z7579 u89 89),Z773⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5470,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2359 48),Z6428,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3167,Z7075,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3467,(R Z7244 u89 89),(R u5 (R u1 Z205 1) 5)⟩,⟨(R Z1143 u85 85),Z5089,(R Z7719 u89 89),(R Z1143 u85 85)⟩,⟨Z1957,Z5744,Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6721,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z3710,Z7401,Z459⟩,⟨(R u123 Z1406 123),Z5228,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2071 112),(R Z5981 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2786,(R Z6838 u89 89),Z2786,Z2786⟩⟩,⟨⟨Z654,Z4743,Z7500,Z654⟩,⟨(R u32 Z1575 32),Z5372,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z6272,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3030 123),(R Z6977 u85 85),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4921,Z7605,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5530,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2401,(R Z6463 u85 85),Z2401,Z2401⟩,⟨(R Z3234 u59 59),(R (R Z7107 u85 85) u89 89),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z293,Z3519,Z7273,Z293⟩,⟨(R Z1195 u85 85),Z5132,Z7750,(R Z1195 u85 85)⟩,⟨Z1976,Z5778,Z1976,Z1976⟩,⟨Z2665,Z6756,Z2665,Z2665⟩⟩,⟨⟨Z512,Z3764,(R Z7425 u85 85),Z512⟩,⟨(R u96 Z1452 96),Z5261,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2158,Z6040,Z2158,Z2158⟩,⟨Z2822,Z6873,Z2822,Z2822⟩⟩,⟨⟨Z694,Z4773,(R Z7518 u89 89),Z694⟩,⟨(R u96 Z1608 96),Z5402,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2312,Z6319,Z2312,Z2312⟩,⟨Z3052,Z7002,Z3052,Z3052⟩⟩,⟨⟨(R u67 Z970 67),Z4959,(R Z7644 u85 85),(R u67 Z970 67)⟩,⟨Z1843,Z5562,Z1843,Z1843⟩,⟨(R u112 Z2433 112),(R Z6502 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7127 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3395,Z7162,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1029,Z5035,(R Z7672 u85 85),Z1029⟩,⟨Z1869,Z5666,Z1869,Z1869⟩,⟨(R u112 Z2478 112),Z6580,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z335,Z3616,(R Z7333 u85 85),Z335⟩,⟨(R u96 Z1241 96),Z5171,Z7803,(R u96 Z1241 96)⟩,⟨Z2018,Z5839,Z2018,Z2018⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨Z568,Z3854,Z7449,Z568⟩,⟨(R Z1515 u89 89),Z5294,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨Z2867,(R Z6934 u85 85),Z2867,Z2867⟩⟩,⟨⟨Z742,Z4847,Z7560,Z742⟩,⟨(R u96 Z1652 96),Z5438,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,Z6380,Z2339,Z2339⟩,⟨Z3133,Z7053,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3439,(R Z7229 u85 85),(R u67 Z175 67)⟩,⟨Z1105,Z5065,(R Z7700 u89 89),Z1105⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,⟨(R u113 Z2552 113),Z6652,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z374,Z3653,Z7362,Z374⟩,⟨(R u122 Z1351 122),Z5198,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2041 48),Z5879,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2774,(R Z6822 u85 85),Z2774,Z2774⟩⟩,⟨⟨(R u5 Z620 5),Z3879,Z7473,(R u5 Z620 5)⟩,⟨(R u96 Z1547 96),Z5331,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u123 Z2232 123),(R Z6192 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u122 Z2986 122),(R Z6959 u85 85),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4894,(R Z7583 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z5483,Z1755,Z1755⟩,⟨(R u48 Z2363 48),(R (R Z6449 u85 85) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3181 u58 58),Z7082,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3495,Z7252,(R u5 (R u1 Z212 1) 5)⟩,⟨Z1147,Z5101,Z7733,Z1147⟩,⟨Z1962,Z5749,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6730,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z3724,Z7405,Z478⟩,⟨(R u32 Z1420 32),Z5234,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z2797,Z6848,Z2797,Z2797⟩⟩,⟨⟨(R Z668 u69 69),Z4754,(R Z7504 u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5378,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z6290,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u123 Z3034 123),(R Z6983 u89 89),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4930,Z7614,(R (R Z930 u66 66) u81 81)⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R u48 Z2405 48),(R Z6468 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u123 Z3249 123),(R Z7111 u85 85),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3531,Z7286,(R Z297 u69 69)⟩,⟨Z1199,Z5140,Z7765,Z1199⟩,⟨Z1990,Z5792,Z1990,Z1990⟩,⟨Z2672,(R Z6768 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z531,Z3799,(R Z7429 u85 85),Z531⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨(R u122 Z2165 122),(R Z6054 u85 85),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2830,(R Z6890 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z705,Z4782,Z7525,Z705⟩,⟨(R u32 Z1632 32),Z5410,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2318,Z6326,Z2318,Z2318⟩,⟨(R Z3078 u58 58),Z7011,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z984 u81 81),Z4973,(R Z7648 u85 85),(R Z984 u81 81)⟩,⟨Z1847,Z5566,Z1847,Z1847⟩,⟨(R u112 Z2437 112),(R Z6510 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3322,Z7136,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3418,Z7188,Z141⟩,⟨Z1037,Z5046,(R Z7681 u85 85),Z1037⟩,⟨(R u5 Z1875 5),Z5680,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u112 Z2482 112),Z6601,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3620,(R Z7337 u85 85),(R u67 Z345 67)⟩,⟨(R u96 Z1247 96),Z5178,Z7814,(R u96 Z1247 96)⟩,⟨Z2023,Z5852,Z2023,Z2023⟩,⟨Z2754,(R Z6806 u85 85),Z2754,Z2754⟩⟩,⟨⟨Z590,Z3861,Z7455,Z590⟩,⟨Z1519,Z5301,Z1519,Z1519⟩,⟨(R Z2214 u59 59),(R Z6128 u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z2878,Z6938,Z2878,Z2878⟩⟩,⟨⟨Z749,Z4857,(R Z7569 u85 85),Z749⟩,⟨(R u96 Z1656 96),Z5453,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2343,Z6400,Z2343,Z2343⟩,⟨Z3151,Z7061,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z185,Z3455,(R Z7233 u85 85),Z185⟩,⟨Z1121,Z5069,(R Z7706 u89 89),Z1121⟩,⟨Z1946,Z5721,Z1946,Z1946⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6672,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z379,Z3668,Z7373,Z379⟩,⟨Z1368,Z5206,Z1368,Z1368⟩,⟨(R u48 Z2048 48),Z5934,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2778,(R Z6828 u85 85),Z2778,Z2778⟩⟩,⟨⟨(R u5 Z627 5),Z3883,Z7482,(R u5 Z627 5)⟩,⟨(R u96 Z1557 96),Z5337,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6216,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u122 Z2991 122),Z6966,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4904,Z7590,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5499,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2377 112),(R Z6453 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u122 Z3190 122),Z7087,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3501,Z7258,(R u5 Z257 5)⟩,⟨Z1161,Z5109,Z7740,Z1161⟩,⟨Z1968,Z5758,Z1968,Z1968⟩,⟨Z2647,Z6738,Z2647,Z2647⟩⟩,⟨⟨Z498,Z3741,(R Z7411 u85 85),Z498⟩,⟨(R u32 Z1431 32),Z5247,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6016,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6857,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z676,Z4761,(R Z7508 u85 85),Z676⟩,⟨(R u96 Z1600 96),Z5390,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),(R Z6304 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u123 Z3044 123),(R Z6987 u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z936,Z4935,(R (R Z7634 u85 85) u89 89),Z936⟩,⟨(R Z1812 u97 97),Z5541,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2409 48),(R Z6476 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3261,(R Z7117 u85 85),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z3540,(R Z7296 u89 89),(R u5 Z303 5)⟩,⟨(R u32 Z1209 32),Z5144,Z7772,(R u32 Z1209 32)⟩,⟨Z1996,Z5811,Z1996,Z1996⟩,⟨Z2676,(R Z6781 u85 85),Z2676,Z2676⟩⟩,⟨⟨(R u67 Z543 67),Z3813,(R Z7435 u89 89),(R u67 Z543 67)⟩,⟨Z1479,Z5272,Z1479,Z1479⟩,⟨(R u122 Z2170 122),Z6063,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2834,Z6900,Z2834,Z2834⟩⟩,⟨⟨Z719,Z4802,Z7532,Z719⟩,⟨(R u32 Z1638 32),Z5417,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2327,Z6334,Z2327,Z2327⟩,⟨(R u123 Z3086 123),Z7018,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z995,Z4996,(R Z7654 u85 85),Z995⟩,⟨Z1854,Z5576,Z1854,Z1854⟩,⟨(R u48 Z2459 48),(R Z6532 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3333,Z7144,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3427,Z7197,Z161⟩,⟨Z1041,Z5057,(R Z7690 u89 89),Z1041⟩,⟨Z1911,Z5687,Z1911,Z1911⟩,⟨(R u112 Z2487 112),Z6606,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z354,Z3639,(R Z7343 u89 89),Z354⟩,⟨Z1307,Z5183,Z7826,Z1307⟩,⟨Z2027,Z5864,Z2027,Z2027⟩,⟨(R (R Z2759 u50 50) u53 53),Z6810,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z595,Z3866,Z7461,Z595⟩,⟨(R u32 Z1523 32),Z5305,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u123 Z2223 123),Z6142,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z2891,Z6942,Z2891,Z2891⟩⟩,⟨⟨Z764,Z4864,(R Z7573 u85 85),Z764⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨(R u48 Z2349 48),Z6412,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3156 u121 121),(R Z7071 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3462,(R Z7239 u89 89),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1138,Z5074,(R Z7712 u89 89),Z1138⟩,⟨Z1953,Z5731,Z1953,Z1953⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6700,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z392,Z3679,Z7394,Z392⟩,⟨(R Z1385 u59 59),Z5214,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2064 112),Z5960,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2782,(R Z6832 u89 89),Z2782,Z2782⟩⟩,⟨⟨Z634,Z4733,Z7491,Z634⟩,⟨(R u96 Z1561 96),Z5361,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),(R Z6245 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6973 u85 85),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z883,Z4913,Z7596,Z883⟩,⟨(R (R Z1786 u33 33) u51 51),Z5521,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R Z6458 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u122 Z3203 122),(R Z7096 u89 89),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨Z267,Z3509,Z7267,Z267⟩,⟨Z1168,Z5116,Z7744,Z1168⟩,⟨Z1972,Z5765,Z1972,Z1972⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3760,Z7418,(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),Z5253,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨Z2818,Z6864,Z2818,Z2818⟩⟩,⟨⟨Z680,Z4765,(R Z7514 u89 89),Z680⟩,⟨(R u96 Z1604 96),Z5395,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6994,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4950,(R (R Z7638 u85 85) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨(R u112 Z2429 112),(R Z6492 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7121 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z3566,Z7310,(R u5 Z314 5)⟩,⟨(R u32 Z1218 32),Z5151,Z7778,(R u32 Z1218 32)⟩,⟨Z2004,Z5817,Z2004,Z2004⟩,⟨Z2680,Z6785,Z2680,Z2680⟩⟩,⟨⟨(R u67 Z547 67),Z3823,(R Z7439 u89 89),(R u67 Z547 67)⟩,⟨Z1484,Z5285,Z1484,Z1484⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨Z2838,Z6909,Z2838,Z2838⟩⟩,⟨⟨Z724,Z4807,Z7539,Z724⟩,⟨(R u96 Z1644 96),Z5430,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,Z6352,Z2331,Z2331⟩,⟨Z3108,Z7038,Z3108,Z3108⟩⟩,⟨⟨Z1015,Z5007,(R Z7660 u85 85),Z1015⟩,⟨Z1859,Z5583,Z1859,Z1859⟩,⟨(R u48 Z2465 48),Z6542,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3341,Z7148,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39445 ok39445)
