import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s23531 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 8043735265026314502172) (lf 188431) (lf 188431)) (node (lf 67624193450011) (lf 141300532297754) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353237) (lf 135247849275414) (lf 16980353237) (lf 16980353237)) (lf 140204578889951)) (node (node (lf 1270064574955225115) (lf 8043618178033072422952) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1613893) (lf 1126027460996972648) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 891802890870751258) (lf 128108474212521) (lf 128108474212521)) (lf 3277107)) (node (node (lf 11879653543) (lf 9372026955618059157562) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929432590) (lf 1098959680723648526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789224625) (lf 1125991174495617062) (lf 132506789224625) (lf 132506789224625)) (lf 3244399)) (node (node (lf 29140480991253) (lf 107762944606220) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 108856617779214) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280234678) (lf 9371873810140984098832))) (node (node (node (lf 42333143965709) (lf 7600842271570151194654) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074909) (lf 141298250629156) (lf 4094074909) (lf 4094074909)) (node (lf 14967038159) (lf 945847186716147734) (lf 14967038159) (lf 14967038159)) (lf 3285391)) (node (node (lf 17044242358287) (lf 9371864818334892130348) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 127550328258572) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255266891) (lf 1125997771565187098) (lf 8255266891) (lf 8255266891)) (lf 3227973)) (node (node (lf 128655344124076) (lf 9298140910026889052236) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027448465) (lf 90162369609742) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1125997771565383730) (lf 2007157) (lf 2007157)) (lf 3424633)) (node (node (lf 134702859460757) (lf 107762944606222) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401625) (lf 1126015363751493646) (lf 5973401625) (lf 5973401625)) (lf 2056315) (lf 6198817663272125448220))) (node (node (node (lf 14027202705) (lf 7379535385880762466334) (lf 14027202705) (lf 14027202705)) (node (lf 4228309023) (lf 1157560356110778418) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 107757106135062) (lf 1810641) (lf 1810641)) (lf 3227925)) (node (node (lf 1319071) (lf 8043618184630142189620) (lf 1319071) (lf 1319071)) (node (lf 128107668906183) (lf 4966268940) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441197944876) (lf 1099009158747635738) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3195219)) (node (node (lf 12819226791) (lf 9372062995410194464846) (lf 12819226791) (lf 12819226791)) (node (lf 133055269994707) (lf 1044925280483049486) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641205941) (lf 1071965570347909190) (lf 136905641205941) (lf 136905641205941)) (lf 3359103)) (node (node (lf 135802102669491) (lf 1157552657516003348) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711884953) (lf 1098959680723664916) (lf 16711884953) (lf 16711884953)) (lf 138005018534075) (lf 8043537106642709839900))) (node (node (node (lf 47832447000599) (lf 9150512888952648220702) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 115459526115402) (lf 1564861) (lf 1564861)) (node (lf 15638241445) (lf 134148203823126) (lf 15638241445) (lf 15638241445)) (lf 3490077)) (node (node (lf 125356406571173) (lf 9298276005921082507318) (lf 125356406571173) (lf 125356406571173)) (node (lf 5167996941) (lf 108856617779212) (lf 5167996941) (lf 5167996941)) (node (lf 140203773485263) (lf 9224317882944665042980) (lf 140203773485263) (lf 140203773485263)) (lf 3514795)) (node (node (lf 16174686381) (lf 9372081028500401651824) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785941) (lf 891810587452260366) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826975031351) (lf 1126030756914511946) (lf 69826975031351) (lf 69826975031351)) (lf 6862900443329807499280)) (node (node (lf 3825541145) (lf 115459526115350) (lf 3825541145) (lf 3825541145)) (node (lf 137453853442267) (lf 7748524305053594992660) (lf 137453853442267) (lf 137453853442267)) (lf 139105067245789) (lf 8043600157037493141532)))) (node (node (node (node (lf 581655) (lf 9298140883638609985564) (lf 581655) (lf 581655)) (node (lf 12685107379) (lf 141301337702426) (lf 12685107379) (lf 12685107379)) (node (lf 6376087631) (lf 882795691481792534) (lf 6376087631) (lf 6376087631)) (lf 9445881518900173848766)) (node (node (lf 15944730714125) (lf 9298077839840896450600) (lf 15944730714125) (lf 15944730714125)) (node (lf 178126521434181) (lf 1126030759531855982) (lf 178126521434181) (lf 178126521434181)) (node (lf 136904835670185) (lf 1071946878649925658) (lf 136904835670185) (lf 136904835670185)) (lf 3359031)) (node (node (lf 11879653541) (lf 9298086864632337252424) (lf 11879653541) (lf 11879653541)) (node (lf 122059751022790) (lf 90162369576974) (lf 122059751022790) (lf 122059751022790)) (node (lf 1153054011328954544) (lf 9224317884044176670758) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3506545)) (node (node (lf 93091568025198314593222676) (lf 141301337702412) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 1098987168514752526) (lf 135804250415303) (lf 135804250415303)) (lf 66528440393785) (lf 6862891440528599253016))) (node (node (node (lf 5301739535) (lf 9297942726354516951070) (lf 5301739535) (lf 5301739535)) (node (lf 12685107381) (lf 141298384846886) (lf 12685107381) (lf 12685107381)) (node (lf 778329) (lf 1107976775717404694) (lf 778329) (lf 778329)) (lf 3449251)) (node (node (lf 52228882915343) (lf 9372026947921477763116) (lf 52228882915343) (lf 52228882915343)) (node (lf 14362935495) (lf 747678904554258444) (lf 14362935495) (lf 14362935495)) (node (lf 8389533803) (lf 1071964470836232218) (lf 8389533803) (lf 8389533803)) (lf 3293511)) (node (node (lf 3020201997) (lf 9372026965513663807564) (lf 3020201997) (lf 3020201997)) (node (lf 16174948553) (lf 108856348983310) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 891820483325509700) (lf 68727329169461) (lf 68727329169461)) (lf 3539321)) (node (node (lf 9002857885867424759956) (lf 10805133326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901705) (lf 1126027458379579406) (lf 8120901705) (lf 8120901705)) (lf 68727731871803) (lf 6715326497336932417564))) (node (node (node (lf 46731190542357) (lf 7896044219945569435678) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341855) (lf 1157555959272161348) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 1098986069003108374) (lf 2105561) (lf 2105561)) (lf 3408153)) (node (node (lf 1351717) (lf 9371864822732938641460) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 801731996492808204) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574767) (lf 7748380198661611896868) (lf 69826572574767) (lf 69826572574767)) (lf 3342675)) (node (node (lf 1071961176731410598) (lf 8855419057754612645974) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135158341) (lf 1125990074983677966) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 8560235114981610897478) (lf 139104664330421) (lf 139104664330421)) (lf 3473791)) (node (node (lf 135801968418983) (lf 141298250317846) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232909905947) (lf 1098959680723697684) (lf 52232909905947) (lf 52232909905947)) (lf 9372081034555501002938) (lf 6715398554930970476572))) (node (node (node (lf 5838921751) (lf 8043744273325080887326) (lf 5838921751) (lf 5838921751)) (node (lf 2105535) (lf 141303216980042) (lf 2105535) (lf 2105535)) (node (lf 1099005867796758692) (lf 1098993765584617494) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3195173)) (node (node (lf 100617059377319) (lf 9150503897146556252218) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960239378628) (lf 1098987168514752524) (lf 120960239378628) (lf 120960239378628)) (node (lf 1144046262788374702) (lf 7748515307749944885286) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3228003)) (node (node (lf 1466419) (lf 10805583898) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1071954575231434766) (lf 119311307415701) (lf 119311307415701)) (node (lf 1684415537855774774) (lf 9224471030620763357266) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9150296708473952649232)) (node (node (lf 12416639145) (lf 130852689133590) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 1044916484390338580) (lf 6241869901) (lf 6241869901)) (lf 1153060609204125884) (lf 7896044218846057807900)))) (node (node (node (node (lf 13490266257) (lf 6862945487022662680606) (lf 13490266257) (lf 13490266257)) (node (lf 138001528610995) (lf 141303216979994) (lf 138001528610995) (lf 138001528610995)) (node (lf 8523604055) (lf 1044925280483049494) (lf 8523604055) (lf 8523604055)) (lf 1056889)) (node (node (lf 51129237069837) (lf 9372026945722454507560) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026937276964864197) (lf 1126035157578367094) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1117020815994978472) (lf 882796790993436698) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375425)) (node (node (lf 12550791341) (lf 9298276015816687157320) (lf 12550791341) (lf 12550791341)) (node (lf 5436465169) (lf 108856348950542) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 891810587720859698) (lf 16443662515) (lf 16443662515)) (lf 3309941)) (node (node (lf 103915996995749) (lf 141304022384652) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 127550328750094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775554793) (lf 7600770210677578252312))) (node (node (node (lf 5301854223) (lf 7822230222052832739358) (lf 5301854223) (lf 5301854223)) (node (lf 12685058205) (lf 1157559255793827878) (lf 12685058205) (lf 12685058205)) (node (lf 729121) (lf 97861501337622) (lf 729121) (lf 729121)) (lf 3178765)) (node (node (lf 12751995039) (lf 9371783754641110941742) (lf 12751995039) (lf 12751995039)) (node (lf 12101532535098593321030) (lf 91262015422476) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7181279277) (lf 1044943972181000218) (lf 7181279277) (lf 7181279277)) (lf 3162443)) (node (node (lf 103365905588388) (lf 8043744299713359953998) (lf 103365905588388) (lf 103365905588388)) (node (lf 50033618231379) (lf 130849265893390) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 1071964470836281412) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277179)) (node (node (lf 1499191) (lf 134151224066062) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 1126034055449444366) (lf 14564384969) (lf 14564384969)) (lf 13946297033705294348346) (lf 7600770212876601507868))) (node (node (node (lf 98966516727957) (lf 9297996769550045495326) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819292335) (lf 141300532330566) (lf 12819292335) (lf 12819292335)) (node (lf 9445732885817342951584) (lf 945864778902454294) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522841)) (node (node (lf 160532187676709) (lf 8043618185729653817398) (lf 160532187676709) (lf 160532187676709)) (node (lf 12175328519692063703115) (lf 1044926379994693644) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13503521126143666798638) (lf 7748434241857140441124) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3424599)) (node (node (lf 3288670225) (lf 9150666044325327929434) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 91264431472654) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618382004) (lf 9003056051943247773766) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 5829873768000938803216)) (node (node (lf 1107989974287311026) (lf 141298384551958) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 50033349713947) (lf 747678906970325012) (lf 50033349713947) (lf 50033349713947)) (lf 2072701) (lf 6862999529118679597084))) (node (node (node (lf 10330573028833030774804) (lf 9298140884738121613342) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 2105533) (lf 141304022384714) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 1099005860212703254) (lf 62129453998121) (lf 62129453998121)) (lf 3326245)) (node (node (lf 1384489) (lf 9298086856935755857978) (lf 1384489) (lf 1384489)) (node (lf 14765629636) (lf 747678904554258446) (lf 14765629636) (lf 14765629636)) (node (lf 1974385) (lf 9002902911963730853926) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 102816619602099) (lf 137449759055994) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 891820483057057806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204444672183) (lf 7822230214356251344912)) (node (node (lf 12416622745) (lf 141303753916438) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 91262015455254) (lf 8389369941) (lf 8389369941)) (lf 69827243663455) (lf 9297996768450533867548)))) (node (node (node (node (lf 13423149200) (lf 7895981169550786134046) (lf 13423149200) (lf 13423149200)) (node (lf 4094124085) (lf 141303753916442) (lf 4094124085) (lf 4094124085)) (node (lf 8523603999) (lf 801731996492808214) (lf 8523603999) (lf 8523603999)) (lf 2105593)) (node (node (lf 121508719730837) (lf 7600977387255553949740) (lf 121508719730837) (lf 121508719730837)) (node (lf 125358554316997) (lf 107756703039500) (lf 125358554316997) (lf 125358554316997)) (node (lf 1007723) (lf 891810587452260378) (lf 1007723) (lf 1007723)) (lf 3506497)) (node (node (lf 15772115117) (lf 9371900864724097204300) (lf 15772115117) (lf 15772115117)) (node (lf 7583965201) (lf 130849265860622) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 1044932977064755250) (lf 16846315731) (lf 16846315731)) (lf 3277175)) (node (node (lf 134702322573477) (lf 17247191054) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568621101254) (lf 137447141359630) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445854497302812360888) (lf 9297870665461944008728))) (node (node (node (lf 10035389081661512728588) (lf 9297969747952281223198) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4228341815) (lf 141299190153266) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 1098976173398310934) (lf 1827025) (lf 1827025)) (lf 3457297)) (node (node (lf 270367) (lf 9372026949020989390894) (lf 270367) (lf 270367)) (node (lf 128106595147973) (lf 135247849242636) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389238829) (lf 137447141359642) (lf 8389238829) (lf 8389238829)) (lf 3293515)) (node (node (lf 91277957943850287122137102) (lf 9298140911126400680014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 185823505596499) (lf 882795691481792526) (lf 185823505596499) (lf 185823505596499)) (node (lf 134706483601589) (lf 8781596042767016542276) (lf 134706483601589) (lf 134706483601589)) (lf 3441021)) (node (node (lf 65424633258007) (lf 137449758998542) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885013) (lf 882786895388655636) (lf 16711885013) (lf 16711885013)) (lf 139105067229371) (lf 8855148809891132719132))) (node (node (node (lf 954862087519273109) (lf 8855355976573503766558) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 516145) (lf 1157559257941311558) (lf 516145) (lf 516145)) (node (lf 1990891) (lf 1126008766681628694) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 125906229502117) (lf 9150512902146787754038) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486246157188972619) (lf 1125991174495322124) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507192090799) (lf 9002902910864219226148) (lf 132507192090799) (lf 132507192090799)) (lf 3408225)) (node (node (lf 11879702673) (lf 9372063002007264231514) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771155) (lf 1098969576328445966) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 9224471024023693590598) (lf 2023543) (lf 2023543)) (lf 8043483056850111528976)) (node (node (lf 3825655833) (lf 108862456250390) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 7305712375291212873748) (lf 138003676356819) (lf 138003676356819)) (lf 8389615677) (lf 8043591149838238384156))) (node (node (node (lf 32437673631771) (lf 9372026940224896368670) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 1157560358258262098) (lf 1450145) (lf 1450145)) (node (lf 1621361843598065704) (lf 1108016358136594454) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391789)) (node (node (lf 97318121824421) (lf 8855419042361449857082) (lf 97318121824421) (lf 97318121824421)) (node (lf 61028197556295) (lf 81368826675214) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161841) (lf 1044926379994988582) (lf 7584161841) (lf 7584161841)) (lf 3309933)) (node (node (lf 133053390684339) (lf 17247158284) (lf 133053390684339) (lf 133053390684339)) (node (lf 1761367) (lf 1071964470836232206) (lf 1761367) (lf 1761367)) (lf 140204310192311) (lf 9150503874056812068880)) (node (node (lf 16711622809) (lf 91270269943834) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 4966268950) (lf 14832853197) (lf 14832853197)) (lf 115457138711704186634616894) (lf 8855355975473992138780))))) (node (node (node (node (node (lf 319503) (lf 8043744272225569259548) (lf 319503) (lf 319503)) (node (lf 67623924949019) (lf 10805133338) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 137447140966422) (lf 14832803997) (lf 14832803997)) (lf 140204578824383)) (node (node (lf 1270064576834273307) (lf 9371846801737359360040) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 46734412161093) (lf 1157562558757945448) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803273) (lf 90164919828506) (lf 136905372803273) (lf 136905372803273)) (lf 3309875)) (node (node (lf 128104984289447) (lf 9372080998813587701818) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967751) (lf 1107966880112607246) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731804368) (lf 8781596026274342125606) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3285391)) (node (node (lf 64324987412517) (lf 141300398063628) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 945864778902454286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929) (lf 9372026932528314974224))) (node (node (node (lf 1207006484530069517) (lf 8043564129339985739806) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107765) (lf 1157555957124677668) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 1044926379994693654) (lf 17114587351) (lf 17114587351)) (lf 3318163)) (node (node (lf 34636696870935) (lf 8855419034664868462636) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 134148203331596) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846282987) (lf 107757106135066) (lf 16846282987) (lf 16846282987)) (lf 3260741)) (node (node (lf 1417261) (lf 9371927886321861476428) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 91262015455246) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 8560235103986494619698) (lf 68727597867093) (lf 68727597867093)) (lf 3449251)) (node (node (lf 134702322458773) (lf 141300398063630) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1071984262045827086) (lf 5973385289) (lf 5973385289)) (lf 69827377979483) (lf 6346391615862070296604))) (node (node (node (lf 114361021759633) (lf 7527109338470707314718) (lf 114361021759633) (lf 114361021759633)) (node (lf 8523341879) (lf 1157533969039278148) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 945863679390810134) (lf 2105565) (lf 2105565)) (lf 3293461)) (node (node (lf 1319069) (lf 8855355988668131672116) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 134148203429900) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 1126030756914511898) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 16040452263) (lf 9372081009808703979598) (lf 16040452263) (lf 16040452263)) (node (lf 133055538430163) (lf 1071946878649925646) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905641074869) (lf 1098987168514785350) (lf 136905641074869) (lf 136905641074869)) (lf 3383707)) (node (node (lf 135802102669479) (lf 1071945231933227028) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1125981278890541076) (lf 1794139) (lf 1794139)) (lf 138004481663163) (lf 9150341751067296202780))) (node (node (node (lf 3691241495) (lf 9298086841542593069086) (lf 3691241495) (lf 3691241495)) (node (lf 1564857) (lf 141301337702474) (lf 1564857) (lf 1564857)) (node (lf 16443547845) (lf 135247849668630) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 1368103) (lf 9372080996614564446262) (lf 1368103) (lf 1368103)) (node (lf 5436448837) (lf 945864778902454284) (lf 5436448837) (lf 5436448837)) (node (lf 140203773485231) (lf 801731998103519270) (lf 140203773485231) (lf 140203773485231)) (lf 3539297)) (node (node (lf 11879653521) (lf 9372081032898448162936) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 97861501337614) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923154006) (lf 1126035154961088586) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7600770206279531741200)) (node (node (lf 8120639529) (lf 141301337702422) (lf 8120639529) (lf 8120639529)) (node (lf 137453719216338) (lf 8781541973183208931348) (lf 137453719216338) (lf 137453719216338)) (lf 139105067245757) (lf 7527109337371195686940)))) (node (node (node (node (lf 581671) (lf 9371927859933582409756) (lf 581671) (lf 581671)) (node (lf 138001394393267) (lf 127554154201114) (lf 138001394393267) (lf 138001394393267)) (node (lf 8523604059) (lf 891802890870751254) (lf 8523604059) (lf 8523604059)) (lf 2105473)) (node (node (lf 33537051025429) (lf 9371864816135868874792) (lf 33537051025429) (lf 33537051025429)) (node (lf 178126521466949) (lf 1157562559160598638) (lf 178126521466949) (lf 178126521466949)) (node (lf 1117024664621449416) (lf 1098968476816801818) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359035)) (node (node (lf 12416524453) (lf 8855419050058031251528) (lf 12416524453) (lf 12416524453)) (node (lf 130856783577295) (lf 91262015422478) (lf 130856783577295) (lf 130856783577295)) (node (lf 16577896691) (lf 9003083055948826001446) (lf 16577896691) (lf 16577896691)) (lf 3539313)) (node (node (lf 101716973740197) (lf 141302814277644) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 1107994367903711246) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955258445950812216) (lf 8043483061248158040088))) (node (node (node (lf 25840603766799) (lf 6862999530218191224862) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 1157540564095877158) (lf 12685107373) (lf 12685107373)) (node (lf 778321) (lf 1125991174495322134) (lf 778321) (lf 778321)) (lf 3482023)) (node (node (lf 52231030431771) (lf 9372080991117006307372) (lf 52231030431771) (lf 52231030431771)) (node (lf 14362984647) (lf 891794094777597964) (lf 14362984647) (lf 14362984647)) (node (lf 7584178221) (lf 1126007667169984538) (lf 7584178221) (lf 7584178221)) (lf 3424585)) (node (node (lf 11068316686594672459788) (lf 9298276018015710412876) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399313) (lf 4966268942) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 9002902928456405270596) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3187075)) (node (node (lf 9002839869819446395028) (lf 17247584270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 1108016358136594446) (lf 5973286937) (lf 5973286937)) (lf 69827243499579) (lf 6862900449926877265948))) (node (node (node (lf 46732801155093) (lf 8043618172535514284062) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325111) (lf 1157559257807093828) (lf 12819325111) (lf 12819325111)) (node (lf 1777825) (lf 1107993268392067094) (lf 1777825) (lf 1777825)) (lf 3424537)) (node (node (lf 29140078370853) (lf 8855419039062914973748) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 882796790993436684) (lf 15638012101) (lf 15638012101)) (node (lf 62129856700463) (lf 9224119724561060380708) (lf 62129856700463) (lf 62129856700463)) (lf 3391829)) (node (node (lf 3288719377) (lf 9372026971011221946454) (lf 3288719377) (lf 3288719377)) (node (lf 46734814781461) (lf 801731996492808206) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 8781596043866528170054) (lf 134705544077493) (lf 134705544077493)) (lf 3506559)) (node (node (lf 135802505322663) (lf 91262015512598) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1125981278890573844) (lf 52232909840411) (lf 52232909840411)) (lf 9372081034554964132026) (lf 6862972507520915324956))) (node (node (node (lf 10256777044239291973655) (lf 9298122870339612098590) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1548473) (lf 141303619682378) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 1108000964973576214) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 11678318759) (lf 9298077849736501100602) (lf 11678318759) (lf 11678318759)) (node (lf 120960239378628) (lf 1126008766681628684) (lf 120960239378628) (lf 120960239378628)) (node (lf 1080995317913600174) (lf 9002893904764476096550) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3260771)) (node (node (lf 168228903354419) (lf 17247584289) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330671253) (lf 1098976173398310926) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204444672243) (lf 9224480037820018114642) (lf 140204444672243) (lf 140204444672243)) (lf 9297870661063897497616)) (node (node (lf 12416639129) (lf 134151224066070) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 1098959680724090900) (lf 8389369947) (lf 8389369947)) (lf 2089087) (lf 8043618171436002656284)))) (node (node (node (node (lf 13490266265) (lf 8043537107742221467678) (lf 13490266265) (lf 13490266265)) (node (lf 16845889723) (lf 134151224066074) (lf 16845889723) (lf 16845889723)) (node (lf 6376054815) (lf 1071946878649925654) (lf 6376054815) (lf 6376054815)) (lf 1056881)) (node (node (lf 85837127663781805736280084) (lf 9298275998224501112872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 116561924391109) (lf 81365202747404) (lf 116561924391109) (lf 116561924391109)) (node (lf 1117024664621220008) (lf 91264431472666) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408193)) (node (node (lf 1433773) (lf 8855365009061525962828) (lf 1433773) (lf 1433773)) (node (lf 5436448841) (lf 4966236174) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 8781541989675883348018) (lf 16846348531) (lf 16846348531)) (lf 3342709)) (node (node (lf 103915996995733) (lf 10804707342) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917878962176198) (lf 130849266286606) (lf 999917878962176198) (lf 999917878962176198)) (lf 136905775456441) (lf 8043492068447412797464))) (node (node (node (lf 43433863667727) (lf 8043591150937750011934) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091061) (lf 1157560355305472038) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 945853783786012694) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293453)) (node (node (lf 122058542678175) (lf 9371864819434403758126) (lf 122058542678175) (lf 122058542678175)) (node (lf 12101532535098593321028) (lf 107756703105036) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8389533773) (lf 1098987168514752538) (lf 8389533773) (lf 8389533773)) (lf 3195211)) (node (node (lf 1433647) (lf 9150548944137946316878) (lf 1433647) (lf 1433647)) (node (lf 1522266157846528083) (lf 134148203429902) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028083) (lf 1098986069003157572) (lf 139104933028083) (lf 139104933028083)) (lf 3342715)) (node (node (lf 31339772796967) (lf 141303619682318) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1126035154961088526) (lf 16711885015) (lf 16711885015)) (lf 13946306040904549089338) (lf 7822131141761518780444))) (node (node (node (lf 116558702772373) (lf 9371783745845017919518) (lf 116558702772373) (lf 116558702772373)) (node (lf 17114325175) (lf 1157540566243360838) (lf 17114325175) (lf 17114325175)) (node (lf 2900074) (lf 1071965570347876374) (lf 2900074) (lf 2900074)) (lf 3244315)) (node (node (lf 99517413531813) (lf 9150503894947532996662) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290627659) (lf 1071947978161569804) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13503584176538449985582) (lf 882795691884707876) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539287)) (node (node (lf 7583703057) (lf 9298239996915272777818) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 945847186716147726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 9003083073541012045894) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 6862891436130552741904)) (node (node (lf 1107986675685277862) (lf 97867339808790) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626072694811) (lf 7748380189865518874644) (lf 67626072694811) (lf 67626072694811)) (lf 8389615733) (lf 7379508363183486566428))) (node (node (node (lf 12416393365) (lf 9371927861033094037534) (lf 12416393365) (lf 12416393365)) (node (lf 1515697) (lf 1157552661676752978) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 1108013059601661974) (lf 66527500509225) (lf 66527500509225)) (lf 3424553)) (node (node (lf 57727112241189) (lf 9371873833230728282170) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960239378628) (lf 801722100888010766) (lf 120960239378628) (lf 120960239378628)) (node (lf 7584211049) (lf 9076689888258703278118) (lf 7584211049) (lf 7584211049)) (lf 3211625)) (node (node (lf 133602945179827) (lf 10804641804) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117540287063797563540) (lf 107757106135054) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775308983) (lf 7527109330774125920272)) (node (node (lf 16711622837) (lf 137449758998550) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 97859890528278) (lf 6241820701) (lf 6241820701)) (lf 69826975227999) (lf 9371783744745506291740)))) (node (node (node (node (lf 13423149208) (lf 8043555122140730982430) (lf 13423149208) (lf 13423149208)) (node (lf 4094124077) (lf 137449758998554) (lf 4094124077) (lf 4094124077)) (node (lf 14967070935) (lf 882796790993436694) (lf 14967070935) (lf 14967070935)) (lf 2105585)) (node (node (lf 120957017759892) (lf 8043699245025388494892) (lf 120957017759892) (lf 120957017759892)) (node (lf 1630279) (lf 108856348885004) (lf 1630279) (lf 1630279)) (node (lf 876619) (lf 945853783786012698) (lf 876619) (lf 876619)) (lf 3522881)) (node (node (lf 1925293) (lf 8855401037858544992332) (lf 1925293) (lf 1925293)) (node (lf 14027448525) (lf 134148203397134) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 1071954575231631410) (lf 16846315699) (lf 16846315699)) (lf 3309943)) (node (node (lf 134702322573461) (lf 90170758299662) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 1044950569250865166) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445854497302812229816) (lf 8043618169236979400728))) (node (node (node (lf 82209907429036952849072140) (lf 6863008537417445982238) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 1157552659529269298) (lf 4228341807) (lf 4228341807)) (node (lf 2105567) (lf 1107983372787269654) (lf 2105567) (lf 2105567)) (lf 3490065)) (node (node (lf 270365) (lf 9372080992216517935150) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 137447140933644) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441600843852) (lf 1071972167417741338) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3342667)) (node (node (lf 11879702695) (lf 9371927887421373104206) (lf 11879702695) (lf 11879702695)) (node (lf 120410953392339) (lf 891802890870751246) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 9224317900536851087428) (lf 139104933028069) (lf 139104933028069)) (lf 3473789)) (node (node (lf 65424633159703) (lf 141304022384654) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 891794094777614356) (lf 14564368537) (lf 14564368537)) (lf 139105067163835) (lf 9150296715071022415900))) (node (node (node (lf 2080579607) (lf 9298077834343338311710) (lf 2080579607) (lf 2080579607)) (node (lf 1056831) (lf 1157560357452955718) (lf 1056831) (lf 1056831)) (node (lf 16242262244) (lf 115454224449558) (lf 16242262244) (lf 16242262244)) (lf 3391773)) (node (node (lf 98967590600869) (lf 8043735279319965663286) (lf 98967590600869) (lf 98967590600869)) (node (lf 1679437) (lf 97861501337612) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 9224263839749136498724) (lf 140203907735759) (lf 140203907735759)) (lf 3440993)) (node (node (lf 16174686383) (lf 9372081016405773746266) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 1107976775717404686) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827109511255) (lf 9224480031222948347974) (lf 69827109511255) (lf 69827109511255)) (lf 6346391609265000529936)) (node (node (lf 8120639543) (lf 141300532297750) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967399051474) (lf 801722102498869268) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 8389566557) (lf 8855247889082935050268))) (node (node (node (lf 50029859676187) (lf 9298275992726942973982) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105521) (lf 1157555961688080488) (lf 2105521) (lf 2105521)) (node (lf 136905372803301) (lf 1126030756914511894) (lf 136905372803301) (lf 136905372803301)) (lf 3359023)) (node (node (lf 101716168335525) (lf 9150566947541339553850) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435743043599) (lf 945837291111350286) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 1071947978161864742) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342701)) (node (node (lf 133053390700723) (lf 10804740108) (lf 133053390700723) (lf 133053390700723)) (node (lf 65426781003847) (lf 1098986069003108366) (lf 65426781003847) (lf 65426781003847)) (lf 1144050661371822294) (lf 9298077826646756917264)) (node (node (lf 1531963) (lf 141298384551962) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 127550328356886) (lf 16980353243) (lf 16980353243)) (lf 115457138711704186097745982) (lf 9298077833243826683932))))) (node (node (node (node (node (lf 581647) (lf 8855419025868775440412) (lf 581647) (lf 581647)) (node (lf 11585104751533025091634) (lf 17247584282) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353181) (lf 747687700647411734) (lf 16980353181) (lf 16980353181)) (lf 9445881521099733975230)) (node (node (lf 1270064576834289691) (lf 8855355982071061905448) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1459212463857270853) (lf 1157559260625666158) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136905372803241) (lf 945846087204503578) (lf 136905372803241) (lf 136905372803241)) (lf 3326259)) (node (node (lf 12416524455) (lf 8855355999663247949896) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491847) (lf 1125981278890524686) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731607728) (lf 9002956955159259398182) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3457393)) (node (node (lf 64324987412501) (lf 17247584268) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 1044943972181000206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 66528440393833) (lf 9372080975723843518480))) (node (node (node (lf 1207006484530167821) (lf 8855220868584682405918) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107757) (lf 1157522971909570598) (lf 8389107757) (lf 8389107757)) (node (lf 17114587343) (lf 1071947978161569814) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 52228882915351) (lf 9150566939844758159404) (lf 52228882915351) (lf 52228882915351)) (node (lf 117661570236615) (lf 135247849177100) (lf 117661570236615) (lf 117661570236615)) (node (lf 1958123) (lf 945863679390810138) (lf 1958123) (lf 1958123)) (lf 3293509)) (node (node (lf 3288703013) (lf 9150666036628746534988) (lf 3288703013) (lf 3288703013)) (node (lf 16174948557) (lf 97859890528270) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 8781596032871411892274) (lf 68727597867061) (lf 68727597867061)) (lf 3473785)) (node (node (lf 6936804533563976614036) (lf 108862456250382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901717) (lf 1099005860212703246) (lf 8120901717) (lf 8120901717)) (lf 69827377979451) (lf 6420178592157042720796))) (node (node (node (lf 1220629) (lf 7600896314765679738910) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 141300398112836) (lf 4228243487) (lf 4228243487)) (node (lf 1810593) (lf 1044942872669356054) (lf 1810593) (lf 1810593)) (lf 3326229)) (node (node (lf 1319065) (lf 9150503893848021368884) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 747687700647411724) (lf 15638012103) (lf 15638012103)) (node (lf 69826572574827) (lf 1126035154961088538) (lf 69826572574827) (lf 69826572574827)) (lf 3277139)) (node (node (lf 16040583343) (lf 9298239993616737894484) (lf 16040583343) (lf 16040583343)) (node (lf 133055538446547) (lf 1098968476816801806) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664461525) (lf 1107994367903744070) (lf 139104664461525) (lf 139104664461525)) (lf 3408255)) (node (node (lf 105015642841255) (lf 10804740118) (lf 105015642841255) (lf 105015642841255)) (node (lf 67626206978123) (lf 891794094777647124) (lf 67626206978123) (lf 67626206978123)) (lf 9372081034555501134042) (lf 7527046286976412385308))) (node (node (node (lf 5838725143) (lf 9371873817837565493278) (lf 5838725143) (lf 5838725143)) (node (lf 1564849) (lf 127554154201162) (lf 1564849) (lf 1564849)) (node (lf 16443547813) (lf 137447141359638) (lf 16443547813) (lf 16443547813)) (lf 3490079)) (node (node (lf 30239724216359) (lf 8043681238323460374586) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755205) (lf 1044943972181000204) (lf 6241755205) (lf 6241755205)) (node (lf 140203773255855) (lf 8781451911086266007590) (lf 140203773255855) (lf 140203773255855)) (lf 3162467)) (node (node (lf 16174686377) (lf 10805583886) (lf 16174686377) (lf 16174686377)) (node (lf 117112149942421) (lf 945853783786012686) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684415537923153974) (lf 9224416987425234813010) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 8043492064049366286352)) (node (node (lf 8120639513) (lf 127554154201110) (lf 8120639513) (lf 8120639513)) (node (lf 137453853434066) (lf 9002902902068126203924) (lf 137453853434066) (lf 137453853434066)) (lf 1153060609606975676) (lf 7600896313666168111132)))) (node (node (node (node (lf 11342651537) (lf 9372026939125384740892) (lf 11342651537) (lf 11342651537)) (node (lf 16845873339) (lf 141302814277658) (lf 16845873339) (lf 16845873339)) (node (lf 6376087583) (lf 90164919828502) (lf 6376087583) (lf 6376087583)) (lf 1056895)) (node (node (lf 51129237069845) (lf 8855419032465845207080) (lf 51129237069845) (lf 51129237069845)) (node (lf 117111747322053) (lf 1157560360539963508) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117024664621449384) (lf 1107975676205760538) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506491)) (node (node (lf 15637749925) (lf 9298239987019668127816) (lf 15637749925) (lf 15637749925)) (node (lf 1071978771065200838) (lf 97859890495502) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16846332147) (lf 9224471006431507546150) (lf 16846332147) (lf 16846332147)) (lf 3178869)) (node (node (lf 101716973740181) (lf 141303216979980) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1126008766681628686) (lf 135804116164807) (lf 135804116164807)) (lf 113643749955258445145505848) (lf 6420178589958019465240))) (node (node (node (lf 43432789811215) (lf 7527082316872943042590) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091067) (lf 1157552658723962918) (lf 16980091067) (lf 16980091067)) (node (lf 761945) (lf 882803388063301654) (lf 761945) (lf 761945)) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 8043618181331607306286) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 81368826675212) (lf 1646665) (lf 1646665)) (node (lf 8389484621) (lf 108856617779226) (lf 8389484621) (lf 8389484621)) (lf 3457353)) (node (node (lf 11879686309) (lf 9372062994310682837068) (lf 11879686309) (lf 11879686309)) (node (lf 16174948497) (lf 115454224056334) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768820) (lf 945863679390859332) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3219847)) (node (node (lf 9002857884217955877012) (lf 141302814277646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901657) (lf 1126030756914511886) (lf 8120901657) (lf 8120901657)) (lf 13946306041455445885018) (lf 7379409283991684235292))) (node (node (node (lf 1243039680132513813) (lf 8855274911780210950174) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 1157560357318737988) (lf 12819325103) (lf 12819325103)) (node (lf 2105553) (lf 1126007667169984534) (lf 2105553) (lf 2105553)) (lf 3473689)) (node (node (lf 160531650773029) (lf 9298239976024551850036) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560262142083443769540) (lf 91264431472652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584177088541573198) (lf 7305712384087305895972) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3424597)) (node (node (lf 3288703017) (lf 9298276023513268551766) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158293) (lf 882796790993436686) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 9076743949046417866822) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3539327)) (node (node (lf 855785096552530086) (lf 91270269943830) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 67626341195803) (lf 7305649324896429572116) (lf 67626341195803) (lf 67626341195803)) (lf 9298289549712696230074) (lf 8043564128240474112028))) (node (node (node (lf 84628054252200188107210772) (lf 8855419026968287068190) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 141303753916490) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 1126015363751493654) (lf 66528037642313) (lf 66528037642313)) (lf 3260709)) (node (node (lf 12215189671) (lf 9371864826031473524794) (lf 12215189671) (lf 12215189671)) (node (lf 13960323268) (lf 1126015363751493644) (lf 13960323268) (lf 13960323268)) (node (lf 1144046262788145326) (lf 891803990651093030) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3309923)) (node (node (lf 168229171789875) (lf 141302814277665) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206549) (lf 1107983372787269646) (lf 134705007206549) (lf 134705007206549)) (lf 136905775538391) (lf 8043564121643404345360)) (node (node (lf 16711622839) (lf 141303619682326) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 1107966880113049620) (lf 6241869853) (lf 6241869853)) (lf 69827243729007) (lf 8855274910680699322396)))) (node (node (node (node (lf 11275534480) (lf 6862963501421172195358) (lf 11275534480) (lf 11275534480)) (node (lf 16845856947) (lf 141303619682330) (lf 16845856947) (lf 16845856947)) (node (lf 8523604047) (lf 1107975676205760534) (lf 8523604047) (lf 8523604047)) (lf 2105599)) (node (node (lf 85837127663781805736280076) (lf 7527109346167288709164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358017413317) (lf 1476509708) (lf 125358017413317) (lf 125358017413317)) (node (lf 1925227) (lf 945847186716147738) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 15772016813) (lf 9298086866831360507980) (lf 15772016813) (lf 15772016813)) (node (lf 7583965257) (lf 115454224023566) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 9002902918560800620594) (lf 16577880275) (lf 16577880275)) (lf 3211639)) (node (node (lf 134702859460787) (lf 17247158286) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568621101266) (lf 134148203823118) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 136905641238713) (lf 8855148807692109463576))) (node (node (node (lf 1187857) (lf 8855247890182446678046) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 1125991177113255974) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 1044932977064558614) (lf 1827037) (lf 1827037)) (lf 3326221)) (node (node (lf 122058542678175) (lf 8043708253324154880046) (lf 122058542678175) (lf 122058542678175)) (node (lf 114912455614661) (lf 108856348950540) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389533741) (lf 1107994367903711258) (lf 8389533741) (lf 8389533741)) (lf 3244363)) (node (node (lf 61026049777679) (lf 9371909873022863589454) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823237144659) (lf 135247849275406) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576213) (lf 1107993268392116292) (lf 139104664576213) (lf 139104664576213)) (lf 3391869)) (node (node (lf 30239992635415) (lf 135250735710222) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 81365605466132) (lf 14564384921) (lf 14564384921)) (lf 140204713140467) (lf 7895918118056491204636))) (node (node (node (lf 116560313385109) (lf 8043681222930297585694) (lf 116560313385109) (lf 116560313385109)) (node (lf 17114325167) (lf 1157552660871446598) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1098987168514752534) (lf 1925349) (lf 1925349)) (lf 3277083)) (node (node (lf 125905692598437) (lf 9371864823832450269238) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486246156383649867) (lf 1098969576328445964) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 140203907735787) (lf 891802891139465252) (lf 140203907735787) (lf 140203907735787)) (lf 3318163)) (node (node (lf 11879702701) (lf 9372026973210245202010) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 1044926379994693646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298262528114529304756) (lf 9076870049835984470086) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7526974222785304559632)) (node (node (lf 1107989974287311014) (lf 141299189956630) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072629275) (lf 9002758786880050085908) (lf 67626072629275) (lf 67626072629275)) (lf 68727732084797) (lf 7527082315773431414812))) (node (node (node (lf 14563877013) (lf 9150666011339979096094) (lf 14563877013) (lf 14563877013)) (node (lf 1515681) (lf 1157555960211685458) (lf 1515681) (lf 1515681)) (node (lf 1621361844068098088) (lf 1126027458379579414) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457321)) (node (node (lf 57727649128485) (lf 8043735281518988918842) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 882786895388639246) (lf 1695823) (lf 1695823)) (node (lf 7584211025) (lf 9224263840848648126502) (lf 7584211025) (lf 7584211025)) (lf 3178861)) (node (node (lf 1089973376620331187) (lf 17247092748) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9003002018649834406036) (lf 945863679390810126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310421687) (lf 8043618164838932889616)) (node (node (lf 12416524441) (lf 141304022384662) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 107756703137814) (lf 8389369885) (lf 8389369885)) (lf 69826975227967) (lf 8043681221830785957916)))) (node (node (node (node (lf 109962438312080) (lf 6641611579735509680158) (lf 109962438312080) (lf 109962438312080)) (node (lf 4094124061) (lf 141304022384666) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 891803990382395414) (lf 14967070927) (lf 14967070927)) (lf 3187075)) (node (node (lf 120958896832669) (lf 9150503889449974857772) (lf 120958896832669) (lf 120958896832669)) (node (lf 5839069255) (lf 4966170636) (lf 5839069255) (lf 5839069255)) (node (lf 8255299691) (lf 1071954575231434778) (lf 8255299691) (lf 8255299691)) (lf 3547567)) (node (node (lf 1532079) (lf 8855419052257054507084) (lf 1532079) (lf 1532079)) (node (lf 14027448521) (lf 135247849242638) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 1098976173398507570) (lf 16309182643) (lf 16309182643)) (lf 3375481)) (node (node (lf 134702591025301) (lf 91270269943822) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1071972167417741326) (lf 5973401685) (lf 5973401685)) (lf 9445854497302006923448) (lf 9371864807339775852568))) (node (node (node (lf 10035389090458612408334) (lf 8043600158137004769310) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4228341791) (lf 1157555958064201778) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 1125997771565187094) (lf 1826977) (lf 1826977)) (lf 3522833)) (node (node (lf 270361) (lf 9150404814656219037748) (lf 270361) (lf 270361)) (node (lf 128107132035271) (lf 91262015455244) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639378441600843820) (lf 1098993765584617498) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3539279)) (node (node (lf 16040468655) (lf 9298239990318203011150) (lf 16040468655) (lf 16040468655)) (node (lf 133605361361107) (lf 90164919828494) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 945864778902487110) (lf 139104933028053) (lf 139104933028053)) (lf 3506557)) (node (node (lf 93696104730989123407855638) (lf 88520618328084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 81368826691604) (lf 16711885001) (lf 16711885001)) (lf 139105067032763) (lf 9297870667660967264284))) (node (node (node (lf 30238650343447) (lf 8043708244528061857822) (lf 30238650343447) (lf 30238650343447)) (node (lf 466993) (lf 1126008769299300422) (lf 466993) (lf 466993)) (node (lf 16443580645) (lf 127550328750102) (lf 16443580645) (lf 16443580645)) (lf 3440925)) (node (node (lf 125355869667493) (lf 9150666024534118629430) (lf 125355869667493) (lf 125355869667493)) (node (lf 5167996997) (lf 945853783786012684) (lf 5167996997) (lf 5167996997)) (node (lf 140203907735727) (lf 945846087204814884) (lf 140203907735727) (lf 140203907735727)) (lf 3473761)) (node (node (lf 11879686313) (lf 9298276037806919712880) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785989) (lf 1125991174495322126) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 1071972167417741386) (lf 69827109511223) (lf 69827109511223)) (lf 6420178585559972954128)) (node (node (lf 3825639449) (lf 10805133334) (lf 3825639449) (lf 3825639449)) (node (lf 122060556427474) (lf 7305793440084505690132) (lf 122060556427474) (lf 122060556427474)) (lf 8389566525) (lf 9150395794262824747036))) (node (node (node (lf 50031738724379) (lf 9372080983420424912926) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105505) (lf 1157559260223012968) (lf 2105505) (lf 2105505)) (node (lf 136904835899593) (lf 1126034055449444374) (lf 136904835899593) (lf 136904835899593)) (lf 3162419)) (node (node (lf 11342766245) (lf 9298140900131284402234) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556239) (lf 1044916484389896206) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192074449) (lf 1098969576328740902) (lf 132507192074449) (lf 132507192074449)) (lf 3162479)) (node (node (lf 1482805) (lf 17247191052) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1107993268392067086) (lf 47834326425623) (lf 47834326425623)) (lf 1144050661371822262) (lf 9371864802941729341456)) (node (node (lf 67624059232283) (lf 97867339808794) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853149) (lf 130849265893398) (lf 14832853149) (lf 14832853149)) (lf 115457138711701987074490430) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 319511) (lf 9150566931048665137180) (lf 319511) (lf 319511)) (node (lf 11585104751533025091610) (lf 115459526115354) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087639) (lf 801730896981164054) (lf 6376087639) (lf 6376087639)) (lf 9445881521099197104318)) (node (node (lf 1286173) (lf 9150503887250951602216) (lf 1286173) (lf 1286173)) (node (lf 178125984563269) (lf 1157560360137310318) (lf 178125984563269) (lf 178125984563269)) (node (lf 132506789159081) (lf 1044925280483049498) (lf 132506789159081) (lf 132506789159081)) (lf 3391797)) (node (node (lf 15637749927) (lf 9371864833728054919240) (lf 15637749927) (lf 15637749927)) (node (lf 1071978771065200838) (lf 1745010702) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9445818464106941382832) (lf 9076743931454231822374) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3482023)) (node (node (lf 64324987297813) (lf 115459526115340) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1071965570347876366) (lf 119311441748167) (lf 119311441748167)) (lf 66528440393817) (lf 5829873772398985314328))) (node (node (node (lf 2080514063) (lf 9150368773764572102686) (lf 2080514063) (lf 2080514063)) (node (lf 8389107741) (lf 1157533967026012198) (lf 8389107741) (lf 8389107741)) (node (lf 14966972575) (lf 1098969576328445974) (lf 14966972575) (lf 14966972575)) (lf 3416479)) (node (node (lf 34636696870927) (lf 9298140892434703007788) (lf 34636696870927) (lf 34636696870927)) (node (lf 13826064583) (lf 137447140868108) (lf 13826064583) (lf 13826064583)) (node (lf 2056427) (lf 1044942872669356058) (lf 2056427) (lf 2056427)) (lf 3342661)) (node (node (lf 4094009381) (lf 9298239989218691383372) (lf 4094009381) (lf 4094009381)) (node (lf 14027432081) (lf 107756703137806) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9224317890641246437426) (lf 66528305913909) (lf 66528305913909)) (lf 3506553)) (node (node (lf 9002857885867424759972) (lf 141300532297742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 1108013059601661966) (lf 5973385241) (lf 5973385241)) (lf 68727732002907) (lf 6641539521041959993372))) (node (node (node (lf 29139004497941) (lf 7822257243650597011486) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341871) (lf 1157552660737228868) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 1071964470836232214) (lf 1777873) (lf 1777873)) (lf 3211543)) (node (node (lf 1319057) (lf 9298077846437966217268) (lf 1319057) (lf 1319057)) (node (lf 128107132035269) (lf 945846087204503564) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574799) (lf 747687703063347236) (lf 69826572574799) (lf 69826572574799)) (lf 3293523)) (node (node (lf 131404458746023) (lf 9372026969911710318676) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1107975676205760526) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 1126008766681661510) (lf 139104664461493) (lf 139104664461493)) (lf 3441023)) (node (node (lf 135802505322675) (lf 90170758299670) (lf 135802505322675) (lf 135802505322675)) (node (lf 67626206978075) (lf 1071938082556821524) (lf 67626206978075) (lf 67626206978075)) (lf 9372081034555501134010) (lf 8043555121041219354652))) (node (node (node (lf 47832447049751) (lf 8043735266125826129950) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564833) (lf 141302814277706) (lf 1564833) (lf 1564833)) (node (lf 15369543845) (lf 1071972167417741334) (lf 15369543845) (lf 15369543845)) (lf 3178789)) (node (node (lf 3691323431) (lf 8043699252721969889338) (lf 3691323431) (lf 3691323431)) (node (lf 5167947789) (lf 1071965570347876364) (lf 5167947789) (lf 5167947789)) (node (lf 1144046262788374734) (lf 882796791396335654) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3195235)) (node (node (lf 16174686353) (lf 88520619204628) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319253) (lf 1044932977064558606) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684412239320891446) (lf 9224444009022999085138) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8855148803294062952464)) (node (node (lf 12416639157) (lf 141302814277654) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 9224263830953043476500) (lf 6241869909) (lf 6241869909)) (lf 1153060609606779068) (lf 7822257242551085383708)))) (node (node (node (node (lf 13490135185) (lf 9372080982320913285148) (lf 13490135185) (lf 13490135185)) (node (lf 12819325107) (lf 130852689133594) (lf 12819325107) (lf 12819325107)) (node (lf 6376054863) (lf 945846087204503574) (lf 6376054863) (lf 6376054863)) (lf 1056893)) (node (node (lf 33537051025421) (lf 9298239969427482083368) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 1157562559563251828) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992018976014504) (lf 1125990074983677978) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3350935)) (node (node (lf 8560118009301034123428) (lf 9372026963314640552008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465229) (lf 107756703105038) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 882803388466102322) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 134702591025331) (lf 141303619682316) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653068487) (lf 115454224449550) (lf 135804653068487) (lf 135804653068487)) (lf 113643749955257345633878072) (lf 6862900447727854010392))) (node (node (node (lf 43433863553039) (lf 7600869293167915466782) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058221) (lf 1157555957258895398) (lf 12685058221) (lf 12685058221)) (node (lf 1056857) (lf 891810587452260374) (lf 1056857) (lf 1056857)) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 9297996778346138517550) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 90162369576972) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389484589) (lf 945864778902454298) (lf 8389484589) (lf 8389484589)) (lf 3539273)) (node (node (lf 12684992677) (lf 9372081008709192351820) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 127550328356878) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 1044942872669405252) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244411)) (node (node (lf 9002857885867424645268) (lf 141303216979982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 1108019656671526926) (lf 14564384981) (lf 14564384981)) (lf 13946306041455445753914) (lf 7526983236581629083676))) (node (node (node (lf 117110136316053) (lf 9150422816960100646942) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 1157562556342026308) (lf 17114325179) (lf 17114325179)) (node (lf 1712289) (lf 108856617779222) (lf 1712289) (lf 1712289)) (lf 3490073)) (node (node (lf 160532187643941) (lf 9372026952319524274228) (lf 160532187643941) (lf 160532187643941)) (node (lf 50033081294923) (lf 945847186716147724) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584177088541573166) (lf 801730898591891492) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3359063)) (node (node (lf 3288702993) (lf 9372081014206750490710) (lf 3288702993) (lf 3288702993)) (node (lf 64327672045637) (lf 891803990382395406) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513076) (lf 9224317901636362715206) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7822104113566684741648)) (node (node (lf 9076653869361651925158) (lf 91268122460182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 7231871355800711905300) (lf 67626072694859) (lf 67626072694859)) (lf 9372076526007534436538) (lf 6715425576528734748700))) (node (node (node (lf 10330573028833030774806) (lf 9150566932148176764958) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548449) (lf 137449758998602) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 1071984262045827094) (lf 66528037642281) (lf 66528037642281)) (lf 3309861)) (node (node (lf 12215238823) (lf 8043708259921224646714) (lf 12215238823) (lf 12215238823)) (node (lf 14765654221) (lf 81365337014286) (lf 14765654221) (lf 14765654221)) (node (lf 1144045712696787118) (lf 7748524314949199642662) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342691)) (node (node (lf 168229171806259) (lf 141303619682337) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704470204565) (lf 1125997771565187086) (lf 134704470204565) (lf 134704470204565)) (lf 140204444672215) (lf 7527082309176361648144)) (node (node (lf 12416622761) (lf 135250735710230) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 90162369609750) (lf 6241820749) (lf 6241820749)) (lf 69827243728991) (lf 9150422815860589019164)))) (node (node (node (node (lf 13423018128) (lf 7527046288075924013086) (lf 13423018128) (lf 13423018128)) (node (lf 1126004373065261234) (lf 135250735710234) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6375989279) (lf 1125990074983677974) (lf 6375989279) (lf 6375989279)) (lf 2105597)) (node (node (lf 85837127663781805736230924) (lf 8043618180232095678508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125358554284229) (lf 91262015356940) (lf 125358554284229) (lf 125358554284229)) (node (lf 909419) (lf 1125991174495322138) (lf 909419) (lf 909419)) (lf 3473729)) (node (node (lf 1532077) (lf 8855392030659290234956) (lf 1532077) (lf 1532077)) (node (lf 5436416017) (lf 127550328324110) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 945853783786209330) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 99517816152213) (lf 10804740110) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068102) (lf 135247849668622) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445854497302812360920) (lf 9150296712871999160344))) (node (node (node (lf 44531361898509) (lf 9150395795362336374814) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091037) (lf 1157533967831318578) (lf 16980091037) (lf 16980091037)) (node (lf 1827033) (lf 1071954575231434774) (lf 1827033) (lf 1827033)) (lf 3440913)) (node (node (lf 1318945) (lf 9298086850338686091310) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 4966236172) (lf 119310502125765) (lf 119310502125765)) (node (lf 7583932461) (lf 1126008766681628698) (lf 7583932461) (lf 7583932461)) (lf 3260747)) (node (node (lf 11142328850567662002190) (lf 8855419053356566134862) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 185823505580115) (lf 747687700647411726) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576181) (lf 1126007667170033732) (lf 139104664576181) (lf 139104664576181)) (lf 3416479)) (node (node (lf 65424633258023) (lf 141303753916430) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368585) (lf 801722100888027156) (lf 14564368585) (lf 14564368585)) (lf 140204713140459) (lf 8043492070646436053020))) (node (node (node (lf 116560313417877) (lf 8043699237328807100446) (lf 116560313417877) (lf 116560313417877)) (node (lf 516153) (lf 1157555959406379078) (lf 516153) (lf 516153)) (node (lf 1990885) (lf 1107994367903711254) (lf 1990885) (lf 1990885)) (lf 3293467)) (node (node (lf 125906229469349) (lf 7896134305132256542774) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486246157188956235) (lf 1107976775717404684) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507192090831) (lf 8560181053094384680996) (lf 132507192090831) (lf 132507192090831)) (lf 3375457)) (node (node (lf 11879702697) (lf 9298276025712291807322) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 1071947978161569806) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040562678857908) (lf 9224444002425929318470) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7822122127965194256400)) (node (node (lf 1107989974220161190) (lf 107762944606230) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139091) (lf 9224119715764967358484) (lf 138003542139091) (lf 138003542139091)) (lf 8389615709) (lf 7600869292068403839004))) (node (node (node (lf 972878685320454292) (lf 9298239963929923944478) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105529) (lf 1157559258746617938) (lf 2105529) (lf 2105529)) (node (lf 1621357445551554600) (lf 1099009158747635734) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506473)) (node (node (lf 10920940896786848227364) (lf 8043744288718243676218) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 61028331806795) (lf 891794094777597966) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584161873) (lf 945847186716442662) (lf 7584161873) (lf 7584161873)) (lf 3244397)) (node (node (lf 133053122248883) (lf 10804707340) (lf 133053122248883) (lf 133053122248883)) (node (lf 9003002018649834291348) (lf 1044942872669356046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 135805995245751) (lf 8043699229632225706000)) (node (node (lf 16711622825) (lf 90170758299674) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 108856348983318) (lf 14832853205) (lf 14832853205)) (lf 115457138711704186634747966) (lf 8043699236229295472668)))) (node (node (node (node (lf 24740957921293) (lf 6862972508620426952734) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107771) (lf 1157533966891794468) (lf 8389107771) (lf 8389107771)) (node (lf 17114587355) (lf 91264431472662) (lf 17114587355) (lf 17114587355)) (lf 3252619)) (node (node (lf 990895282853224596) (lf 9298077842039919706156) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 5839118407) (lf 115454223958028) (lf 5839118407) (lf 5839118407)) (node (lf 7449960523) (lf 1098976173398310938) (lf 7449960523) (lf 7449960523)) (lf 3178821)) (node (node (lf 15772115119) (lf 9150566957436944203852) (lf 15772115119) (lf 15772115119)) (node (lf 16174948559) (lf 137447140933646) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 1107983372787466290) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408249)) (node (node (lf 103915996881045) (lf 141298384551950) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901719) (lf 1098993765584617486) (lf 8120901719) (lf 8120901719)) (lf 9445854496202495295672) (lf 9372026936926361485336))) (node (node (node (lf 10035389090458612408332) (lf 9297978755151535980574) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8523341883) (lf 1157559256599134258) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 891820483057057814) (lf 1810649) (lf 1810649)) (lf 3178773)) (node (node (lf 270353) (lf 7527109350565335220276) (lf 270353) (lf 270353)) (node (lf 14027399367) (lf 97859890528268) (lf 14027399367) (lf 14027399367)) (node (lf 1639371844128178220) (lf 1108000964973576218) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3162451)) (node (node (lf 131403519221927) (lf 9298276019115222040654) (lf 131403519221927) (lf 131403519221927)) (node (lf 119861130461395) (lf 945846087204503566) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028021) (lf 1044943972181033030) (lf 139104933028021) (lf 139104933028021)) (lf 3539325)) (node (node (lf 101717107957927) (lf 88520618360852) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 945837291111366676) (lf 14564270233) (lf 14564270233)) (lf 140204578857147) (lf 9371657643955939688476))) (node (node (node (lf 47830836387863) (lf 8855364983772758523934) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 1157562556476244038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15638241477) (lf 130849266286614) (lf 15638241477) (lf 15638241477)) (lf 3473693)) (node (node (lf 125356406538405) (lf 9372026953419035902006) (lf 125356406538405) (lf 125356406538405)) (node (lf 42336231399437) (lf 891820483057057804) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191861423) (lf 1125990074983989284) (lf 132507191861423) (lf 132507191861423)) (lf 3490145)) (node (node (lf 11879686289) (lf 9372063014101892137072) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206611) (lf 882803388063301646) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 1126015363751493706) (lf 66528440148023) (lf 66528440148023)) (lf 6641539514444890226704)) (node (node (lf 8120639541) (lf 17247584278) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051474) (lf 891794095046443028) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 114852675792889672658288700) (lf 6863008536317934354460))) (node (node (node (lf 50031738740763) (lf 7527109343968265453608) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445588753034933305504) (lf 1157560359734657128) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136904835899561) (lf 1126035154961088534) (lf 136904835899561) (lf 136904835899561)) (lf 3195187)) (node (node (lf 128104447402149) (lf 9371927876426256826426) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 1071938082556772366) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074417) (lf 1107976775717699622) (lf 132507192074417) (lf 132507192074417)) (lf 3211631)) (node (node (lf 64325255864371) (lf 141299189956620) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 1126007667169984526) (lf 65426781003799) (lf 65426781003799)) (lf 1117028513516011702) (lf 8043708236831480463376)) (node (node (lf 67624193450035) (lf 107762944606234) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832804045) (lf 134148203429910) (lf 14832804045) (lf 14832804045)) (lf 140204578889967) (lf 8043708243428550230044))))))
set_option maxRecDepth 524288 in
private def p23531 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186c30a86eb121d18e633186d68c5718ac31c46638e86198a2afc55f0c2e18642a881a31105228630d86170c2a21f425988788cff19fc38ac72d0e29157e00886810abe2284724488b840636522afc0110abe1a0429c8e4901fa1e72372c3351b8605aa2afc0110abe363c372455f86ce004444588d51166142c224843b0abd22ce44588d506ce0044224843b1c8e157e1ca855e91570c2c15548a18c32185c0d1889188ca153a445c27704d207322afc6c50c36186430a855e91070044372ce490d010a7614e82888d03186c30b86150d021b944b047fd88e622423cec46501bd1df652682dd14d91bae23788828abf1bac259895f0abe252a375c6190c2e18544b1855f129d1b9625b88aa8d03186c30a86808d8b29046d98a328d0312cc25c88a88c7b0dbc46f462f84ee09c470b81a48c430b2c14a44cb9c72033a08ac61b0c32041c246409f8c5e18f2008c27b0022185430b892f0c3624a413881310995004606486190c2a24b430b892f0c3624a4221827d04e20454236846f120e222c008877d0c4202fc34080d31192088c362809f0ffa077c009879d075a011c03881891c3a1922362c6190c2a24b40ef8617125e088c30d892908de222c2368907008a062434386270c92004c3ce83ad00e11a7e2528d6e8d03185430d89290c2e132c49746218c2a1864496861b12520454237888b0c2e24bc29288c901a6132e25a88a0873f118430d861901fe123208ac619022a118430d810d0919045630c8615125a185c497861b125212d4450811508ca036453e85251191045630a861b1252185c49784a90c3224b408a8a7d0a4a174c2918a83073e146428d851314e628ec53f8daf0d021b140b5855f06690e7e25386170c2a171c0fd821508a6365c51d41158c2a186c4948617125e12a430c8d8f147604541cf854f0a9a05f41a384cb14e60d8c523861d9c5e0a2a2ecc6e508a5132e30b861508a61bac31086810d8a05b419b81fb0b52171c541439f8a42185430b892f01921864496844304fa09c4286850f1506132c2ec88c90aa20e7c1b7809f1382037c14a87fd008e004c3ce439f868e077c539860b0892110c1b98a47008a0a2c0c4869f0d0e187431386bf0e3e0cd41cf858e8997143c53986150346270429c88df12320d2c52341158c2a186c4948617125e12d445084a9022a12944598a7b14ce132c6cec4531b3a0b5239bc0710cb61cdc32447058c561c12476c8ed0b52248a725c44d04fa09ec72480d300860062724c27b04e204c2723c6190c2a15f2356c7250aaf1c1c35645518aae115c2a848e3808a0dda46fc4630531235630a861b11be185c47188d5089a110c17748d589662352722c3d514c5390e38f8e418e6e1cd271fc4530cce1b9271ec6a71c7718940684e398cde1a9636a86a49c6f143c22d4e358c5e1942719c0d3021d38c61438e2f88a61a7c39586e49b1f11942888d8e923f186c30c891f09662542716c2df1afd38ae134843b016938a621985f90e821b5a19fc33f07b9389e23080de8a13186c1948508930326044c1827e9c4b186c2844e23894a13a2349c69304bd134627984d0867f0cfc1a0851907c13386670825e9c43145c0bc4e1f8c5e1b8a390c6290e411b7e219865b0e6e1b62316c62d0dbe10ca670c6910e831d0c3a046478e5a191a66fcce107a2337a70ec7370d0d386e04286c30ca71c5c3294e1988be0a5a70bc36f034d385610881c51c27146c0bd4e118912167a707c28d06e13836289845a9c17129c22d4e0981a608bc0d34e07845e057413f4e0588ce0ba2058c0c10161380e30184e89c03146c22d4dff8d6a1b0a6fec4a508b537ee2ff85808d171d0c3454df98946116a2fec60d0bf937de30783f504be025c3498df58e6e196a6f9c61309f6097c38287070d2d37c61b283429bdf1b0c6f6c7170e5d37ae15c82a49287119422d47118a2e116a367c7430d9d188e36385310c461c4237ac72b0de922ee30e86f509751b9e37384529173186c30b86151286132449e48b38c36185c30a88bb117212cc45946a98daa1aa26f4c2f51b19376e30b86151bb5379e17d8dde9bcb126c6ca4de38a1a15326f0c61b0c2a139a6efc49b1b191ad638b86b493ab06ec4ea4ddd85760aa2338c3491b9d189631286709bb7146c6ecc2150b8d199e30e866701a1375e1458dd59afa1afa31fc72b0c7d374e0b68dc3066d374636a86c69b9b37342294dcf88a60cdc6e6c6eb1b971c0c3624dc9888610ec1ee4dc78572122a6e2c33902de370e36386d50d0537060c180f3019d36fe0db8d9588a636540b74dbd85ea0aaa6ddc2e11b0936e61708d9e9b6f02240264db58006001c4ca4db3836a27c26d8c1b702dd36be3108dad8dd6114a6d5c0d10cfa36a639586669b4f368c6d2cd9508a5368e0c1816c8c631cac3184da186ca015a6cfc49b1b0936766b986b49b37186430b83670a9936660c284531b2f05b46cac6eb1b271c0c3404d9185b636124a0c55f1281363e30c86170332153a6c6cd8305b1362e22982f90dda362416c4d7f85ae35fc1434d898daa1ae26c3c2dd05ad361616b8d838c3e1ad26c0c2d7051635fe3588d7d8e561a7a6bdc6190c2a0e342bd4d7982520b8404480248c3f187c6bbc6e908a535d61c9857a9ae71c5c3744d71800e002c4ed4d6f8c3618540a184e89adb113422482a30599) (q (ReplayFast.packedGroup 6 0x186c30b800d0b4624f24bfc7170e0125f624e85ed0b6523262598010809f29b42f6804e9133110c21d83e10c36185c53488c911be22624bcc3d51b19251e25083d505b116ce2d9861f8c3e1cba485c3d312a9223630d861912162544239888c926724cc4be8a5a9267251c4bc48d791ae1574499497d94a60dfc4ed494786f60e044f146c5928e274436281b91449243630d86190c2e24324bcca7906fa27c24bac5b31bde0ce24afc1b11b2925566e6833892971b543638338928f1b140db89d4927735c44cf49398bda134a37fc72d0dfd24b65468a790aee2932377c6ef08a524a62b085b2921b25744478473121924062d5805e91e723c449d85a5127123c630b861511de23cc2d188f091ff0abc14348df85c22632453c8970b4a229a467c2e11321232650883d515151db6226844305de10ec1f0861b0c2e25d44d5899913760f541708898806722e43b280330ed922e6016802f104522de30b85ab0b4622e4478811d116d132630d86170c2a24dc49c893b0992169445a811d11dd22ce1ea88a98942361244cc921123a12d444d465d9226131c44c84b51229194605d804903c201c22a2c0710562197432845358a6a151422d48a182be010a441c41f0c1121e6267846f0ac92036039805490170c6c18447f386460fe422844fb8c2613ea3dfc32b00851e7e30b81f30a7e166a3c1c5170689188622f86208e7307ac36547378762108418e84508c7310cc31c80ae8e6b02ec10e807d01251bae0c1818717b11b36287836706851b2e1da80768d5f0bbc14946878c361864340c2b9125119e60f180f68cc314546bd465d8d3a1aba32dc27d088609c404e463b8dc218ea317c153063200ea314c50b0af5189e28585c388ba116a2e0c2bb052915de23189c08abf1b8433043df8a16116a1aac2bb00350d4e464845a85d7118c22d41898312202c3f9807f0f7d06260c4885300f623fa095c28d05e5017e02f844d088604aa02fc27d1c56045c02f41db857600620c4c07d00f221ca02fc44d08860bbc008844304e209f404e800d0c2e1854259805f1142203c03c8902823713cc00640978576005a006c271088609f430a861b001a0274406400f85de0042006c61b0c2a003c4a3800d08861134177801100bf2814170897c801b186c30a844d0892110c21d827d04ee09a4059887900f201ec480895507c20f742e185c1001a1e7c03b88b311be0d944c78a4b14d60bac16f8010801f185c30a861b12c2089c1fa861912be182c2248443087609f413b82690a460e9400780b310f201ec4aa83e107ba168419785df0e7218a43668353008a012402f400f8c2a186430d895f074a185c4b08523044e0fd405d844d0892110c13e8277001e1e7c03b80450126197431486cd06aa0a0417580110abe0b9c4c7400f874a02ec0f28049001d017e03b879e801f1cdc049400d8c2a186c134843b001a09f405988790c2e258430c895f0c16112422183ad03ca017c02e894b11aa0cec1ca83df0ab215dc2d0845b001e14842928371119e119c0b8862e801f089c1fa85df1c86162a006c9790c2a186c138827b001a04c4454812913910036007800d0c4e1b2c30b86150c3625841fa861912be1134221809705e60a0414689470a460e940ed8354812f003431386790022186c30a861712c218644af8449088609dc13886eb0a4214944678097008a0dd40d4851d0312174c34089910236045c2e341898c36185434340978c2a186c30b8961001a189c008865b07ea02ec226827d04f6062404b46eb801a189c39a865b0c2e185430d8961044e0fd430585df0dd6168430b86150c36258411383f5017609c41348095131e363c10b892d12fd1bae30a861b00221a1e226827d04f6062601081888cf3004430b86150c36258430c895f128e148c1d286790d96196c1fa80bb012e0b9c1aa46798c3618540edc04903b51926233829682570bbc027c6810021003e30a861b001e04ac02788cf008e076e3cf827d04ee011422480768257186c30a861912be1bac24989e6809f032400686270cf2185430d80d31152185c30a861b12c2089c226827d04f6010c3c1801f029e04aa007c0c9001a189c343865b0c2e185430d8961044e0fd405d861912be113413e827b012e013c467800f0313010c3c1400f8c36185401a801f001e22a2027c52503be0622007c0d30031003630a861b017618644af8649001a1e7c1d681e500dd003630a861b1476233c38f861912be185c224827d04ee09a403b88b3009e27b44a3819b0346157c1d2800d03b623540e8850b1106118c2a6400d84fa09dc2248077116625e413d82710c2a186430d895f0c16163c0068783003e04c4454400d801a003c3754a3b8c2a186430d895f0c9228ec3cf844904fa09dc03b86170c2a186c4b0861912be14940be89ed0aa2157c1b788829477077c05d83ad008e01b2383c6190c2a072428b857c8ceb1c1c33a49c18c32185c1b1894f8a1e1532325c7230c951a5634a825e925b080c480492988be122a48cc61b0c2a388a487c0bd00e200fc483c64b0e4618da46fc44d0886157c6cd88c988c60ba2459c6170c2a186c4b0861912be148c2928947009e233a344c7430d111b7e05d807b081a1b7c04a4883889a110c175464f8dc2193a3feca5514ce0be453d4097844e025a375c61b0c2a1bac23687fc8dd7) (ReplayFast.packedGroup 6 0x391625182ea9c8713cc23b4103827e040c0754e398a1a170a4f1c3d113c538ae0dc8d969c470b2c70c4e1f868e0cda31ac6350d4d387615d82969c2f0ad415345cb85720a9a2e4c5cb08b21722150c2f90541384616282a69c13199412f471b918e1c6a703c51b1b3537de332868c9bdf0b141544de785720aa26edc34714f1375e16d8dbd868e0a626d9c2dd1b3936be247848b03ee36ae1d9859a9b37117c22d4d97830605aa6c5c3c305ad1c5e16e82d505ea0a9c15687169af70bd46bac2bb054d35ce07880dc9ae332cc0028b329adf06c407880ec97b303f406d452f8b0a14ba53cc8c708a5297e07e80ec94b703f40754a59841605e252bc1e903a1295607e80dc94a70b74521c3d11b09290617a8d9c9477067c0704a3781f6074238fc71f1c82177a519c13f01f303e40754a2782fa154a50fc31f143d236646c82a6943f05947124a1985ba0d2c1454a11836203ba502c70f05b228061bc8dbc93e30f4415382a905ea0de44f1c2d913b737fc38749c981e203aa4e0c2a7055a0a1a372c34d030a1b924dbc2ad135f0bd415349ab8a1a17842e649a7830636ac0b542eb8a1a0baa4cac58512831b9c38a8566927718b43a54939855a0a9a494c467053123c616e828a91b30bd416a48c79ba20cd2450cdff05ad220e6eb833490cb14344a1472d85c20b52395c00116a91c8e0b786850d751c5e16e82868e1f0f4419c470d8e0a1b6a381c569067217ac1e185ce8a8b0eac2a246df87da1b7a37bc0bb1bed1b862d088f08ca30e9c32846d583de381a347c6191c21163e308858e8b1b18442c6409581760252049c0bb012517e630685f88bf718342fd45f78c1a17da01cc0bf0071162e308858a807f02fc01f403b817e00ea038c0bd00e101b605e806c80df02f403745df8c1e177a332c6e10cc91a1634786848c8b1a3c32246358d1e18d232bc6d50cad190e36a86428c671b5431946d18e461b42355c7230d551bce381870e8cab1c0c32a46f18e2e1bda376c72d0de51b8e395870c8dbb1cac37844538dda114a219c6e308651b6e36e84328db31b6c21946d78db210ca34cc6d70865097e34c825e8d2f1a5c12f40ad817202b201ec0bf007902be05c80ae9017107440547bf8c2a220a39cc0c711411cd606387be8d970314365462f817e18ba397c3ed0e691c060f78e088087031c021409b8186026a04ec0c30139141e30d85068a0b186c28245038c36140a03bc0c500ed17a630b85e88b3f18642cf46098c2a18222cec6190b39166e30c859a8b3318642cc45978c32165a05ac0c10169181e30a86068c0b185430245e78c2e179a2f2c6170bc91ba606287388ce71c8c339469b84be10cc70f869a8d231a4412f469d84be1a7434d46c7800e303a35cc4531b2a1bb437486d50e2e1b1c397892906710e461bd830d879e0b6413ecdff067104562298d730e0102ce13e844d087609dc138826911b224ec1c8830d0a2a04542538ddb0c4e116c23080b3060e069c4ca89db146e29645008a1f134e02840c189c1105d045649d8865022a265418688650e0e28dc49d839f143e294452f83910a2a185c226844304ee09c4313845b14b2069c22f86b903060ba452182dd118d24c64fa8001137523c6221843b04e209a41f0821711e10c361c8893b0c2e18544f184a70a32171422d83c308be0c345288a4311ab0b746cf430d8722278c25386150c2e14642e28ddb089a236421d83070786112413b826907320744186894111aa26dc6f38a6c91e7127c16a4743893a24e2186c43b089a0c3454389af1382235208ac45502291ae622e89c88cf71d0c33d43918c321854224843b142226ac50888f311b2296c2538ddb146e112421d8391089a0c1c35c89a691e7236450884a71bb623cc4a0844d08760c1c49849e3932a297c46c8a5714b617b402f498d820e03aa49dc8d90c32185c30a899514ae263449d84a71bb6146451b85c703f6294424f89e312be15f24f1c8d9132a24ec2538ddb146e113421d83070892296c4d383990d7124ee46c899514be26346b88a270c3218544d3893b0e0e145451b857d0362295c24e89e314a126364ca8a5511b2186c226844308760c344d38a05094e297c4f883db1382263449b4a058c321854224843b142226ac5088995134e10ec22688d9061a281451b844914b60e4435cca570c2e185452889c1093e235422981b10dda365436a81fb0d72172c1e182d8942326544d388d914a6295c52f849d08a61bb436a86b914ae127452889c1079e0b6249dc99511b224ea502c99511b235c451388d70e0e24ea4cac009000a26524f1c9c11b2a360c48082d89357144c6ba4933893e3632498c43b08860f74224839104ee09a40e8893311aa24c453c8a6d07a2286246bc4a71bb5235646a86190c2a235a08dc5ed023523ce46c88f29283270417c89aa91e700144d748f191e2240430b861511e524ee52b8a5b14aa297c4f885ed001924d649a89b691b31a7c432c93b0006278a3c0c86500561e0246ac6190c2a23644a088d491b3156c2b088d893e313cc52b49ed8b0a159a4eac5d30a551c6638187188e631c0c3984935800628ca46bc8d7126927064ea89c114ad278e0028a2693ab0bf417f8a509393174c52c49c185f629a24ccc49f1b1526464c88e45141126461e983cf1409263e30d8617001a254c2d288f8931b))) (q (ReplayFast.packedGroup 6 0x6e44a0433d84ee09a476a4119867a228c08c83c308da00342ae800f067a02cc1568a71054e0bd46ce82db0b8218a22aec6170c2a382c2e488d70a1a144c0fd855d1269228e15680b3054e113421d869f061515762c2855d1b2a28fa29cc0fd0035046623682ad067a04642ec86f50a7212ea08cc33d055a046429cc2db052a003c29c862994e20b7452745398c520b74705850d0a2614e452546299c1614342898a6b0a7316143be433d8936125c53483338d3e277a08ccd85001e29c423682ad089a110c08c82e91d860d1c1998a6b0aee36b47788a6286670d1c30c86150a4216142928a6d0a2615f42bd8379067a298c6e68332867b186c30b861504ee09c419d83650b92232c0b881a88233003c538846d055a11ac30d86190c2e24746d682951b96294452282a906f2046453185190cc20cec2a68ee914d9046630c861706663b5c1a38de314d5003e156861b0c32185c226844308761684007800d093214e42d185d30232228c31482e9123a0f6c19e8d85129e29aa19ec61b089a110c17485d91afa10ec48e83db001a186430a8347067a3bbc2bd891b0ab60a2c52646299d8625644a98dad1b960d1c14085770c520de41998d8514c518a6006861b0c3218544a4855b0c520cdc49649598b42110c21d83db0aee254e6c28a6a9147186c30c844308760f844a841198a7212e416d85d3001e00342d185a1055a186c221843b04e209a414a83e1131e228c10b81110232246422d85170a221df42f68a848a73003c2d0861b0c2e110c21d853907b626444a945398c2e186430d800f12ba0ab424c853912b2116c28785d90dea12ec16d82950efa161453582dd1495256615684a5123f02cc452c44d08763bb229cc6610165003e00782ad08da14e427984b50ba612cc05984a1114a247c54386e708a61c546c482a709420bd416885a314120aa24abca41054d247e2528a411bc1229605985a1088610ec33083db114a129434f845b0a1626ca452c0b30cc2186430a8a8514ea142c1e7845b114a256408c8ee68ac717b42b14539801e128423685a1055a11ac30c8617089a110c21d827b04ee224c48f812309e612dc49582e91d860d1c51883db12ae0f3c6d68a750de614ac53b84a50d3e116c087853901c128c61a3844d0886185c30c892b05d212842bb85d90dc614ac542869f136728c400189b2923f128448f89839cb6130248fc2db05ba0b8414a898292031b8c2ec400f88da0ab423586190c2e1134221800f14a2291417482a9120224ac486c2e7130924062d086190c2e12d42e984b3113a29ac00885a3123e3bbc7258550801f0ab42268443120212cc486800e920313cc534849908da1684156846b0c32185c221843b11261bbc6d685d90d0a1bcc37a8ec3068e14ac535857707b6255c480829505b613040918e1f01c2363c0be816d1471387e13d82770d3e043a486c4990b46174c535857714c636b46e58e1f052d224e15686190c2e2434238846d11253bce0c380ce9de3372c19b4dc9816619846e44eef888610ec19d83da9ddb0c2c1534eeb9c5e0a12774c58514d53b9e30c861712ae169447d4ee5822a1d0a771c5850ac53b860c18e3e9dbf12742294e3d9c7a0a1a76ec2ad1c61231e46384c49db70d2453c4ed98892110c19d83709daf0d241994ed58cc20742769c2df1b393b4672086d68cbf1c1432f4ecf868e38bc14441d79b12075a766ce7b08f1277e4ef800714513b2e1e783389d930f3c4aa4ec78aca3b1638c8dac9b4b36940b54ec3889a110c3574ec194e60d2453e4ebf872a22aa75ec49f1b393aee54185ed14fd131626284529d731b9c376847894a3299c52882af148928be07980f101d628ba75bc2af1c613ad6272860884bb07b42ce40bf817e1b6c36c862b0c9600f412e80709d67026c04e823100a90cfe21f843707760ed419f4eb187ee0f82757c4f31cb612fa4d1c9a113461142508c13314213ab617c82d49d5709440e84ea9884a0c1a4f3c2ad055127964f389e504fd3a9e2ef8e410d253a961bf83349cd70b747354ea3868e0f0c1a14ea1836203b273fc461021a0b1473f80dd054e05847264e9f832e05e274ec467024603840be82db097224a41a385309ae7048c6b94e9b837205ba74cc22f02aa09fa504c3790ac526262e785c707f639b24c3c989130e09fa503ca09140e09fa701c4a3028e380a74bc58508f13a561a485309d2716142964bd586922f5252cc51b03222962748c1610a093a3e2ee83eb0d353a360038c529d17001c61f4d8787a2361a744c31f054d3a1e07f80ea99c333842fd4e85833205da502c3d11aee114c35a8dd114093a0e6be88f09d030c9c39c4e7f88c20434162848e9cfb0cd473dc2ad06f20aa273cc3470685098e0f482629cef14641a18341070e397a73ac3031c2d39ce31280cc9ce317342e382530f7d39be2e785c5045a17a2736c2330bd123660f6859a857b0c0c15e82a684c7180c0e841d78b820aec16d88d883a7075c13181d29b6307ec6d84e6b85ae0f0c1a18347051539a60dc8d949ccf117c15c82949cab0b7472a4e6586c20d0a731c46306c60a62730c04700e1397e1eb83d908a139762e685e904c2182272dc6f50bb139661b183409caf14641a24e5588a627063528db305ea2702729cd7d050d39462518e389c9f0be46ce4e4d863e1412723cdff066d) (q (ReplayFast.packedGroup 6 0x115430c86170c2a11342248443087609c4134830b07ba0aac2e28217024203a42be839485cb119c232846101ae29145358a6705ce0b8e279814c859b36a406741e3898e36720a6c61b0c32185c49389250a4a230a07ac61b0c2e09ec13b827104d2293c4c085d305c2249a065c3d1066d003630d861908e2078c27982cd001a124c53382e1131500360f182cd08e213cc059800d05c20b144c5400d855a078c16684b708e2003427980cb0166053424b84570c32185c5108a6708be11745228a6b01ea114c37786a50c4a0a2406883490a4e298c49f82a306810b3623881e309e6125c30d8619059a299c22f84931dba2912166c00d0196185c226843b059a0a3c1858914851f1134221828f05d10b3600680cb0c32185c226843b059a0c2c49f42cd8c361864249800d0196185c226843b059a0c2c48442cd88e2078c279896d00be13d406580b30536125c30583a90562155c6bb82f70d6a2a0c16885f1078a1b6a0f1c00d0196186c30b844d08760c2c49e400d8166053430d861905ca00340f18468801b1314226844305ca0ba4238845d001a13cc2598011059a0bdc75d42cd88e20034279845d0966113422182e505d2004429080b308ae115430c86170c2a15ec3308dc906f2253c2e28a830b46252a006c00d098a032c1718470801b003422e84c5089a110c17282e9019602cc23884970c3618642a58ebb08e6125c2f685a30efa0b322a5c00d08ba113422182e90c3610ec33083db0a96291c54182dd0b4624722a5c443087619841ed84570c2a18642bd800d089a0ba424b861b0a96168c239ca4f0c5211ca2a5c61b126e0a8c44644c5898a11742388a670196125c6bb897f09a204cc07589de898b11c40a68a2105ca291424b861b0c32156a172c0b305762292171c6150c2e115c22a85c5078624ca065c0cb05ea35d405940cb85c61134221847101960bf4224843b05ba268a171c47101960bf417a80b3092e0a9c156844d0886112421d8e2f050e268a0f1c2c50925049e39086d8819711c417a80b3029a186c30b896b1442131402f84c7082a223c15382ad0576291406582c514cd03d65228471092e3b3a065c61b0c2e113422182e9124e0b8c172861912ba078c24b846b01ea11a409383470a960a2446686a101961bc425e41278a42185c30c861b12ba017c30589450aa20e940be862d08661c9c2c585f51c7e049c34e44c585ea02cc6ba8471089a110c17484c5098e2322262c14d1442291423884970c361864262855b94d611a424982ad1c6212e437785d90c4a35f40688529051113162388a45089a110c17482f5092e186c30c845d14ce131425c8473910a24942398e30898b29140a68a21016611c424b86190c2e176471f8d7d02fa15441a3893905110a167628562844b364c0b5414d88e205342338a45092e11342218e0508ca29ac2308a6709e6243430d8619110e2494442852308e63baa0a6c44d08863814230846508ce11c422b84550c36186430b8615029a29f452382dd00220a141128a7f0bda2a0c2e282f7124e2494444855b1db2246a17bc6150c2e115c22a85c50786125c26382cd9b060b42142c44d088638140088461092e186c21d83070ffa0b544898d890989089622b86150c3215ec1bc844d08863814008846708c2291c232861b089219841b88a731d82231c48b414d829a09dc13d826905ba119c13882e113010536279800d089a110c702846108ca119c24b84570c36186430a860b0892221c492888503c611cc48282cd050a25bc44e8917074a0fc40a68a8d0b1615ec3938d6d1226105417b862c829b078c2f685f51d5e08940a68ea6913b292c449c3471dd50a1630d8619124a112422185851112148c1b885d90cc235f41428a4c9113186c30c89250a46245a443c61b0c32185c493888908de24aa238c471150e221c54586190c2a115c2bd837914d2126c0598ec90231221e30a845708aa185c6e485c488e329a446f895514f629a424d84711aee1ad42318a850b0a186430b8887051e227454585d31126244244eca690936115c22a86170c2a362c2e2488792aa29ec2388463150a16142338a2308ae115430d86190c2e18544958887124a174c4a98a2e88e3255453d8a690936186c30c8617089a110c52482e905ba255c2328a850b0a24ac44389250bb212d42388d7d113a0a1406c85291189255e5348a4905ba113422182e912aa29ec24d861b0c32185c51184690bb236a46be88f1050e0d1c449855102fa38fc06784b508e624924aac45f1492186c30c8493055a29a416e82870d4a126c2294953896a2a2c44e81110b8d254623880cc929f29cc22e8a769297252c26249498bda25d246ec37f12a9234e424883b00c21e3a23ac5a310a50466543866114e903962ee869a801f02cc156800f01ca04620ebc49b05a9046608c8a710936255a08cc8cf14e103960728e0b0a26146c08c827704d21a7c0e786c50c36186430b844d0886238446e84b305de234a072c47501ca232c15682a705ea114c6d981d7149111d607288cb1146046415689af0c3618642798443087635dc373897f0dda134423a813301e203ac6da83dd13f628ac1e8895081cb232c08c82ad14d213cc4d782a906f2382c2898d770dce29b44bf86ed0e2a134423a8567026603c407280eb1451232e24d849714d1228e28c8e0a8abb) (ReplayFast.packedGroup 6 0xc74155493d895e14c249cc22f034924de46b83d31c3524d61fc82ee92670134498c07d02d924b61a4852e8f3b066428885548cb7092c070865b0f39249e24b85d8815b08f41038df70159249615c845f091d247e09480cc923b050c275491b892e3aba48cc37f1b89245e24e8948922b16442a749138ba6260a488c64b0d29243611385de921314440bb49078a36082c2e34905820a222400e48e18642216a46fc1ef03ce03b202fc3f70836017a46bc3d306710cae00a801b06561ce2467c01b002a0ec4195827e919b127c75648cb82a60c6427d439b83ca0eb4037890700790e5e1cd8437072d23260158245015d231e0f2858a918b0f4c19b43b7876e0ebc15448c38b0215f41c4859e916f10d4220830a9163375414448af84a6108c2bc86088fe70a8c3f9829507fe1922276c2ab09d613b425184d08a1314247448e24914b1914353489d863e140a44cc46701bd224e4448539802a1cd429c48878bca17a421a83fb0c12173a17fc88711260bf417f8d109127346c17d8d12911f0fec2f3488d84a6181a444c1eb01d9221e5b48b6105f22d8a442c0ff08c203740898e8690b70564021485984aa1a3a40bc5c90b9e14342f44815884a1ff612986048fe70cf42108649075e09fa1cfc41b073d1df62e985308edb3b442ef4737879e0cda383c10d1cfe037400c82bd0e71042e08580de8dc30ebc1cc469f81fa1a7a36ac3bd0b3d1b161ff827e8d3f037411780de85e30c6c18542ed85e21104176468f884a3ad2343c41d08420d12332c13b02ca03aa330c4a509dd0e7e1d8839e8cbb0bf416c465b83d208ae0ae822b035918a619b86450d91186e4e38619818e031407e80148c2f375419b461581860314029460b8a3a0d022fac14301dd0ca619485028be317fc2bd457789d213bc50f80ea8ac7146c0bc456185ba0b522adc19902e9155e28d81768a9715cc46c45378766167219dc3af06760e52218c42d085e10c42d2823f1d4d13660fb868e83bf077c292858a89a3108c12985790c09132e288819502e913261e08076898b136428244819c4a141423cc5e708e7128c238ce390bd100de332862d006e02b2228c3c10b3d113629b823308b6112625185e688870fe41ff8342801b003474c443b801a39da1e2c00d1cbd0e7e00687f2867b003439b4333801a1b5213fc00d08a106b6006827e835706b413581aa85ef2404296428f829a21c213dc1291c7d09de03d87f084e322bc45885a31159013e2658288801f11dc6b984be801b003c027800d13e909a62868e0a83c70d346e7411b8832092471441198692220a08bc1851b4903d637386ed1c85035e2898e0a81671fdc42b807911cd013e32d804f01ae0036059800d0c2e18542268449088610ec70585190a260f741ca85c90556047448c830a81af113422182ef001e078c30d8617087628741f088cf137602843d7885710b2216c03e84b51086045c40b40b58f46206c03e881480bf0cec1ee404f887609a405a401186fe29e2007c6190c360034007848b058a02ca007c0b300221984027800d001e0cbc0f184a10c32185c02f80d7125a2a3416e850f1126153206bc05f0022013c08d80d7001a1a7c252845b0a1e26ca06bc05f0022013c006800f03c6128430c8617150a15dc287854d14920d1c16e8eea80bf174c02f80b300221984027800d03c6128406b80f509e617b46bb86f109760b6c2e0877c81eb02cc008804f001a003c19781e309421684221843b023216143738dad0dda1bcc23c8e930a5603c41a38271147a147407a427182fa00340c180df1445035e006800f0166198430d861504ee09a434f84a508b6139c28e81cf126a017c30c86170b0a2384488856105462532027c0b30022198453f805f0bda29ec34f80d7145900460f1801104e2113422182ef03c61284454804f1b9e00346de4271894209ec13b827104d236ec4c34011889a110c17781e30942186c30b827b04ee09c413483cf14e6261c17080110b46249c2798d9d14ea0bd414742e586f237a415542e385ba35fa147c4a51bc1085e0da816a83c702cc006844d0886078c52282ef0b81078e19981e314ce003400788cb08a61a94486828683c71a1c52289df073e2884006861b0c32122c156848d01e20ccc46586170dde114c31286a5019a033c143828902fa12dc25c83470aa225742938a6a822b0454268414d91fa01e440440f587c20d0a06bc003135900366da800d0d3e267c00089d0809f09ec13b827104d20b8416e8980801b085c48f828f001a013c06a889901ae0b944c240d7842e247c147800d009e035424084671132125c221843b07c2035c23282e301ea185c53e8a47141a174c16e83d5124103d630d80f51496285427982dd07aa247207ac14d09e60b7407a414d8022078c0a642e3951e233c1718a82842f003402780fd08ae115430b86150b8a171c46b8dc903f636d45148a250d8a3792027c91f051e1134221843b0166392402f82170cc20c2c17b88d707c222643b6804f05fa0cf445b84c8867b186c30b88cf0cb90bde0598217089a10ec48f800d090209ec13b810f1c920c2c330828f08ae115430b8615067a03bc08e85c711321db402782fd0dc224c2027c04f14e1085e48f8277001a09ec240810f042e1c1c059844d089210ec75f4217923e09dc006827b090202cc724810f08ae)))) (q (q (ReplayFast.packedGroup 6 0x3894402815306321a7412f87290c76193c059858d1be6156426186088167030c13c844f1c4a201423687f50e7e031c3ac8319075a079430780c10f6e00e405b84b3095202cc1b885df0866148c29280a9014a1bbc317806d0c8a36da1b8c0c3089e11141f8812b1001096e30780c3018e1d6406087b7007210f405b844f04f2099c12d8605031210641b8846b1c4a20140a984f319c10dc606080c30f6e106430780c70eb202dc1b8880502a60c6434e869b0e52176c2c743718182030c3db84190c1e031c3ac80b7089e09e428284c30bf61d1c3a5874d0e421a742c7814b0bb61f3431684df06221ffa12dc60f0186031c3ac8039018202dc227855904b611ac2c6871d0e521d0434e814f0296054c3e387cd100a3a4426e84c30bee062212dc5590072183c06180c70eb2112c06080b7089e111413c8e2515022014279815308da11bc25984b50d3a1fd43e080b30f8e1d3439485f70b160e940ef81890a4220043ec8701051a0dc428b817b0af21e0a033c21f0c1e174406080c30f6e08f40638759051e00e42258275016e113c13c80670b9206240de8e250b3a167c54088050ab2148427981530bee1d143a68e410d3a177c0ee83f10fb2150c40041bd818e03140de8489002906f606380c5002d02fe4b684830039019e2e8844b087a09d413380670c1218142cd84a30a1a1732033c5d10182030c3db828f007215ac2b887e100ba27cc030c4a70b9900e621e80c304de111413385a10bce00e43028607017e15ac2b8856f037a096c101828f00c201e40a688030fc2019c1c140618182111413785a10bce21c441e886900c20e0e4e985d302ea12942a089ea84b70304062844504de16842f380c7016e030c227827910961dd447e87eb0f3623dc468860f07ea089c03383a10826076412085d313d6164471288f902a60c6434d41bd8b4210f413386050ab2181c222826f0bce030405b80c5078e0f4c1e681bd03fa09dc30785d500f6096c469884907421b6436883828bab030406187ab0fbe1fa402e81d907420e0c3698e3500dd06f606080c30ba902fe01c844504de16842f380c1018602fc0de85d580fe01f42d487bc837b168421e82670c0a156430380c701861a240de85d504b601ec3a9831906221fb426d87e48bab07f41d681e5088a09bc2d085e704ee183c1e683c7018e02dc061844f04f2049c316846b0e4e38942c585d50d36175c03d875302a61fb22ebc0c701821d840a9884c837b111413785a10bce09dc0fe843d04ce181c30285590bae06f2344c0c10186213c03d87ee84ef030406182768baf031c061825b00f609143a987cb063213743f6425b818e03043b083190622213426d884483fb030406180c50f1201ec3c741bd84ae096c1e683c7016e0eb43168727037902fe2d0843d04ce00e43028559088a09bc2f380c7018202dc2278279018a02fc712872503fa212c3ba88fd0f3623ec47c860f044e07941d681530bae027c71a869d014e028c100c62f011201b20fec0c7018202dc0fe8201051e01e443788710eca1a244364725818e02dc06180c50fd6202440387590f1620140fe82010d13183c0f283ad02a61a742ebc729037b174c2c540bf8b4210f413380390c0a1564303844504de179c06080c308d602fc10181fd0402175c0de880700f221ba0dec28f0ab2031c05b80c30c2207941d6858d0e3a1c9439486890e0a1a74453812712b201e420b8413014a1d643ff8803037a052c27285790f91256626180c701821d94465814b10da137441148a78986031c060879300f21d94465831110da136c42e47938986031c061875911960c4440284db0ffd175e222826f0b42179c06080c3090a175c404448580f20fd4438428f8182030c062879300f21e2a093c61103ca0eb4093858c817f130c06380c1016e030c062884b0eea23f43f5879b11f6183c1fa81e5075a163439287270e0a232c47c84db11de105c188862c8073111413785a10bce031c06080b70186113c13c80c503121834147895910961dd447e87eb0f3610641fa896b0bfa053c0a981510296229c47c888104e23a447128485090e137c47d88e511de0eb418b802d0db602fc3158089007117f606187eb088a09bc2d085e711fa0fd411380c11096106412480c50f36031c3ba860d016e113c13c896f0d3a1d3439485fd0ab225d447c8e2508d6260447d848311ca0c5c1d5869a9303111413785a10bce23f4062879b075a174c2c74975816e1a7438580c50f36031c3ba844b04ea0c64465869b08d60eb42ce88fa92df03044258419049203143cd80c70eea18342258275016e07840ec81e503ba220446888fb118225b447c831912de16744a285590ae623d42fe88f7073a24ea4b7c46b091213ec4728709075618b24b6c44f04f21214712496b888a09bc2d085e70182030c0c4828f12b210f422782790986141447c84c7061623ba4aec6db0c5600f234bc03d0c561a5a057c05d03b23824057428f8182030c2d585a5051d256606080c30b4609de13b885092af10f4227830a92ab09bc13c813092a7280c170897a929f072428b81770a2e072425185ff0afa07cc076894f0a83150422d494f8392145c2ff857d1bf60ecc2cf84a308fe116a4a6c1e703a9252e104817889d7129427543a5874a148c2c549498c0a3944304494583e6150c2cf493f8552) (q (ReplayFast.packedGroup 6 0x212c03688f900920924122818907e222b2024c0c300ce1fac060884b089e09e403688f90a0a3894045814d044e0fd426180c50f36012447d83ad03ca01e40638775007202dc0478189083217ec3a5874d0c5a1a74188814b11de137c456408f889e09e428280c70eea030442580b707e2136c45688ef0296105c188869a811b1c7c2c7408b84de111423c406d818a019c3cd804911f60eb40f2807901861fac06387750182212c05b815306320234036808b011e243a046c0c50f36031c3ba80c11096029c051839a80db029418c81530d36097c04680910c76193c31780a100d902960a980ab0152029412f863b0c9e0802024c07900ce03143cd80c30fd6031c3ba80c1109600e42258275016e09bc2228221009207840ec81dd11022344460896d039e23e40c48319083202bc2f4859b09b205342ac88e507ea0eac08d40af818a1e6c06187eb0182212c05b85210a8614fc47a814d07e60e9c3b6407980ce03044258039018609bc227844504f2184c306860f12e223e40c4814d0b6e11c4712404980ce095c1108079018a1e6c06187eb018e1dd4060884b0072112c13a80b704de111413c825f0d261a5432780e91c8219cc47280491102194447a80af0bd2167c0a6846b090603dc47c80c9096a04c444b404980ce095c1108079018e1dd401c896d00920c6447c42578182212c0618249048206240e788d08443030c03387eb0182212c13784450442089c460837102990126062879b01861fac06387750182212c22580b704be1a4c3278e4101d2239426c80af11ea0fcc1d380490d36029403640e98c9e18ec1d583a4815f148429e814d07ea177a03cc0c70eea05440a9888112da23e2033c039018e030405b80c3051e019c03c821d0eca02bc214842f085a0e9c1d083ab075a219c434885510de03a4102818904ae0c0434e815102a6204c1e3886c8603112c06081e103ba204c419854309b1095e225827501821d3439f85f90ab2166c290853d09110816225843d04ea099c2b781378b3a25242cd40e98182030c11c823f107a073c0c440af8182019c03c80c70eca0874147803904ea02dc061826f015e204c0a881e101d20624102886d0c260c6409b8239107a073c437846f04ae243c01f8045008e18dc41987210ce6163c33c8521019206ba12bc1e102a20304061826f04f2007c04480b500e204c432680c90cea19e209bc1e102a2097c180863b026d081606380c10eca02dc22782790a0a136c1f8885d10460c4445c823b12ca1a5a074c28f03c2031c06080790eca054410e80b7089e09e4306823f06021a7412f80890e9a18ec01f842b063217ec43684c30a0902be060806700f2031c3b2828f007202dc061826f088a02bc074825703b207940ee883d10de20cc4b6886d0632073c0c482050ab215cc43484110bf21d2c316848506e314fc2f442058182030c03c81cf0312031c3b28319043a112c13a80b70f3e167446c848510e2172423585211522177c39d873d0e0a18b42f988ca839f112c21e827504ce15c42ce894911b103a60338079018200e40618205047608e411f8823107a062407483f110da0dc443884c509c6137421e827504ce18140e7851b0b9913762ff84a90966361453744c5887a099c262437181d209d4137844504f2179c2f485b701660dc2262c6090c0e1056289806087e3113c13c84dd0a0908160338079015e031c0608765007202dc061826f089e111413c82050296054c411886d098a14141e384c309be137442a885d0312205c18b84150bce17ec242893a840b019c03c80af018e03043b2821d051e00e422580b70d3a1a5412f873f0c9618ec1d2885507e220cc102886f09b2148429f84850913177c438420580ce01e406083f110660a3c0638765016e02bc10e86950c96097c31d83a510aa0f1c43686910d161a7439f826f088a08142f48549079a219a1f8c0b700ce01e4057821d0d2a192c730828e879b0124038420580ce087403c80390182030c24288710bbe149425a8521106602d4380816904090f1e2278279090e38921d2c317070701c409bc089007d02be06086130c2221b44b6886e80cf0a3c06380c1016e030c1378445018a1edc3ac823d00ce20242f480af0a7e14f43ec8059100208640ee804b074e259c18087c112da20140a981368603054409bc91100e102be222826f0186019c40485e70bd2143406087b7047a0a3c2278279100e053c7128805060216dc05782190fb2151c22d40af8186031c3ac831902a60eb40f286110a4203043db843d016e099c34e869104be1ca433d863b0b1e231c23785590f8218241d280af005600b43e6868f0ffd02be26180c101861edc05b80af026e1f841c187cc874b030c063875901821edc054803c870709d413c80e906e3219408743018186019c404844504de096e2f385e90a1a04e20a7c44504de179c2f4850d016604e625385ce816710f413385b70c4e2522033c0c101861edc11e80c70eb20a3c22785d1043e019c40381e5075a096c2e480b308d604e40a7814b02a61f1c3e6880509ba3a4209cc5d10b920eb40f2860f0186031c3ac80c10f6e10f405b82670d3a1a4439486bd0e1619ec2c685590c12130c3c98df3100a136c26e87ff0f9a105c0168301001604e2059c5d103ca0eb412d85c90c1e030c0638759087a02dc227827904ce) (ReplayFast.packedGroup 6 0x31c0628039016e18b421986d90e7a19dc71a86ab0bbe01b43d682b3050201c43dd896d003901c629080c1018a030c3c3844b088a0794291807111c61eca036c52100b60304061844f04f21414712808b0f7a11ac0638751018a1e1c13a826f00da0f1c3dd87a103ca14940a886790f4e01c40648045035d016e06080c501861e1c1d583ad0f5a01b43dd403f80760304024807f00fa030c22782790a0a389404587bd043e183c26180c70ea203143c38039016e10ac18883170f621eb402e84df00da06243d287bb047e052c0f28ce08077012401c80c7018202dc061826f089e111413c81fd00b61eac3b080a7007e1a240f2803b08560c64188884d108a141402e84df0902130c0c4881f04ee091c0a5822719c100ee02481fd007e1a241d681e5014e0304061805b0f560fb40638761007202dc227827900760624205862d08661d2c0468505098617ec12c80a8811b01240fe803f0d120eb405b80c10186016c3d583ed014e00ec0c4840b017d00ee02481fd007e1a241d681e5014e0304061805b0f560fb40638761016e113c13c808d086600ec28280ae8077029c02481fd007e1a241d680c10186016c3d583ed016e02342198e35013e18b439381e5018e1d842278279016621140728e2507e211ac045881f0b1e09dc0a5802f0a460e9401d8847014a2102072c0c100b6029c02481fd007e1a241d680c30f560fb405b808d017f10cc0f280c7015e1d82059c0a7009207f401f8689075a0304061805b0f560fb405b808d08660794063876100ba02be2eb80a99c6a027c1c1408d809200fc34480c100b600e420383cb07921024424884500ba213404680a9015e29bc055c5ff015502be06082a3108211b453240ab889610f41cc40a9887a099c051c609087a113c183838d14c1023602d80c100921024422805d0bae101c42481fd007e1a241d681e5018e1d8406187ab087a113c133846b011a18242ac858d0e4e03a442082a31d51024631385e90b990236235805b0182213402481fd007e1a241d681e501861eac1f68039011609dc113808d0a46149425984b5108e20ac421809101690176227827909b6141201fc0a70182016c02480c3014600fc02e8407081621241028188814f030402d8039018609bc227844504f2184c306860f12e221340c488511c4a02cc2f4403f8182016c06187ab009207f42258275074e0e841d5884710922104102818900da175c052803f0b3a167c4a285730a7a20ac41d82770446011c0ee82430ded00fe03685d70182213405180c70ec211ac01f863b0e1213ec26184c712ae2112052c0c1018e1d8406187ab089e1114010812b108501b6227827900d9028e06080c70ec2113c13c8319062e2134420806d8906389202ec0490182030c02d87ab07da031c3b081fd016e113c13c862d08661cf433b809f1c6a01744268e2512da120c408884102a207841d2405d80920304061805b0f560fb4063876103fa00e4225827504de113c22284f102a6017429085e90b3e09dc23584b3096a210c05a806d108e024441581dd074a04ac420409184de113c222827902620bcc23080d3051a123a036c0c104de09e4294882b02620324069881103c203da02ec0c101861eac1378445121a21442f4853d0a7e211c41581dd0799016e02d844504de096c02e4067894e205a02ec06d018e030c024807b0ea601743f6831902a6030402d81890c1a019c20681fd007202dc13b85c907d62a242798a81037a1a240f283ad0d3618b42ee87270b1d01b606380c3009201ec3a9805d0fda0c640a980c100b606243068067081a07f401c844b04ea02dc1378445098617ec3a4874b0e0a13ec235808f0bce09dc1f5862d075a1a24036859e811f09bc22284a3102d01b629087451c821d2c05b80c307d6177c3168223074e1f442a187e680bb0304061805b0312183403380c7009201ec20681fd0072113c13c80c50a0a3894261846b011617ec13b87470e961d341f5872100ba02fc344405d818e030c3a980b703ca0eb42c7862d0bba0c4434e87e50296137c3e5405b80ce031c061804900f61d4c2068039089609d405b844f04f2016c3f685051c4a0fc426d84d501161f2c3f2808f04ee052c01583111372183c2ff8e51136a166c4d886890b0e1624072405b8186012403d81fd0072112c21e827504ce01b4048805b0d12073c3ef805d13e617fc09b405b818e030c03d87530f960c64309840d03fa02dc1d680a30d32198c02d88c88147030c137844507d61fc405285e68123012403d80c300ce10f4133809080db019c024807b087a030c133806d0123182430385590a26024434480a307d61fc4052c5b7011d028e02481fd075a079406380c300f61d4c18c8613081a02dc13784450c5a1c9c2c585210bd20182048c43d04ce182406380c300f61d4c18c81530c2610340fe8275016e09bc2228279039e08143ef87e900ba07641d089e909e627942c885e913d63a3c13b406d818e030c03d87530632184c20681fd016e138c27287e5005a023c0368689039e08143ef87e900ba0e8431c406d875a01b2047c0c304de11141f583e70fe21f9c03cc5350bd101b606380c30ea60c640a98613016e2572033c0c70186012403d875303fa030412c8249014e028c122824103121f2c3ef83f1039e1fb434483190735012606080c300ce))) (q (ReplayFast.packedGroup 6 0x1744258843103e168c024885280bb10f4060844f088a099c2d485a510ae208c43980498c0a138c024403f818200e450d80210ba6284c01784b3087a031c227844504ce019c2d485a50eca215c439803f0c0a017442e4067818200e450d80210ba6284c01784b3087a031c227844504ce212c3b088430b4600fc42988450c0a017627080498a160d4a010c0c10072286c24c844504de179c017803b12d210f413a827904ce21c442883ed0b56087443e86050092008411c81ff107e27f42bc8783140e0f3c50140218182031c3b58153016e097c2af8095003e00844c14049818a03043cc81d903ca20fc0e7887a805f00e406080c704de113c2228279005e179c50d80490a0a017443888510ed616ac43e83f100f200fc414405d84f2113c060844504de00bc2f38039143601247128505087a099c2e98a1300ce212c2d1805d10a5019e21e80c104ce16a42d2887300bb181426a86268093213443685a910ed00be01d80c10072099c017803d00ba0fc442f84e500921a3a02ec03d005e0304033882100ba2092033c03d005e00ec01c80c1018609bc22280c500ce128c03880790f2a21dc03785e880f3030422782791c4a136c045886280e3128c2ff80c112d2112c13a80c7016e09bc06285d107ea089c2e6851b0a1a166c509807109b621143c8876310c208ec0a581e50a4a097c02d882e80e3089c1fa8275018e030405b826f018a1e54426876710ea08ec0a581e50a4a097c41a805b8abe016a033c03d005e00ec01c843d04ce1824024c513009217440304049941e125c06080c7089e09e428287670bd6133437e86f5097600844bd403d84de1114033402f807600e41378445007a019c06380c1089e09e402485051c4a0fc44cb80710ed600bc414407184de11142394049818e03043b388770b6e012401f88248093111413780c110ee17a4063876710da03143ca85eb018604cc0248a0f00df01b429a883500b2011c4df4049892e133c37e86f5097600841678ac0807b00e401e8a0f14060bf44cb403d8ba217242d08039089609d42ff84a30b9a146c286859b132e030401c8a13007625a40638049007a1d84426802f07e2207a024c0c701821d9443683f1117100f611383f504ea030405b826f018a102401e8049062201c41f8878d104e0eb429286d700de2072038c22707ea09d406080b704de03143ca8875075a149436b883500df37d402dc1a9008a024a024c0c701821d741f88766807b089c13a80c7018209bc11d802f0ed214943af81a9008a1cbc32c868b040d00ee01c80c10186031c22782790f561edc3a8803b0f721414712808b0f7a16a450d85c907e2136c024403b8182030c3db87ab007210f4133803b007a1ef42d48a1b0b92012e20a8608807b00e401d8a0f09e6053c505403b8186030401c803b007a1ef2024c7a50f6200fe0178996807b111413785e7094617a406180c1018a1e1c03685350f4e1ecc02c804b137d00ee27880c101861edc3d58039089609d42e885a9096a286c3d185c90bfe128c2e68a1708ae146c286859b14261eec29285850f4e282c380848c8073112c13a80c7018202dc061826f088a031401c8049007601fc03e87870ea200fc3dc861302a60c6402d8071098600f40c4808f047e179c2fd87bd0e8a1d243a083eb043e390438286990bbe13ec1d6852108d6167c3dd403d80e2130c02d80c3009200ec03f80c7018201f43a8803f0f720c6430980b704de1114046803d11961c2431683eb07ce1ef43d985e70bd216dc29a403d809200ec03f807d011a01c402d80c3018e03043a8803f0f720c640a98613018a1e1c01c844b04ea02dc137844504f211ac01e85590bfe179c3de83eb043e12d436b86d90c5a02d472087210bbe14842cf87bb03ca11bc0ef825f0f421e9c11c80d30e021ea40e4810e807b11ac04680c3018e03043a883190c2603143c3844b087a09d4137844504ce18142ce84a30f76079423687ad00de00f41f583e70f7a01e43d9403d811a030c06380c10ea20c640a98613016e1b6c3158001007901be06180c1018a1e1c05b844f088a01bc32586d907d20f9c3d7812b0f6501c603880c3009200ec03f80c100fa111413785e90f7a00fc3dc844f09660bbc3d7408d81860304062878707420eb43da82050f7501c602d80c3009200ec03f80c7018201f43a8803f0f720c640a98613018a1e1c01c80b70a4201c43de83eb043e177c39e862d074e0e841d687b30f6a1eec2a182050f4e06240ee843080e309bc22285e70a1a01c42a38e0a80e3111413785e700b6030c024803b00fe030403e803f0f72019c06180c10f4e111413785e70a1a031c3a88319018a1e1c21e80b704ce18242db855908b614d429d87b300b21eec1f3804b024e13cc4e1405b809200ec03f80c3018201f421e8267080e102c1e583c908121ed40c487b10146030c024803b00fa01fc060826f088a016c10f82190f7a1e9c2f4806d8a8e113202dc03b009201fc03e80c10186102c0c484090f6213943d2823b098603143c384070f6a08143dd81e5018e1d4401f87b90632054c01c80b71be611b43d682a30156134452e80ef001628d201fc049007601f403f80c10186113c13c8505007e102c204818909b61ec201fc049007601fc03e805b007e0304061844f04f21414712808b0f7a087c1f5860f08d6) (q (ReplayFast.packedGroup 6 0x97e2ff857c84b70f4416b425984b2033a01cc183066a00e435f8da91afa034425c828a84b303c4750816a84af0f44124c3371d061afa123c1c902ed091624d8e2f1431090e0a58b3a848307dc2cf423f800e2bba11ec2bf054d08ee1c382a8847315ec446857e844f0b74168421d842a022a10bc21d042d088e0038b0c84430fdc13f421f8d4e085a10ec37914f1086e24d8a528433001c584421793ce0a22103c183042d08165a88201800e2c4a0ffce4705ad07660f281d903fb0a2c35386a30c4a1bcc49e80d083b312c425680d103b214c20f2cdad0dde187437986250a6212e406841e186860f0c6cf41df80122c4a0eec4b1095a034474a81d98de619b20e7c49909362e620dec3cf0942373a0d4c20307a637120d3c18302a506260048b0a82a7080c1e98dd282a3001c588414f800e2c520a6cafb06a22e7a0a5c009161104de1a4834b160104ae07e8538822b125c08a4127893a0a12036c06d1cd903d624b80f48237126c6d940bd817a151207cc0fd112503de232865a81d3119c3f940678636019a072c50f1cb103562518e0c81a7126c2b040bf827603e205bc4650f3902d6231836f052d02ce28e8344815f129448e40ad83d601da055c41b067502a628985f0814f14442ad40a582861982051c51d1d3d027e1de84d8812b07e422840938766152a048c1f90991023e28e817a811b119c14a408b8a3a05e203ec1f500ed01e6190804280e308d4037c4010bcd019e2208447063a0a54149846306e901761f2843507c5016e2888552807b0ea4236858c8073060c3118334806f17643718530805f1274772402b818e030442e877f005622d2016c515071a0d12010c5ed0ad1007e0108037018600e44a9826f088a25ec017801f0fee1f8c01685a10b52179c3fd402f807200dc06389530ee61ddc01680c704de11142d085a90bce1dea016c03912f604a44fb802f04de11140334021805e00e4501849b12a600844bd803d143601842e884c10df218cc6c482d5004600b44cb403d807200f44fb805d006e00bc4a9843d04de111413385a10bce01bc02d8607094a01c202dc05b124216ac49740718072254c01e89f71406126c4c1802f0072174c4a18a1280df168421e826711d6225443f805b01aa37f430340679436129c03088650bd1017607880c7018a005201ec037005e00e44a9826f088a032401e85e91426018450d85d312aa227a01ec0c9006e00bc01c8953007a018450d89551136227c2d4889480b723b42d185a511cd012e22e8591091501260a180ea807b00e4501849b12a6031c1378445018a17442f384c10df21bec3528625007a27fc14380cd055a03c400e403d894e0baa01bc44f088a0bba017c03912a6280c13a826f089e111413c8267005e144c28585150bce286c5098a070ba60f3c024402f88b2030c01c8a030936254c010844b04ea09bc227844504f2099c50b802f0b42205c286851b0a3216d42cd8a0705de012c01b803d12420fb43fd40379426176c01b404b881a104c01fc27d05ad00de50985dd093600fc01b897a807f09d406380c304de1d543b98779047a1494103876f00b61a3201bc03711d2009c056403793fa284c4b48275016e09bc2c385850a4a282c01b8dbf117e27e444281a6806f08f401b403d9426254c4b480c7016e030c227844512f60bbc47587fb12561dec11e821d0b0e00de01b868d040d00be01c8953087a09bc227844504ce179c50d8605005e284c2e9803d05de24ba01ec0390ba6254c2278445007a16ac17788ea807b00e42e98953089e1114024402f887a099c30280391436111413785e7142e280c13a82790a1e144450389fd079e00f4017803912a6113c222803f0b4a01261778920807f130c01c8a030936031c3ba8dbf0bfa27e40a5814304e100f601c8953089e11141778922805f116401c8a030936254c21e827504de113c222827904ce1414507803f0c12205c2f38a1b005e284c287803c805f030c01c8a170bda254c0108969089609d406385210ba600bc2cd880f12c2256c3c289030436007c4b184f50b0e1b7a01fc279093609d413782670a26145450d803d940e00ee1e78d84805f126448940218072008401e802f12a616dc222826f0bd200ec432897b025227da01dc039005e280c24d85d1130500be01e8021087a099c025803b007e087401e85eb004200bc060803912d2112c13a80b7018a130c2ff84a3142e173422b851b0a3214342cd8a130092282c2c284f909ee21bc3cb887b07da12a437387150aca3b8c11c81d9080e0e8434d40499426087427880c701820314235848d09160174024886f0f2e20dc3b483ed008e232c32f809280bb11ac4fe827504de05f438081a9034e011407f89f900ba06dc2558da480bb031c060881b0eb601744654049818e0304062804910e21dac3cc88391196011c02ec7090abe1cba024c44b0182111425985250a4620b47078830807f008401f80c1007209bc2228a03009217a4033805d1085019e25182dd05d627fa02ec4a3089e111417582e880930304017844f088a214425982ef108500fe01e8021005e00e421e8267141e18242798a0b094e144c1378445012100f601e80218072030421e82671436008401f8607009216a42d28872809311d4425403f818200e450d80210ba6284c01784b3087a113c2228267007e) (ReplayFast.packedGroup 6 0x336a34dc2030cb119fe285891485430dec141c49f05f2114c53c86a905420a0c6ce457f800a2c2a2b3c67f0acd0b46077857d0afe108c16846978372008234acbad093e2e62349c00718b11a4628585910a991a3e16f8d848d1b364c32c468b96c2000461746898372246233dcb3b0002302a14ec5d914f235f414e4679800e33d233bc009196919d61e98d468ce712846d646518bda16b20e3c6510942330a053c1c7014d197e24f865e8ce303ac4708018859b0b3435f466d89421bba335c3510a5d198e25082e4874f0dfc1a483a71c5519860008b5c881706e41bf81a880c7018c2054021893a008201cc3490071197e1e888dc8cb71a14263465982de018c0424651893e127465c43cb86920f2a327c18304b10e163678384834f0d240d342e5879e0b94764464d89420f3c338427787a609da325c349116211da31dc3d11a0118e631c84a1093a317a31ccc65093e31ea2a9c25d0aa507f60fe80cc80230d2c00846378846181a31ac00718f518be24b8d60896f12dc62f462d893618b22d4c5a91a0518b635386bb0e2d0896112840c84b30964377462b880e2ab2311c0031741187e1c68c6c8c2f000c58f405980b226f2309c00116b5087e5ae8001185500e60c1803904b20de410f404b8b22012c24881651c99003e24b800e8c23000460940219b5a1c64010460d8002305225cc349097117f60978a3a8bf70dfc1d38e9a82ab18640aa400f89e6003a2fcc50b0be517de6c484f08be716442a945f180062c4a2efc49918c9177663085db8a1637f22ebc5910af5175628d8df88b8b0f5416b45b7858a1c1a038c55300e2153a2dac4a71c710ef628d8e0a82ab1a7c52d80fd14aa03b406f815504a20ef2006c8df001916ae253886488e311c4633424f849e18222d4c003173907ce2aa854d03e614da2d2cb53000230822d1c003029d168663d80011759163e1018dbe8b1b000c59444b1896211942308d508b17061466c458980062e022c3c003161915c60018c1e89bb126c16e84dc8adf0e34154456b84061ae2203c2e70252101a2b2c49718bd04d609a8114813f0aa404f857e85631ab41584561812611a22afc1fb1b31156e0008b828a970b9c54f4549936e390a1f6c2df07d90b3607882cc8a8b0d446db4543893e1bba241c49b0905150622e809288e704a46bc847301a114fe04487f88a7b126c72a447180022e72143c18108e1034e16e86a51b12034c143453980022c8a29ac001166514a60c0849708e114961fd83dc80d301a40b5452380ca104e209816e8a0b127c27cc2fd1b1913de1c784f5860a0aaa278c49f08a50c7609d831c89c7001c5a844598252116218ec14106391166173808908b20a2a270c5470b8d0fa66be82870dea36a41f44093812637ba26fc0011649137612d89f10d620ab472944b986fe06e438d89ec8713001c25c42c387120b0a26cc0a109b1136e2c2837f0ab9136670d833689ab000459744cf80022cda264c00719e1131e36486a7079513160038cc6897f000459e44b980022d4225bc001172512d624b82e702523aba259cd4308ba34fa258ccd708ba3362256c001165511e624d84788957106c1ee44a982ce059400c447985ba11e2249c1ed0b3d123e67c845d19f9123622b84551cdd122624d829e88e31bbc6d2862508e112165ac84631699120e24b8cfa853f0f442298d8d1ba20a7c3874481800e33f223cc3d1114211de1a480ca87db0fb46db44758012307a239c6330cdd11c66b7840c88df2fac22e8be888b318d40124451825238ea226c5ff0b9d11060b180788757126430f83aa8867005439a801a88630584712442f8142102a216c14314b510ae5a0846716ed10a62ff81430aed10660d885f4882f03c40244415800a2c1a209c0850cae1a0a0ecc35103b110460008c42881b0604067440b840624da204c1c301dd07761a4818303b900e61a4803884ef0d2413b440788a635dc2ec86a50de236a41f4828687eb018c6e241fd83fa12fa1f9c10501d50b261b482c887e31a1439942c985920a4a03ec07d00310fb6452828a877f0efc00a43eb82b206b21f4c951097d07660c381d8855f0abc6d48d7d0dba033447f84b708ed0f9e0048b0e87cb002c58843bf80ee0efc00c4393886a10fc1c943e3883a3ac20adc38d1bdd034e4db80d28127384408380eb01da024c0ad43cd8d4a37441e5ce7d05110f265ca8349171d0f1e0f9859e877b237c0d64083810e020a1d6c6f30a6100de2e98499006d07fe1e881fe8757174c2d8425f878623520fec6f10cd5079622b825e83bb07940ee81fc874f370c19a43a5858a27c212ac2550af905360778a5701d504de09b814c87430afc00b424d849609321bac45706e90e6e2c2855c85870b0c15443838c4a04cc4e480ce86eb0e1c1db834086e3077c5c04353892e0b74727424d849a03ba19fc455028e03bc12984ee863b0c740d6433b8bfe171218ec1c3020a03b218cc00916190c5e2c28b8a86030d0418083448623041c0764307818a030c028415b8546056c183428f851e2c040c08b6a860f0a8c249831f09be1412180c3f706ed0b061c382c105510bce0678225844a19b2168c2550c0d056e0ad8492859f0cfc03b42b38bd615f212cc6250d0a0962147c183030e2bca146c18304b10a161bc8dee84fb002458a42778c2e0a22138c0091635))))) (q (q (q (ReplayFast.packedGroup 6 0x11143488377008e264c06085f3004e19d430d40598d22275c06180c5068e0d4402c46919326031406380970cff00144ec4047818e030c06287710eae011c3a746798c3617ca33ac1871061194e0c182f28c97126c39646478a3608540bd4641842a023a31dcda91de518a61a3860a8c0b12946cd4459869611622fdc4a7023a050c738422583020892019c2b91c3100ae06380c1006600aa2f9c00300022732189c513062516de1b4836b04fd0436230810c8b5f145c0bb45ab8a223a122c8c0fb01d90e5621083948afb0b5c35a864080b70664232805a8ac30eec03b453987861b3229bc1c90a4510062f285e907ae100420445258b3a14dc1dc83408a4703b40ab80ee89db04fc075816509d9137611684cf8bca223c0e085e6899313a4182860487eb18243df842301650f1e0f883a487770ed41dd83408767145c2be83f507660f1a263c20b0ac513162628cad0cea34f2262c4b91a9e0f5465744b987a20f3c65b41cd839a38840ea43eb84a20faa258c24b03a9101623380dc865b10142f4408187a202020b3c32d02cd100e096810901b903de288819901ed07061af8334831b0d343148db6813b07040c6817680a3014402a8403013912462888178891f24c419b4481965a2e3c1ea8ba080ff051403f447788ee12041e883d31a6d120669d83d51a5911de6558ca5079e328a21ac4a50cca13a2214c427191e32141e78c82884f337c1ea83d319b9106667382e71599102e2058d09192a0f5467b440b88160f4c1e78c92881718ec64b44098a3a0d0a1fac517039216021f8c08f129a022a1e4cc8d0bda32221d3c3a719d233ac1a68bce874f0e9c5ea8bd2874f0d441a58d04874b14740bb439f880a02721c9c5171bf9059e0b380428677083c10a860481ef03dc0bc43358a1e0d0a189c4a30675095e12b8296859b0b7c16b4289879e12842d64277893636b2131c70f1bfe096a12bc299073e0d0a124c41d04fd091e07882f2847310841854217852e0a541d786c48097117402540f984e603e20eec515048d05fe24d8e6a82a7001c29c405d8012017203fc13d0359017603f84dd00b902f60a185f501d607a40e88253094a15da034c5250b8d01960b2850880bb000405e805d02fe01a40a98169172e12e45ca85ab167a019425381430bea03ac131857682ff00045cb840b1731017600080bd00ba129c7068069065e068c5c98497124e35f40bf8b3d08ca0f2410b417f82fe02f402e8069034601960328b928347129c2144065892e101c54e405d80020172031c4d10aed01765cc832f00ba018c1bc82a9055a09dc5ca89a904060f4c0bf80bd00d2018c1bc82ab055224fc0328143083217d420480eb068e0d2c0e5810100262be40d681a100a901965c9830b065213cc213806510d905fe034815380022e4205ec4dd071101fe000821b1701019603283f480c7018c0d44069801201a2035c541017901a6035807f00d20cbc0a9806b012601fa0a9c45d017b38446f782c5020e108424883b3072901fe035807f000202f41bf81b9035211741348b8c817b00045c483a7110a2cea03fc06900022e2a035c06b00d21174134815306fe06e40d4839280d707740d1834902d201a40e9846b065e054c1bf81b90bf61b9419a88830d821afc36486471afa1a14144816b062605fc15682a9054e02f4210806b072a01fc21f83af07ba236a0a9c0070c2503fe23085b680d308e40a9851301fe11741e8849b1b0e092435b83471b26372c2f9870f02fa01a211cc0ff09ba03fc23c80011711077600381a780022d3a0d1c00700022d620a9c1dd0ce2077407f81a707a20b3412b845d0a16054c1a3834b0be608e40038bd70346332a166c64b055a001c00089f109422d720d3c1a704ae1174285859102a60d1c2f9817d1bde0b141bc8491059a1c3a0a9c45d02a60e4a0d3c1a70727001c33042578d3e12841d241dd81fe077412b83d108d60fc425883930a1610d41a3834b0be608e466d81a317cd08e62508238886b054c34e43f187a211dc36186c90ca61a1434d869c84af0f4412b84c908ee1b0c36480070ca61a1434d8cf48473117410183f083bb03fc1e881dd08f20e4c22e823887273564101810701da06c429181a883bb0774264825788ba0f4412b8347000e33d410184a107e1095e0a9867884731644285832f0bb6095c1a385f30d2208cc2f38435072608e20eec1a70cf103fe14080ff03ba120406b8461091d120624080d708c21312086c10d01bd120614080c90902035c247c45d0ac1012e70882c50095120623580d709020d2426386850002081c5a84481800e123a0eec46b0902118425981dd19a9120606b80fe8567001c26740ff81fe00045cc40ff850203fc230845d0d46158424040ff84060f4c07f850b0d52054e2c8850b04060f4c46281530d861b240be8ded0d0a19fc0b785d103620acc2d746a9868e0fc426cc49508b503fe07f867109b1106610188c50d921a1420c816e89b313641a48cfd036a0a140d444d98406231426c86c90d0a05bc0da8b5089031aa41a4848081ff080c6a186a3069223140a986c902fa1a140b78e27036a03fc67646a98406231426c86c90d0a05bc0da8b37034e2d62351ccd5034e350a26cc20307a6136234fc0071a1919c670882c5020e19c21f8c50b0be61a440be85d102da0fc42d8469d910a) (q (ReplayFast.packedGroup 6 0x4544db80f48a93249c6d286dd036203bc076813301e2152408a45678b0a0dfc0dc85671c550cb611b832c86530ca444e82a68d8b000462942478362091a361c49b04b11b060008c3e8ca70f442824651800e3102034c45708aa01a2247c1b701e6194a026c48f009915560008b4c84a3126c50241ff85b607fa034c4f70bfe01a419941938002311209dc457020e0c444c68251027610cc03981d10186064c4a5454f8a9e15541dc825c8c2b161476689ec845308a40bd45f985da0bbc71283ff1c4516be0bc822b0b5d0ebe6ee82bb00ce0ebc153419d833a2032171c49b05c500ee250803a807b0c5401e43b383920eca0aec15d1c65175e24e8650852b0aec14a44f586de13d2113c49b044d0e4625083908a17142c2eb4435827610d22dec45d0bf110f611685bc87f30fe430a4423800230621d4c421084613ba021c043002d092618f84ee82c7368c0c1843d0cf900f61d4803c808703141da804302c6092234cc58b1a2a1bac66646778cee30021e0c3c1176d0f6e1ed869919e60df4683469986fe0e04677458b8b1606040c18be48b17162c5e641ad835a395a1c2c3850d311a8e1908018849f108c12745e58b9a107c2e34599800231aa1f0c00718a107760ee81c90d45072e20d8399087e0f820e1c1cb0386030a0c7c18f032a030a29dc2e112350f2e3528dd1079514ce24b892709e622ea084c10901b5141e28d821502f10c1e23183068a07140c5e08c49069631a2281c503177e0d446214503869a0d245dc444996ce000461a43c18302061c61c41f9878207e42ce42f783060bda21ec6e30a590f8e0038b0e81ab10f4136827301aa167c21f85e881ab11241f1853b01aa140a21ec44907c610f406a850688930f8c224850b0a65112622485339c4a09b42f244498a7637f428143e38d820f8c2ce8599087e14cc22d8e250a0609b422446c18a7610f413985988b7b16f444746a18d421ad446646bd8c8a1c4a35cc6a307490cd61b183348d6716ac12e805a8d47023c114c229049a148c35146ad8326131a1a2c34506861aae1c5835d01891aa6480852e8d1b1adc32a868c8d47237c061469f830224ca1cac2a9072a0a9a1e2c325042d02ee28c833c8173118c1b18296810302ec05c808084ff128413f4305860a0f1214acddd052a0a9a34ec4a105f609fa34dc19b1211003622b80ed01be03ac00680dc8d230f5446a467f88360f820a3c1470aee094c07746798a3237e233ac0011881199e17e8114882b002420a465d80022dc22c8c1bf0b21166e083859a8c5b127c32e461b871a0fde1a28341055624fc20e83f7076e031230cc515071a0c0230ac41d063603121d7c421042d0b1e22f8def1c46170470883af07fe108416380c48adf0ae42b7422b8496038406f81e9045517ce23381548b6f0ee4054406780ce385a2cdc0eb0596188400c832710b50a56210829489eb144423185550922015c116839e89c3161475c417385fa127c16f82d482e305c40b98e70852b0a5414b831b04dd11b615382a9063603a2227c5d31d251136631838d189d014e759805280c7050c03185f48183115c06083448897115c22a817109c105960b281e9018511162ff84a309d107de22f8dc7124a07dc6d58de6803f007c2d542b18a1e0d9c1a0403d88da0ac401e443d88f6389221dc3c103f2166a0fec49f02520b8427981fc880b03ac0768899080a0036128800c85830af416080c5071613d21f5c4551b5d0fa6685818319c90f8e1398e2487bf3184606818318610f6e60e8c2906f630821e2c30301890dde1c580c486e72f240c08c9e867b0d9412b41058202041406143338a26128c22642c786360b1c14a431d88420a5418d8216861b0d041f18344860f143c1b1825685d30b1400c427f879e363213cc2fb0055095e12b834081ef05ec0bb824d0452030a00fc01f01ed095e00f8256801b007c0064275803e0faa03fc01f00fd085e00f821684df007c2db4267803e0c72124c01f119d03a600f80e88457007c1154221803e10ea0d6c01f0789069600f833c818f007c19940c5803e09fa061c01f0359030600f82ab083a24fc1a08375044100fe25083cf007d025e00f83f706e60e3449f82490555013e24f8a42804f14546fe401f804e013c00f80011349009e01380c7018a025a03dc2f9128d01661c68ddc804f009c00f8001018a031c00a80f1000e267430c899b001226944d48973025239cc316404f8012007a023c6670d6100ae250830c804f007c00089a0803f277400f82e112ed007e4ee89930cfe009c4f582750182030c137844f088a00ac1e18047003e27cc10a89d3138a0f444f086cd137a013c2328463138e069417481810faa01ec416404f804e09a44f5402b8936009c4f582d70d661ac435b86ff1b26013c134802a809f126c01389eb04ea09bc13c826708ba119423189e5138e275c1f4812912ed00ae4f98993004e27ac21e844f04ce013c4f4830b0c0e00ac17e805913dd00ae21e84450a16116c155838d07b6007c08f802a80b3031c06085ed0f021d0a027c02713d610f413a844504ce12941ef89ef08b6144428789d303a20f6c2fa801f1b622732023c3d51389009e4c980470c2a19fc013834702fa031c062809713ae005400b80f1055a013c33c4047804e148413a826f035e18642f94027860e26f402c85210896) (ReplayFast.packedGroup 6 0x109439ec4150e391cee0e4864680cb018c25280490bea050c154806502ca13a2031c4a500c51cde3278d7089bf137c5f946db838a06fc0a180490db604fa39ac3d71cc91cce18284ec83db066c1b381ec848f012412385f489ab13545fd40c7818e04821c1c2f907051cbe59a80011801170e28785c28e5b00045fe471b86420c2a2fdc14313190cee45184a70a3210043208e1502e21c6c2fd833b009105c62538401043a05c432041538e42054c5f847298616376c0f1472785f209fa392ccb70012300a390c00700062c1a38fc93f11551c76594800117ed1c6e2008dd88e33364414c433d88c60dbc19e4717837a0d1c71140b5859602d2389c365049d1b7e28e83650dbe37c233fc1b10a4507ce1b180e5066a07cc33f431d9bba0aec18e82a68e1f32640028b24830b0614110434d894e146c1a644ad895a0392384c4a10e111c2e16f89c08e130dec764470789423952378c4090dbf072c30546dd85be18720fdc1fb0d77048c09046af85be23fa324c4691145174616f8d851d4618722c6c00b0b1916c645182150daa0fc22c0c53d012515d609e86f688db03dc700408d88da02322b3c6df075d157e23183ae82b338540ac452d8dbe1c4212ac1c30186095407744f58a2e072411440eb81d603b409981b1005e280401044db81e203ac0768133036221e210bc2bb0552019c1c7821689b3065c11544ad871a0e2c1c3846306c607cc0c280c4892711940aa43a594b2030a1c1c49d005e0e0c377422b874a08ac04541eb874a022c12581d503d207ac00d44438b0a174c0c1852c884b145430d4093895a2fe2025c04b01250f1e6408005164107061eb81c0847b0314182823c876f0edc590411b85fa046a1dbc00117dd01f603e8016801f2b44566800f15ad0eae17c8ed2873f0f3c1ea8c9a866f10942ba432388ee0ebc262431b8182228a148c57b09261602139c237073d01be116806e834b118c1b180e5034a0a42117c22f035e09cc09842b78a3a0fda152c2b7076e0a4a0d6c6ab035a0c3415242b597ce174c5f241f388c6143c0f983fb0669093e15d81e31c3a0a4c35784570885061615a81850521078e15a8293030b0c6c70b40b99cde093c72e40838106015a047c2b90171013e05683c700ed003e24d804f001e2b3c0478ac915aa136c558408f809e003c5678ad5011e2b6425083cf08a6078c6e88aa9032e226407884e1055a19241a38736811f013c0078acf08ce136427a837f1561013e56a832315b206141d5808f159e13642298dd10baa2b4c55e83d1009e375c19b44f588a637443878abc89b3146c26c43ab830a0c8c56c8ac515aa2b24558856711462b3a0c2c32315b22b1456a845508ae126c3778685069a0614564434d842a05ec0bc8989036213d2191cac515aa16142508d770bb237b4371832308ae174c74982f702fa2b240bc808f03f62b3c1e785b086472b5425084531ba20c8c564808f159e0f3c19b8347067b0a6416d803a86472b543368685158a06167158ab0801f2b540478ac908ce078456c84a1001e03c427082ad0c920d1c1b286a9030a2aa2007c00f01bd078623388a2811f14740478467067a095c554834703c20d32047c32315b212846d687190a5e0d1c204860b07860de44f681b1011e07ec1d5452f8bb21b8c2c289d486472b14191834706ca2aa40c3834d89361aa2191c60b06f2126c4ca81b10c8107860be8187074a022c1158ac4801f05f4566849b1aee176437886dd0dc63a4c29785d10ba60d1c56c81e11596192449482ad06460b6c007893515a6128c35d8aa9069a2b3c28c84090b9a157c56446bb82fa0784565849b0bb21b8c297834712520b6c6bb8e930ba62b6435a80bb159e096c55e41e1893617643718e930ba62b64297834705ba24b4567851903c11a9e35d86a68e0b0aec05a470197ea000459345758aea1ff229ac53517fd16f60008c0e890f2d940008c3280cb121c032459580062dd2260c4e11cf62652258c2dd0981016e288819900b616ac0bc85bd0b2a12c237fc19b0921112e22a851b0896023a36ac4550a360844047808b04a6112e225898888fb11f436a46fd999e320c66e805d181918be24d84990c5d17862f084688d0f115c34346e584121b9237dc13102411b961178120821304b408446db88ae1154314c2090dc9172610480c28aaf0de431444f58bd6148a21ec0f1002a03aa0f6c457068611740bc843d03d905660c78556802b006c00a81590e69131e001800b1535082e130826d04161b6c2e484a307e910062008233098d13460cd84f489930dec485439186f200820b2c4d1072104fe22a80c309da04fc0758165099115ce0e485f48723205415542fb85f60e421e5c3cb08a514961c680c087fb026c1fe81c083db14741a083a50aa207b42b985248d4f1a9c0bf4229845205da37cc6d917051bde08280ea83e3115c0f581f102ed1bae2328e368677115c22a81c906761b9609080c702f119963328e248dbf072407b45238b0a3b1a07bc52308ae03dc46f8176875f0a541d74557898e155c0df80c28db7146c0bd85cd02f208cc0f380c284770adc11d411581da03bc078813302291b660008c508d9707d436546d78da6338a211c42316951b4e00385f083eb07d4444453b825214ea368cb630d9f000461846c98d92349c1ea8d168d930f441e98d20822b))) (q (ReplayFast.packedGroup 6 0x130c338802b0002301460d84a50b860492174c2e30ce200ac1748b4b16ba2d5c10183d512fa056c5ad42e980020ba461242e385c60b6428e84250d720d3c1c0c4a50db6116a1a7c6b903620adc212837906ba0c540008ba700422e8a18acc6f004231ca171c2c7070104964e78c2b139630a461384a107aa0b742e982e305ae36041d186b10d6e0d3c37a8731096212ec2d68125062a13ec2f7870c870319c4015821f07aa23541b1c55518350d7663a800117510c5e59b82f180023012174cb0b0236306a16cc72b184506962e5838b116e0bc4185831f034a07da14ac51b052904d617e8134858b126c1184265806a1b1a120c49f046108fe1e882318482373a111ca050055080623485d483ff002c2c441b3858e0f820d7c49f0ba1059e71181ff0c4105461e1899881772e6c05d8afc806b00d401541499c3a2de2073cb61063a2d7a01ec2fd11e500d60058003006a146401e80e7029205440b3861b000e2c3458b8b1d091e2c6a0b3c003006a080436687050786001c46a8b0e8293039c01a83c9000614640a882c51c2237bc21982f507160e1c1c680c506420c7c17480f1040216d41f580b90786052424d82d882931ac46d48007019e2c340c18b1a821f2c5c58e89951635039e01a800301c6132c0a8403d800600d428c80e30da60fc408780e702a200b415d81d304460c1c0d5828f049e0d741ab809b0b2e01f40b3823f070202243e987cf0fba1f6c0db81b30079039e0c2845f1c462d8457b867906c606045c38b89093e36942ec80e70c75043e1f88003006a038c18384d5094e087432382651536079c0d78af7170a2e24044826104da1b941198231120e03cc04b810f029217fc0fc83170f8513560c2815087e3000c1f18003006a1464369849b0ba20e02132c647043a079c10a8519005a0fc42b08265012d132e2d881ad8a4a228a0c2c5191b36117c2b782b9094606141b1835703ee06b42808e4d0b9512e628c838d0c3216dc1a04249894617fc124844489530f0c2828c4680b30f0c282402d80b200b2225c37907ed10ce28c8432838f0d940e344339bf20dd428c844b1bf1025e0878432805b00b41c682c3012e0d02225c0c108530e2c11e44158896022a1e4c5190e690f1e18f8308876f17fc28984a306660ece2e383fb0bd1096e2548508806b002c01a418d82fa020a01ac18d006a000c5c18b8f153e0aec1638b9b01e6247c33782a71b120bd43254035831a000c0a880070da62a54094849b05c2096c35886311b52008c0668035053b03c40ed4295931205e20ffc34703fd085e14a8216831b063414e438380fe04821c0c00715290636369821b0b4501b60c3818c80c3129c4d5806d00c10d2e1a5834917d501360c0804c86e7002c1f0434d85d6162a198cb1b0c4e2c72041c3470662020a168c0f3123d0a7600183e284f304a4770426780060542120c3470e31078e35d80cc838f078c110402b80561cf207bc517039203dc07780ed0e220b440a08267023e132c0ba82410766054e21b860680571c741a6829d02a600ac05ec0631bb900ae1a6827902a60a7405e85670e3a024c0e3837307020c7415d8ddd08c613c426a82a706f2060c39782f5005615246614381869a09e41db809286e732745928ca1073e141213cc73f017b0d340a9809307021c741b983c704f205a405e8382878f0d341b9871d053a14d40a943b788522c842828c8886e71c741c0834d053a054c1b983c70cee05a405e8093038e07cc6d68d93082a0eda1b9c71d07020d3414e81530126023c1e48065038e12e436183728973023c04981c706e636b41438d930e2638ac5da43c9991e32346438c8b09421b9c376871517de06e430a852301e201241e44383838e0e0a1dbcbf71c5632ca1c0c3b70e1e0edc1a68093070212e413cccb5198a300465f8279166912e61c184a10e490e0e20a8bf7097232ba1c0c153069a0edc378834701260a7428e849b0e3a1b7c0f986b9036207141c086291ae20e0c33b46298286129402486290ded0e066468c8117de321c645838113290ede38e834d053a054c04983b719422c943968065073e141464e472d84760aec6ee8713054e0e2c03e80650e350ede0a9829d069a0edc29ac06509bf0aec6ee82a7072a108417882a4876f054c00d829c869b0a740a9834d0126137c1db84a70a26366c39d870f05d6068c24d864f09e10d3626f83b7053a054c049849b01260d3425382eb0e6d0d3638784a71c0e126c1a644df876e0a740a9809309be159c28984a71b36068c24d82eb09aa14d427881830e86152439647438a922cc2278cb33198213c417e8d890c962b0a397ccbb0e8632f229acb25193a13c417e8d890c962afa26fc153053a0edc049849b094e0bac16384df0c9e14d21b9c1690e260dca26fc4df069b129c175853509aa0d343974743830615223a0c37d1d91159e0ee85668e3b0a742cd8152897312e446e438387061c740c380090d5232c238ecbc517962f1c1c0802087072fdc5da8bfd1806061c1c1470186fe3b2a047c08f09590dce1b982588d87060c12c8c8c815b060c361401b8d7208ec38982bb015a0a9c00b84410035160673a86ab044109e61be82788507127c141429d882a1602141c2f905060a741988d8c8bf7083437b45818e3a1604380427f85fa09fa025c5fb00951a8635088fe8e7f) (q (ReplayFast.packedGroup 6 0xca4013810f095a024421280c1056e147411481b106f200ac1fe82ed0002066c5be8bab16062a940f6c4f305ba14fa0cdc2ed033607b40108aa709e60b8429f41ed8a7a2de20cdcb0500422bfa087c10f012202ec15b838b084a0cea087c0bb0122147411481bf038a043c0a4c0bf01860644104808a821f04fc31780bb0122147411481b1056e0de42128125004e00ac0a4810f033631fc63c81e187aa14120cdc99518ee008463e4149804e02ec048851d045206c415b8379084a000429e8148827f024405d82b7070e14741148125033604fc0cac15903821cca09fc4250a3a08a415b838704ba06fc0e28165027e09b40ca8509011608b42a7855108aa0d7c1ae413f884a133c061813f0a9a13b41af8304833702ec048851d045206fc0e28125033617541108469035b28cc1d2419b812202ec0c9c51d045210941c0414980362df44ca8b7a822f15d406140bb8122132c05d40c186ce0ac41c3851d03da1a6c0cd85528177024428e821f07ee128405d80c100560f5408b8a9705c222ca08bc0010a0a306c6128e7503de093a05dc0910a3a02ea060c25f00020c9205dc0bb0002174455840bb8ba22a5a056c1830d51024605681ad012202b409280c1029202ec5b3853d16be1014046822101e20ab407a8b688177124c0a4849b017614f40f0831b06f22df4587839b16f502ee0a4849b0a3203241978ba7162e2e940dc8da5022e17646be819316ee10ac05d419389360fdc1bc855d0a4e23c20a4c1930be60524000853d188e296c09986668327128c0a385f5146e01220a4c149050200041ad4149885a064a060c0ad024a08ec1a28149095a030429e8b3916f214ec54c4345829212b4060849b000235dc35a853d188e0bf43258ab28183052433c80c106ea070421442218cf239d406081ef04410bce24f864e847702b4092823b095a0bcc29e8b7685e712b413480c106ea07041c5823d0327064c00083588477049405681498c920c7411d80c10b020d82056c4250159039e2928154815b024409280ad06ee05245b780e7095a1c1c5af40e782922db45b784a116d61b9c376871505e614f45b48b5f1cea08ec14d80e71bba0aec22b82a703de0d141fc829285e735dc4bf85850bda049c26d837913ce3a5a0a4c2f3092605245d88bb3163e073c0dc839b098236941bc80f102fa030406f414982922ebc25080650ba62eac2ec84f30a661bd437184bd05ba3a745be4149894201942ec86e3074606e429e83c10b0a0e6c2e9852306f214ac2f680c1068e05221e0c5f316f50e8e58d8b19022a17b433f42f385e612b41d18b4916fe073c2038aa6874712841d184ad16fa143c2e88aa4874712b433680650d0a0f045848b0f163212d454a42f387462d245d98bb1163e060c0dc864f05e6105c34a43a389420e8c5a3864f175d0e8e25083a30dde1a141e0ce9b040600aa1d1cb090c9e2c6a1bbc0ad012204945d48027174e03f40758065174502b60488125000202b41bb83a30be614f461643a3800230ec61e8c0709421764371853d185a12b43898c390782113a1bbc125186902b604881250a7a02b400083a306ee17cc62643a38be6312a1bbc0650be603f40758c4686af35dc17e84f30bda25fc26640ad80020d5c6268c17095a02b463e4357800212841bb84ad18120a1c6bb8bb90d6a1b341ab84a886ef12846bb86b506ae0d84624864f18110d8611d8ddd05761c4c1c582a70e3601f21adc5f318890d6608d8c6e86af0f1417a8317928e00aa048c317012214f4192c1d316990c5e04880010a7a097e60d81d388ce0c72048c4250a7a0c5c5a6808f04be14f418b8b4d024a2d545ad8b590b0a2d2c59b8b5903062d6c0e98b0b038e06e40d582f3117a03c40488354862f0bc429e83170002023c60d43178a7a108c00081251836309c0c1849b1c7e04a400742bd879210ca12fc425004e126c12f8c05183230ac61484531b5a1bcc0698c1b011e110c613425f8936097c30982bd062e148428782b106ce0de421181b90aba00046d28583090a289a12fc61309360af418b825f0d990c5e21181b90002369459b818115e10af62118661037219b43428001166e365c5ac405b8a3a016c1af835907ee0af41bb412581fe19c42358125062e132c2114317862e11ac09281850a320c941ad84a71c720d5a1adc1850a32129c4518e3906b61494309435b83720d6c0b580010d0a1a9c5a6435b82d2060c1f48ceb02362d62192c46b024a061428c84a31ca219e41ab8325071a17fc25c80a906820d841ad847b06bb0c142734357984e306c0c186a70c4a03440948ab0864b184c23581251ca206e40008b59134e04a454b4315864a17e2171c5170b5d00b628a802c83df0d5c355415d83de057216cc4a10b89027628b809c82db032401a402f884a0192013c027024a0b8c16c844902da0e341ae837907462c5c6378c73062a0bf4508802e874700045d38697174505b615582f502da143c1fb416d80560d741ea8203128e1adc32a8d930cb205b4608818318e1009e09282e305b2009c1c68449078a0bd41d1835c878b17d40b280a4804f03040138064874717d401581b1069f080c391894685b3049416c41a58ade0692174c2b908be0f147334125858e19c41748125169a056c171867116962cdc25285c316b22c2c5ad8e2b01a61a0a092c15b05d2) (ReplayFast.packedGroup 6 0x36b46c6865500620212035c01b00d5023610981430bf5013e29e804e80b703c4051404f84a2006c2088b748083317c01ac4b518b900be67d85ed1a0100b629e8c90804f041c075401d8d1a0b3200dc01b003a2c4c00e801b09c6016c00d801d005e006c00e80350409006e000801d00361094631401b800200740168571003a000400d80270ab20b1c62e8405011a019425680f1055a18e42708c60805b000400e8571003a000400d8027030a31742338405011a19e407882ad01ea317a013c01b01fe000c013801d005a006c00e80e7018900b62128cfe804f006c00e8559004e010404880b9005a339c67c8d01009e2f4424c8cfd06a214ba05cc55900c9024600e8027003601042ea86d501c616440d64027803a009c071805b8036164435c81c50291009e013801d006a33ec60f8ce31a02127473482030125009e2ac802702e2010600e80e3006b156402d801a804f007400d84650002055460f401b806a0b1c00e801b040a006c00e8027005f10945cb40278036007401a84ad172a2e440138b93044200ba013c585003600745898041173203ac24e812701e2009c1bc82b716c501062c2801d00362cf401a81c715f2061c08a849704b21aa40d889410aae2d8a00dc003003a038c020801b006901060488041003a1094062408f8c720a1c5de4041806a0b1c0158559006a007402081f3017200bc6718d0119f2307c67e8203014206e42c28da70826169c0b14041806a088405c4035808202e400e808f006a064c1024035803a023c05c80410a3a034c01a408f811e0302071c001183d023e00e80410172064c047851d01a707741148e15037e034c07182c102060f5c06184010415038e10080d38baa0dd428e8195045103160008c62817302e400e82050172030600e80010ae102e6020801d0536077415b80b9172e000422640b980820adc28e8229115e06c41bc801d01722e4c010808b173102e602082b70a3a08a445781b106f200740008c5f00423194045c8a3042a1052020c01d0da20074045804116a20074369404180560074020808b167a030405c8b9881830074589867906ea14945cb81b90bea050c02483f301e20744112833f15f20f24182408b803a00046068001003a15c4020802b011602e610184a50bea050c0248425036207a4078816f0cfa36a40668123024209340e8408b8002010400e80c1011602e2060c5f5009206c4078822518ca0af45de40a38cde1a0c06681fb02dd0246000801d181901be0038b1e8083024400e86d7012201bc00e80a316a22e645c9849d084a01045cb40a381460244001801d183d02e60018d008147024400e83888123028c00e80908157127414340a3803a01bc368802b0146109400e8c630056007462f8c650c72080c327828712fa318429c8bbc8147109400e800117322e4c5cb849d040639a2048c4bf181901be037801d0116000401a406f8a32007421283f701222c4c5b18b3d172e06e403786cb15f210f41124091803a000462f8c31181a01bc2948bbc80df129c28c83f707160e1c21283c9018a01bc02980ab06ce02e2037c1f5057e0a9c03786a2811f0004045403596a200d459e408b981a00d460f406f8202129c0378141023a216408281390b8e08dc05585e31cda015a037c4a701de074413082130df5016e07e80f914b63aac07640418b1e00aa013c1b9098100760208027003a074c29e8b0e809f147402d85ab033211942a784dd011500b626c851d032e028c0bb824b03aa09ac0f8819700a1007600e802d02da010410c402d884a01040168027161100b6020802d004e2c72016c06f0082013c01680270122147458c8b1f1dbe1a946c4808f02fe2c3a048c0bb0dde189400e80e3162e2c6c07984e1019e0ab40be81ea80df00b428e804f0122010401380c1161d013e027806f095a010400e802b000e2c7c3488b0e80df00b4027851d08ba37f2027c02d0082147400e804f00de2d1c5a28b4916122d0425081bb08962652037c041003a013c03781cf0dde18940138b1b162e03cc48f87131de62a4a037c04f00de00b2060cb1f0942174454a406f8a3a11a46fe404f808200b428e804f003a0f8c020801d0e3a001c3488b1e809f07dc6cd82b909ae0a9a016c04f00de0e34158802c80df01bc020804f003a034c10c801d021e03cc0608625081a001c5778b19163e2c7415881b70721043e00e849b0dce1c540138b19163e2c5c58e85ed036e0a142b440d3809e01040e7801d021e11ac256845301a60f8a087c01d000e2c5c25285c28183150c37784a1175902ee2508694809f0074013804f0176030461a8c37026a2c32060c01d0c5e17646d48003162e2c6c6e08b08817702ec28a85251bf902ee02780270082073c58b8b1d161a2c6c5848b1f0b0a174c17b4091834a379a027c04f00df009c2c3801c809f056c013801d009e06dc0208b1c809f009c02081cf161236b46c98d9716350106001801c804f001c00ec1250122147405d8425056e08a41c3825d021e007437581990d66022c44885bb00dd007605d8091084a04fc092810f095a0adc1c380c1009e0074013819b02b20ca428e822903620de401583fd008105666258c7902362c72020c2ed008216845e18c4d03da2aea020c0210a7a311a00ec2b707160e1c0ac81c10202031415f80410039066e09280bb027e)))) (q (q (ReplayFast.packedGroup 6 0x34ac6a18b8907da022416f834706860f5c04d87d510161f5c12382fd1aa5008e007808700461be4029802b07a2035c073804f1711039e0c180e3848e0bcc5c340d780560f4406b8001009e315206bc02b0306091c00080d38ca6314a043c087001e014a062c4b5096502f60c18247015a0962043c00f0046021c61f802b04363142043c65d005601742ad40238046006c029cb81004b00046274023817a0f2428c801b004a008c1b28df10682014c1ec83bb0731008e01180bc80b3050c00d814d1c06021c19f402380b2050c2538519003617d402481b101e2028c3528d89004605fc5b840239b1218cc170812900450096012801b114601642ff8143014a1114043c687078d016628c801b010e2c446298c3f02e60b7c3588d7d05160d1c02c8342810f146400d865d000206bc5c340258a3237c41e1849b05c204a416b86b10c6236a401280d1010e05f46d040bd817a006c55a40bd8036000454d40b982a21b32056c49b092e350204cc23f0055023e08385768083010455b408386f61c0a014cd5f0052349a03dc0b91abe12746ae406b9b0601ea034c4a70a36085422d846d0a5a19c473885e102f2151c736404f88c60b12026c3cf1152375c6e7404388121b84059403f800a052a01ec463046100a60b48028801f003c04980298052074c01e402d8576006c6ee802d054d00a60078721005100ee170803a805b10841ca8447005d00a6014800f005900e61e782df1c5a39ec01f4029805200e201ec00f005500e60078155005500a6014853d06c500a629e800f0a8200ac5938ca714b610b409986671951008e01180290c9500be1da843f0085003e01e86d1013200f4007802f006b038c5a8402f805e00f405e8497096d003e01782c7057600f4027801b001e085c6ee82a708c60de41c7872900d202f46808b51085e307a007c02f007a013c01c8035058e33e467f82bb08a61bbc3218dd10d0a003c14b8347015a33f4382804d17a1003e2318cfd04f2003a01cc01b017a137a01ac1d3198d00be01e802f16c600f4367802f806a00e40174055892e2e4a01cc03d01a6013a01ac02f007a1942017c055009e00f401780e900ba03aa017c02f009e00f4062805d183e013c02a803d006a09a402e84950c7231942fa80490286091c10181b101e205f40c081a901462ef432b8083079900d6027803901e900be02a804f007a03fc02e80eb01fe013c1e5804f01fe017402a803d005e307c2ee8ab718be19c401a402f80d603fc027805d007a00bc631801b00ba023c205856b1a01023e2fa81b111163192017c06b007a013c0178cff1ac6080c1e98453050e09646e786571ba22fb40be8083067100be07f803d0036023c017840b1a02080c2d9408f809e017401e8c6518be114c047825904060f4c48b8657031a0f32035c05501ae03fc02a80c9009e017401e826919fa01ac229828704b20f340738bea81ff0154027803d19ce03a407f803d0c9e34ca07fcce700360a6c13483231a6e080c07f85db1a6219c4697895f022903fe69a8689188103d602e803d18c103ae60f8155181903a6673815519a5034e02e85f080d3115c22a801b058601a42ff811d09de0a4427482a304b5015602a8099807a1b4a02ac03d009e0264074803d009e015406980eb00ba00f42168c0c81d710b466940558a821154027803d0192034c062805d0bea01240a18247036203c40c080a3079a0d1c5de80550346177a069c04f007a031402e8564818b00f40624099807a02640698ce7198e013c01e8465079633f2069c03d0036034c02480fd0dfa334a069c04f007a034c075846514b603f405f80f90226050407680c317b206c40be819f02d60d2c32d40eb807a034c00d86fc81a715046978cd31a62296c2a4811302fa2f6204cc04f007a034c04c8ce7159a03ac2038cf881d7339c6f7845d06f2106408c8cfc813300f422a804f0a82091c2fa8049028606040c181b101e2040405180c500ba0f341a380f5058613dc0e1823d18c22ef404c80ea81eb032402a862b08dd03ae22a836d028e015c0ce81a1022d034e027803d01a603a6673805d183d034e01e804f0a82034c697805d18b9039e1a3805481a700f402780c500ba317c25a8ab680ab05f402a805703f209cc2a883de818b19d45b9404f807a006c5c7800118b500f6128803c808f000c0e7403d8036121c027803d063a118c15d82a71cea0aa407482f5003602f402382650936031400d8d8d01ce0f5407a40c584ca363407383d5036e35aa023ccc91a0a2b3c0c18129008e192a05ec31d08aa0b1c05e85f50092051c0d18a56807b013c0e9804f003600f4668801b1a4a0b1c69182bb054e0aa42108add061607f4190829c807b013c0e9803c81830bf475e403d809e006c06980c5009e034c00d85a9009e034c06080d30576006c6bb86b501d600f416d82a51bba17046ba846305ea039c4a3839501eb06d430f403d9aee1ad401e84811b0903ae5a9840b0c59030600d80eb018217dc00d82fd0c962b1c0b68ace81d709945a940d3858e0aec00d83af05520a9c22b846305ea108445b830b09360f7422383210742076c4828095072a040412a826101a6181c46181b101cf36b46c68d9307aa109c6cb8d6881a712342f5857901de04cc6bb897f09a611c2062c49f017203061328d028173128424f8d668123) (q (ReplayFast.packedGroup 6 0x8c04d80210021008e011801c804323741e8802a802300c4012801d170213d45cb837f00462e640088143094a01242fa83f3005603c40e2816511ae10d435f80c31b5208240f1401197320dfc5c9809b0022008476d8af903621a6c5ca402389ea146c323821500b6129c1de85631ce2151c0114031800a00f40298025003a00c402d800109ea315c63f84a100722ae201ec053003a000401e405989f2314a029c0050097009400e803100b600040208c4f18b21314250868f1569010602d84a5028615641e280ef02ca0fcc18181c5086a13a40618209024219c4218403d89ea318a018c025007a19c40008030807b00940008031007a14f4012403d80820092018cc530236313a013c4f5163900960138025007a0f9a013c025004e001413e4027806200742cd85f50092009c0a184a500b6071408282090dca05e42bb87fd066e10e433280ae8063166c012801d004e00ac0028031013612245cb84c9173100f60028024804f07242b9864701ed009600e8025004e00f42b9801d170600f402d8b8d17162c44594837f11ae372c3398b80807b00f427a801c807b2e1c5c58b8316522c4432f8b80804f0094013805316ea007402d8b7f0cc62dca013c025003a00f40298b7500b2012c00e803d16ea01645bc8b7f004e2df202ccb7f16f212740348b7d161e23741e98b2680a700742b3802c807b016400e85670063129c1758022804b00f436c803d00620094044800100762ad201ec03d006200742b9867100c900f601e80630b361b0201ec03d006203dc00e403d80c600c401e8d4f1a9635240298d3d06ae353201ec03d00c719c4018801d00c601a60e480ed01de14dc29685170282047c0ba88df031e230c31b809e80c700c401680631a7234b423b850480c700046238c4d04fe3102018c01d00b600c202ec01d00b738542518143042a01240638506806300c4360805980d20072018c0310db200f6000802b01a6313a018c55f003a159c011c51b042a129c3238e71038a221c1198562803b008c018814b003900c600e802306320074011803d0062016402d802b039e35dc35a8dad1b2617646be864f00ba080c0b781b1062217d4076808501e20aba02ecbb11732143c0bf405b96fe2dcc25084531b122dcc54c802b05c20b6202cc06300b601642ff805c80b300c402d80590cf1017625180490286023a02dc05d094e007401e80230062016c28c88a300da1564041845d03be002458c82dd0d422c5a041c4690c9e0024198406d803a008c018806d08ba020c042cba317220eac55040838bb235dc75b8d7d0d6a05fc1738a9c80db008c01e846904b204ec147405d8046015202dcb7916e6127c143864f15ea02e45bd40318046007418c808500460074018827d005601740518b1309422c7a018c023003a09f40428091003a00ac02e84a300460a6c02481430bea023402d80f1020e04840d886a51ba2048c06686690e2a01b4286803101062c72036c247030601b455186af1749028e02e829f1625026e05d8695093a2e4a048c085004600740158091171e0d4c5ce405589360152048c05d09122c4a042c01d007a008c1f340638046018a01ec023007a018e18c801c807b02440318023007a0074015809b1c8a021204dc02300c60074123818304e1024601e802300c60c1c036c06d048d021673182db1166013e0048b1e807b0074011827d003a013c01e4063803a00f40118063093636b46c985d91b52118c146827080c7002403182f91631018e24d80091aee1ad40eb82db053202141b78062810b126c327827080c70a1c577404f891200aa01ec02303be0072018c143094e14342ff8445014a0c7c184841d07520c4c28580d50af5008e002801d809e003c345803d001e008c0188b8d1702128454d802b04060f546d38b89060e2dc400e8b10807b003c0118031171a2e040158b83007a2dc402e8b10807b0f3c25080e7007a2e22018c00f004600c4042802b004a02240f08203094200046d38c530286263462a8063056102160428089094200ac10183d5012102166a380ab17bd00c600786d9001e009404d83cf015a12940a180490bea03c40d880a30056195c101808500620d3a056c00f004a026c13f800f0d8902ae0c082470156350204dc00f004602260008c58810f19ac35e854480db060c5ca405b894a050c2fa80490362016a011c023001e1a2a029cd3d093e352a011c023009f003c33d4023801e008c027802b00a602240c0808717062e0454d83d100da091c5c48b8708c60902043c02b011206040438ae115c6194c1238ae6810f00ac0448181010d01b61e8806c8113129c5ef8af717c20f442828be3069a091a029c02b060e1a640298b8901c62e02029c0530a32021c570824715ce150c28286450d0a0f0c73c869e810f091c056827a80a72bdc0008bba809f008c0278a9b155606041238adf15c2046c573404f809e014c5ee802b030211cc69440538056014c69e845917bd014e029818108e5014e10d8be0809f02f4015804f07fa014c5ee81810112021c69488df05da24e409482e10f89021e69482ed05c21f52029c0870a322bdc5c0818100a5021e0438bdf0302091c6a080c51145021e04d818105be146435381290c4a03340788049010d026e28c8052810f03045f1405388a21a9a027c02b0a3202f434c81ab17ca) (ReplayFast.packedGroup 6 0xec10780a70b39000e012801d008e00e4025804d08a637440018137019623145cc404d812609145e5864d1791012e0258003026e152c30e4049888e01da012c01d004a013423b8039003a16546e780070a0500960e9800b004900ee21f83b90bce02da01bc18b0215007600e8467077a002c00e8467045605f428e8257068e007c00d8039007600dc6598d5917ca2ba46a18db707aa0b842be40378a3a095c1a3801b009200dc65b40498036147412b83470076013c2ec863f0dc636dc29885d315d5007600d858d0072012452c84a7042a190410e81990316007412980c3025a04840ab8275077d012600d800b1d16006c263801b00920b7c00188b31719013e5f28bdf056a0eb413b4025800e0094349404d8936126469b404b893612646af4039805a0134009c1970212012c009845702f2083c2e44013832e0b8c2fe80df00a201d40098038809b003c016404b84d601cc028404980361622021c60300830ecc2e74029805205b401181d3005900ee24d804c805300a4019c01b005900a60258028805b002c1334029805200cc38281fe805300b401984d1007618f416d8041005100ee23187050076127c04c403b80763a3400480428077002c6ab40338da600b4019807b0c4635dc35a8373005635ec4a3403380660124016800f007612846d68d770d6a364c1e7804f0c5a014c0048b61040e2e22029c7271621013e0278042807718d424f8dad1b2600ea027cd931b963b2c1be8d53040e344a01dc61700062dbc1038bb0806700b401d84a1009e35dc01986b5000e0f3c31683e4809f198c25087171b5a372c02187011d960df40298d5480872c6434e8c52807700b431a8033009e1a4a019c49f044500b6369800b005a18f416d80330076353c4598cae80770cf434940338e0a00b601d83e10066012415d8ddd005a0a9c1c78e7505ea00ac137849b05260b6c16a86b11b5225e46b282d115d900ee02480330086003c34983cf001e015401d80f3094217646d48007019e060c61740438066010c029802d00b100ee01d8ae880b300ec26340559b722b92029c517013a00ac2ac83cf094222cc0de84531b5a363416d83ef061e195c6e887310592020446b859f06f20e74207857b0bd60a2430780070709010e021802d0d25010e01583d1008636e4575404387a20aec6ee82a706f20e3c73a82f504de0a4c16d89db05a500ce05a800b0366181402480430a3e014c30280330016010c6888d431a8e060c62782070cfa388c37183470ef9013e002804e80a7126c0b3802a806700cc1b4836b060a37ac1c7856d05d21a02021c0470085013624c8d468087002c22f83931b5a372c02682c70085013671182c7068e35147528c4e8087388c38b834718b23a946ad40298052010a025c0c90093000c011814f08ce073c03781d3009a0dc2021c00b1a9d0106459802a803b129c00e4029803600a201fc01b00cd00e600d8394806304ac008402781f20042011c023161200441594023800600441784021842a1bfa00ec2150529004601180210022007401380310ace090a013c011007e008e00e8021004e00c42b380110045009e0088001065e001401340218022008401c8b3f007f006c1214039804200440028001004f303c00d8c0a8043007427a8027003a0cbc02d8020804f00440138b090012009c008832f00422ce45848b4700922cf2013c0110c1a0cbc01f80110002305c0138c0d1812128401c8aae807f01740104031804200440188b3f167a01745a4802d16762c2425087408063004401680238002008a013cc0b182e0bec6064023800a302a010c011007e008459d8b3f16862cf424f8011140a2c82010c0110b7a008400886108043004401580010ca63032008c01d00220774008801d008200440118021004e00ac018809b16322c4c0358b1e8043007402d80208063006c5884021803a008400840278022009c011801d0012147400d8b71170201045c3849f0ba22a6a013c011003a010401880430046015400e80110036009c5888b1f16320be46bb86b5062d010e0118b12806300c400e80110083016c020403180860024008802b0046126c00e801b17162e1c0138b8d00620f545c48d770ba637b42eb404380460044004801b1701008e00280228063006c01840418a3a006c0a184a50082072c305830d1d62107c0524041803602cc1d48042807b126c2ef4031866a072c0724027860e05c2011c01d0022008c000801b00b63164012cbf7189e0f546dc8ab480470004008801b18a6008c008802b093e0094000801b18b20f5402c40258022007439d802080470004008801b189d008670a83f5011500460088021162a002400e84f5002200840128b9d00462e845c18b8f0942120401382f50789009e6c68b8e804b00840088b83171e008c5d084a1004a3b7c3858a9e8043001400e84f50022012c2cc4011802200740208031004200f40138709163d0106010803d002200c4012801d0082014c4a78b1c80a70a0c58c4041803a016c1508b18807b00c458980218012004601880111622007427a803100222c7400e80410062008c04d801116260b9458f4011803a13d40088031004a008c0e7803d004a00c40088023004201261bf81cf0056278c13182f505be0f1454d40218046004401880250136008401ecb8b176600e455240218062))) (q (ReplayFast.packedGroup 5 0x164401b80c28027001c52d800080230bfc6ef839f0d923282004c007000202fc01380fd14b6050408980c3033e036a003c0110003000401a800700560944004400780321692000c009002e00640648001000e2f4c009800e802f074c0044007808a006c0e9801906c6001c007801f074e005a00dc0c903a6000200cc01b001100161d88004801b00340084005886e00ba000c363004600d4007801f000211e455e8349000a1b7200bc0050c3900560028da480030004613400785ba33da000c001000e00ec5a88005002a2d4c5028b22802b006c01d4005800a073c000803c800b001400a8003009200040214015892a0014006c0bf01fa0034013803114b60504089811d01862f64119819f059e1732002c005009a00442414005809a005424d80050022003c01c4005842a004424a80170092384c28d817903ce006409e807f012e08cc48386e909ca0aac0028020803308540118011092a005c28d817902fa0484372812302ba08bc09880d102c2057c33780191b120ab42ea801d07860182010c49b19d9007623184eb00a20bd471e82270831005e10a8e130a3605e40f380210d5a00741db81d4802b004400a804d0905005624a80150c0a117c71186210596391428983ff004a011c09e82ef062a0c9c245843b002d011e0908e8105de005c27e843b0915009600a86050c4212542df802509d213fc18a40258056005430285b90426144c28c82c700220444011816d009202c4021839707b6011a00ac011092a0094011816d0092013c24d8015042a003c02540518936339a00ac145027a17fc28983330b8e0fec02883b713120cb41358e0d002a02a423e847b08fe006403c84e6802b0ccc289841b00be0f7402b8561039a005423f81e480a3170c255850a809f17fc289844509fe013c2e38121046a04c2027c44509fe17fc2778249041a084c10a80c3001e164c18483a9015100960088025092a38e2025c00519d90096026804b093633f467381d917a2013c00780250091013e10a851b0d5a05ec00e894d0ac501360b680228097126c663404989362d42023c0a110d612bc40c40438936307a020c3bf0656012439c403b83122d3a012c0050049002600481a7183900e623a8cec801300242bf402580023072001c02d0006003a00ec51b0039000e0018215004a066424840258006146c2538037042a010401c803b004a182444385e4804b000c01d84a7042a146c01b80410c02191c45780248077146c2538037042a0ef40bc818b01b20e0a01cc2530c8d00de0c8894a804b1c7c016401d8422128c0214003800606640868003033214442328403006e038409780710186) (q (ReplayFast.packedGroup 3 0xe0008005001619440008003005609440034005800e0014000802905763774153803f047100160008029000e0c746ee82bb1cea0a9c002800d06aa07c403b400d800200a4220807c80170004005800d0a7a1b4c0004007800e00361338000801300cc000400780160006000800d0012001c07e80dd004e0102006c00708c21194000846708ae115400480bf0026050c0a08113002e006400d803117b2003452f809502fa06c4374801d003e004400a809315b62f6c68c8d1d1a1e021c68f401f88ae15ec0a98076803b0eec1804011802a004200dc0010026050400b800e803303ec46f80da802f115c0008007017e) (ReplayFast.packedGroup 0 0x200b40078009000a000c000800b0b29))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23531 : (runProg 6 (evenMask 217) (s23531,get4 s23531 0) p23531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u4 := (R u68 Z141 68)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23531 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5173,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1482,(R Z6316 u77 77),Z1482,Z1482⟩,⟨(R u112 Z2386 112),(R (R Z7305 u75 75) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3249⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5368,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1712,Z6670,Z1712,Z1712⟩,⟨Z2670,(R Z7402 u77 77),Z2670,Z2670⟩,Z3559⟩,⟨⟨(R u68 Z1021 68),Z5749,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2002,(R Z7050 u71 71),Z2002,Z2002⟩,⟨Z2885,(R Z7611 u101 101),Z2885,Z2885⟩,Z3821⟩,⟨⟨Z1315,(R Z6062 u70 70),Z1315,Z1315⟩,⟨Z2209,(R (R Z7137 u71 71) u101 101),Z2209,Z2209⟩,(R Z3051 u115 115),Z4882⟩⟩,⟨⟨⟨Z262,Z5227,Z262,Z262⟩,⟨(R u32 Z1531 32),(R Z6372 u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2432 112),(R Z7325 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3324⟩,⟨⟨Z735,Z5480,Z735,Z735⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6895 u70 70) u71 71),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2698 49),(R Z7443 u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3635⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5809,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u112 Z2065 112),(R (R Z7068 u71 71) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z7711 u101 101),Z2946,Z2946⟩,Z3860⟩,⟨⟨Z1352,(R Z6130 u71 71),Z1352,Z1352⟩,⟨(R u48 Z2249 48),(R Z7157 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3105,Z5057⟩⟩,⟨⟨⟨(R u68 Z398 68),Z5258,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1578 32),Z6528,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),(R (R Z7354 u75 75) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3415⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5603,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1852,(R (R (R Z6938 u70 70) u77 77) u101 101),Z1852,Z1852⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7483 u77 77),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3699⟩,⟨⟨(R u85 Z1185 85),Z5836,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7089 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2987,(R Z7772 u101 101),Z2987,Z2987⟩,Z3880⟩,⟨⟨Z1390,Z6212,Z1390,Z1390⟩,⟨(R u112 Z2287 112),(R Z7185 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3150,Z5083⟩⟩,⟨⟨⟨Z522,Z5289,Z522,Z522⟩,⟨(R u96 Z1643 96),(R Z6602 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2552 113),(R (R Z7374 u75 75) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5705,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u54 Z1934 54),(R (R Z7001 u70 70) u101 101),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2827,Z7551,Z2827,Z2827⟩,Z3763⟩,⟨⟨(R u96 Z1242 96),Z5871,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2169,(R Z7119 u71 71),Z2169,Z2169⟩,⟨Z3018,(R Z7814 u101 101),Z3018,Z3018⟩,Z4773⟩,⟨⟨(R u32 Z1430 32),(R Z6266 u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7258,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3190,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5185,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u85 Z1497 85),(R Z6324 u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2403 48),(R Z7310 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3262⟩,⟨⟨Z676,Z5388,Z676,Z676⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6698,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2674,(R Z7407 u77 77),Z2674,Z2674⟩,Z3572⟩,⟨⟨(R u68 Z1027 68),Z5766,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z7054 u71 71) u75 75),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z2892 u118 118),Z7617,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3831⟩,⟨⟨Z1333,(R Z6076 u70 70),Z1333,Z1333⟩,⟨Z2223,(R Z7142 u71 71),Z2223,Z2223⟩,Z3056,Z4910⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5233,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u96 Z1546 96),(R Z6420 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2457 48),(R Z7330 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3333⟩,⟨⟨Z739,Z5505,Z739,Z739⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6904 u70 70),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2736 54),(R Z7449 u77 77),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3649⟩,⟨⟨(R u54 Z1114 54),Z5813,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u112 Z2073 112),(R (R Z7073 u71 71) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,(R Z7733 u101 101),Z2965,Z2965⟩,Z3864⟩,⟨⟨Z1356,(R (R Z6138 u71 71) u101 101),Z1356,Z1356⟩,⟨(R u48 Z2259 48),(R Z7162 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3115,Z5061⟩⟩,⟨⟨⟨Z472,Z5262,Z472,Z472⟩,⟨(R u32 Z1582 32),Z6556,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z7359 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3433⟩,⟨⟨Z883,Z5624,Z883,Z883⟩,⟨(R u68 Z1859 68),(R Z6960 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2796,Z7494,Z2796,Z2796⟩,Z3706⟩,⟨⟨(R Z1199 u71 71),Z5853,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2144,(R Z7094 u71 71),Z2144,Z2144⟩,⟨Z2991,Z7776,Z2991,Z2991⟩,Z3884⟩,⟨⟨Z1401,(R Z6240 u75 75),Z1401,Z1401⟩,⟨Z2308,(R Z7199 u77 77),Z2308,Z2308⟩,Z3154,Z5103⟩⟩,⟨⟨⟨(R u3 Z532 3),Z5298,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1647 96),(R Z6616 u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2574 u118 118),(R Z7380 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3489⟩,⟨⟨Z967,Z5722,Z967,Z967⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z7006 u70 70),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R Z2835 u115 115),Z7590,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3769⟩,⟨⟨Z1254,(R Z5895 u77 77),Z1254,Z1254⟩,⟨Z2177,(R Z7124 u71 71),Z2177,Z2177⟩,⟨(R (R Z3025 u51 51) u57 57),Z7831,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4781⟩,⟨⟨(R u96 Z1444 96),(R Z6278 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),(R Z7266 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3210 u118 118),Z5142⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5197,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1505,(R Z6336 u77 77),Z1505,Z1505⟩,⟨(R u48 Z2407 48),(R Z7314 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z680,Z5414,Z680,Z680⟩,⟨(R Z1759 u97 97),Z6710,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2678 u115 115),(R Z7413 u77 77),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3614⟩,⟨⟨(R u85 Z1070 85),Z5786,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2039 48),(R (R Z7059 u71 71) u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2928 113),(R Z7697 u101 101),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3848⟩,⟨⟨Z1338,(R Z6100 u70 70),Z1338,Z1338⟩,⟨Z2236,(R (R Z7146 u71 71) u101 101),Z2236,Z2236⟩,Z3080,Z4929⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5240,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1557 96),Z6440,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2467 48),(R (R Z7345 u75 75) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3372⟩,⟨⟨(R (R (R Z771 u71 71) u75 75) u77 77),Z5541,(R (R (R Z771 u71 71) u75 75) u77 77),(R (R (R Z771 u71 71) u75 75) u77 77)⟩,⟨(R Z1843 u4 4),(R (R Z6919 u70 70) u75 75),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u54 Z2744 54),(R Z7455 u77 77),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3661⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5823,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z2084,(R (R Z7078 u71 71) u77 77),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7744 u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3870⟩,⟨⟨Z1360,(R Z6158 u71 71),Z1360,Z1360⟩,⟨(R u112 Z2273 112),(R Z7171 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3130 u57 57),Z5065⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5266,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),(R Z6572 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2487 112),(R Z7363 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3439⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5658,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1892 u33 33),(R Z6965 u70 70),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2810 u51 51),Z7515,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3719⟩,⟨⟨(R u32 Z1218 32),Z5863,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2156,(R (R Z7099 u71 71) u101 101),Z2156,Z2156⟩,⟨Z2995,Z7784,Z2995,Z2995⟩,Z4751⟩,⟨⟨(R Z1409 u75 75),(R Z6244 u75 75),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2313,(R Z7219 u101 101),Z2313,Z2313⟩,Z3158,Z5116⟩⟩,⟨⟨⟨(R Z591 u4 4),Z5305,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1651 96),(R Z6628 u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R Z7385 u75 75),Z2647,Z2647⟩,Z3496⟩,⟨⟨Z989,Z5730,Z989,Z989⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R Z7040 u71 71),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨Z2840,Z7602,Z2840,Z2840⟩,Z3793⟩,⟨⟨Z1281,Z5951,Z1281,Z1281⟩,⟨Z2183,(R Z7128 u71 71),Z2183,Z2183⟩,Z3032,Z4831⟩,⟨⟨(R u96 Z1451 96),(R Z6288 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2360 48),(R (R Z7294 u75 75) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3225,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5216,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1520 32),(R Z6344 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2411 48),(R Z7321 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z716,Z5473,Z716,Z716⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6891 u70 70) u71 71),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7435 u77 77),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3618⟩,⟨⟨(R u85 Z1077 85),Z5801,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u48 Z2050 48),(R (R Z7064 u71 71) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R Z7706 u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3855⟩,⟨⟨Z1342,(R (R Z6112 u71 71) u77 77),Z1342,Z1342⟩,⟨(R Z2240 u75 75),(R (R Z7151 u71 71) u101 101),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3100,Z4935⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5245,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1573 32),(R Z6504 u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R Z7350 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5583,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1847,(R (R Z6930 u70 70) u75 75),Z1847,Z1847⟩,⟨(R u54 Z2754 54),(R (R Z7467 u77 77) u101 101),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3668⟩,⟨⟨Z1173,Z5830,Z1173,Z1173⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7085 u71 71),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z7750,Z2982,Z2982⟩,Z3876⟩,⟨⟨Z1376,(R Z6166 u71 71),Z1376,Z1376⟩,⟨(R u112 Z2280 112),(R Z7178 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3138,Z5069⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5281,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1629 32),Z6592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2515 113),(R Z7369 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨Z927,Z5684,Z927,Z927⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6970 u70 70),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2817,Z7536,Z2817,Z2817⟩,Z3759⟩,⟨⟨(R u96 Z1235 96),Z5867,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2165,(R Z7104 u71 71),Z2165,Z2165⟩,⟨Z2999,Z7795,Z2999,Z2999⟩,Z4763⟩,⟨⟨(R u32 Z1419 32),(R Z6258 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,Z7239,Z2333,Z2333⟩,(R u54 Z3167 54),Z5122⟩⟩,⟨⟨⟨Z621,Z5309,Z621,Z621⟩,⟨(R u96 Z1655 96),Z6648,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7393 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3528⟩,⟨⟨Z1016,Z5743,Z1016,Z1016⟩,⟨Z1989,(R (R Z7045 u71 71) u101 101),Z1989,Z1989⟩,⟨(R u54 Z2853 54),(R Z7606 u101 101),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3816⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z6040 u70 70) u75 75),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2189,(R Z7133 u71 71),Z2189,Z2189⟩,Z3044,Z4873⟩,⟨⟨(R u96 Z1458 96),(R Z6298 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7299 u75 75) u77 77) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3234,Z5161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5178,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1485,(R (R Z6318 u77 77) u101 101),Z1485,Z1485⟩,⟨(R u112 Z2387 112),(R (R Z7306 u75 75) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3252⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5381,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1723,Z6672,Z1723,Z1723⟩,⟨Z2671,(R (R Z7403 u77 77) u101 101),Z2671,Z2671⟩,Z3560⟩,⟨⟨Z1022,Z5752,Z1022,Z1022⟩,⟨Z2009,(R Z7051 u71 71),Z2009,Z2009⟩,⟨(R Z2887 u118 118),Z7614,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3823⟩,⟨⟨Z1316,(R Z6064 u70 70),Z1316,Z1316⟩,⟨Z2212,(R Z7138 u71 71),Z2212,Z2212⟩,Z3052,Z4900⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5230,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1532 32),Z6388,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2433 112),(R Z7326 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3326⟩,⟨⟨Z736,Z5499,Z736,Z736⟩,⟨Z1796,(R (R Z6898 u70 70) u71 71),Z1796,Z1796⟩,⟨(R u113 Z2718 113),(R (R Z7445 u77 77) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3637⟩,⟨⟨Z1095,Z5810,Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R (R Z7069 u71 71) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7712,Z2958,Z2958⟩,Z3861⟩,⟨⟨Z1353,(R Z6132 u71 71),Z1353,Z1353⟩,⟨(R u48 Z2253 48),(R Z7159 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3108,Z5058⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5259,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1579 32),Z6536,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),(R Z7355 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5621,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1853 68),(R (R Z6943 u70 70) u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2787,(R Z7485 u77 77),Z2787,Z2787⟩,Z3701⟩,⟨⟨(R u85 Z1187 85),Z5837,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7091 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2988,(R Z7773 u101 101),Z2988,Z2988⟩,Z3881⟩,⟨⟨Z1395,Z6218,Z1395,Z1395⟩,⟨Z2295,(R Z7187 u75 75),Z2295,Z2295⟩,Z3151,Z5085⟩⟩,⟨⟨⟨(R u3 Z529 3),Z5290,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1644 96),(R Z6604 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2556 113),(R (R Z7375 u75 75) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩,⟨⟨Z936,Z5707,Z936,Z936⟩,⟨(R u54 Z1936 54),(R Z7002 u70 70),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2828,(R Z7580 u101 101),Z2828,Z2828⟩,Z3764⟩,⟨⟨(R u96 Z1244 96),Z5872,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,(R (R Z7120 u71 71) u101 101),Z2170,Z2170⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7817 u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4776⟩,⟨⟨(R u32 Z1431 32),(R Z6268 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7261,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3191,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5186,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1499,(R Z6326 u77 77),Z1499,Z1499⟩,⟨(R u48 Z2404 48),(R Z7311 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3264⟩,⟨⟨Z677,Z5389,Z677,Z677⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6700,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2675 u115 115),(R Z7408 u77 77),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3589⟩,⟨⟨(R u68 Z1029 68),Z5779,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R Z7055 u71 71) u75 75),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R u113 Z2921 113),Z7627,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3832⟩,⟨⟨Z1335,(R Z6080 u70 70),Z1335,Z1335⟩,⟨Z2226,(R Z7143 u71 71),Z2226,Z2226⟩,Z3075,Z4916⟩⟩,⟨⟨⟨Z308,Z5236,Z308,Z308⟩,⟨(R u96 Z1547 96),Z6424,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2458 48),(R Z7331 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3335⟩,⟨⟨Z740,Z5508,Z740,Z740⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6908 u70 70),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u54 Z2738 54),(R Z7452 u77 77),(R u54 Z2738 54),(R u54 Z2738 54)⟩,Z3654⟩,⟨⟨(R Z1116 u21 21),Z5814,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2074 112),(R (R (R Z7074 u71 71) u77 77) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7738,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3866⟩,⟨⟨Z1357,(R (R Z6140 u71 71) u101 101),Z1357,Z1357⟩,⟨(R u48 Z2260 48),(R Z7168 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3121,Z5062⟩⟩,⟨⟨⟨Z475,Z5263,Z475,Z475⟩,⟨(R u96 Z1599 96),Z6560,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2483 112),(R Z7360 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3434⟩,⟨⟨Z894,Z5643,Z894,Z894⟩,⟨(R u68 Z1860 68),(R Z6961 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2797,Z7500,Z2797,Z2797⟩,Z3708⟩,⟨⟨(R u32 Z1209 32),Z5859,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2145,(R Z7096 u71 71),Z2145,Z2145⟩,⟨Z2992,Z7778,Z2992,Z2992⟩,Z3885⟩,⟨⟨Z1404,(R Z6241 u75 75),Z1404,Z1404⟩,⟨Z2310,(R Z7201 u77 77),Z2310,Z2310⟩,Z3155,Z5104⟩⟩,⟨⟨⟨(R Z535 u9 9),Z5301,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1648 96),(R Z6620 u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,(R Z7381 u75 75),Z2628,Z2628⟩,Z3491⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5723,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z7008 u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z2836 u115 115),Z7594,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3771⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5922 u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2180,(R Z7125 u71 71),Z2180,Z2180⟩,⟨Z3026,Z7832,Z3026,Z3026⟩,Z4782⟩,⟨⟨(R u96 Z1445 96),(R Z6282 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),(R Z7269 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3211,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5203,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u85 Z1507 85),(R Z6338 u77 77),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2408 48),(R Z7316 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z694,Z5415,Z694,Z694⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6884 u70 70) u71 71),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2679 u115 115),(R (R Z7415 u77 77) u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3615⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5792,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u48 Z2041 48),(R (R (R Z7060 u71 71) u75 75) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),Z7701,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3849⟩,⟨⟨Z1339,(R (R Z6106 u71 71) u75 75),Z1339,Z1339⟩,⟨(R Z2237 u75 75),(R (R Z7148 u71 71) u101 101),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3087,Z4932⟩⟩,⟨⟨⟨Z320,Z5242,Z320,Z320⟩,⟨(R u96 Z1558 96),Z6444,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R Z7346 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3378⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5558,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R Z1844 u4 4),(R (R Z6922 u70 70) u75 75),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u54 Z2748 54),(R Z7458 u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3663⟩,⟨⟨Z1148,Z5825,Z1148,Z1148⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7079 u71 71) u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2973,(R Z7745 u101 101),Z2973,Z2973⟩,Z3872⟩,⟨⟨Z1362,(R Z6160 u71 71),Z1362,Z1362⟩,⟨(R u112 Z2274 112),(R Z7172 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3131 u57 57),Z5066⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5267,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1605 96),Z6576,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7366 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3445⟩,⟨⟨Z920,Z5677,Z920,Z920⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6967 u70 70),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2813 u51 51),(R Z7523 u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3724⟩,⟨⟨(R u32 Z1221 32),Z5864,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R Z7100 u71 71),Z2159,Z2159⟩,⟨Z2996,Z7791,Z2996,Z2996⟩,Z4757⟩,⟨⟨(R Z1410 u75 75),(R Z6250 u75 75),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2314,Z7220,Z2314,Z2314⟩,(R u54 Z3163 54),Z5117⟩⟩,⟨⟨⟨(R u68 Z605 68),Z5306,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1652 96),Z6632,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R Z7386 u75 75),Z2648,Z2648⟩,Z3510⟩,⟨⟨Z993,Z5731,Z993,Z993⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z7042 u71 71),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R u54 Z2841 54),Z7603,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3794⟩,⟨⟨Z1284,(R (R Z6030 u70 70) u71 71),Z1284,Z1284⟩,⟨Z2184,(R (R Z7129 u71 71) u101 101),Z2184,Z2184⟩,Z3035,Z4850⟩,⟨⟨(R u96 Z1452 96),(R Z6290 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),(R (R Z7296 u75 75) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3228,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5217,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1521 32),(R Z6346 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2428 112),(R Z7322 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5476,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨Z1765,(R (R Z6892 u70 70) u71 71),Z1765,Z1765⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7437 u77 77),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3619⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5803,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R u112 Z2058 112),(R (R Z7065 u71 71) u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),(R Z7708 u101 101),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3856⟩,⟨⟨Z1343,(R Z6114 u71 71),Z1343,Z1343⟩,⟨(R Z2241 u75 75),(R Z7152 u71 71),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3101,Z5007⟩⟩,⟨⟨⟨Z377,Z5247,Z377,Z377⟩,⟨(R u32 Z1574 32),Z6512,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2475 112),(R Z7351 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5586,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1848 68),(R (R Z6931 u70 70) u75 75),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7470 u77 77),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3670⟩,⟨⟨(R u85 Z1175 85),Z5831,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2110,(R Z7086 u71 71),Z2110,Z2110⟩,⟨Z2983,Z7753,Z2983,Z2983⟩,Z3877⟩,⟨⟨Z1380,(R Z6168 u71 71),Z1380,Z1380⟩,⟨(R u112 Z2281 112),(R Z7179 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3140,Z5070⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5283,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1631 32),Z6596,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7370 u75 75) u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3452⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5688,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1924,(R (R Z6984 u70 70) u101 101),Z1924,Z1924⟩,⟨Z2821,Z7538,Z2821,Z2821⟩,Z3760⟩,⟨⟨(R u96 Z1236 96),Z5868,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2166,(R Z7105 u71 71),Z2166,Z2166⟩,⟨Z3005,Z7796,Z3005,Z3005⟩,Z4769⟩,⟨⟨(R u32 Z1420 32),(R Z6260 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2342 u101 101),(R Z7240 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R u54 Z3175 54),Z5123⟩⟩,⟨⟨⟨Z622,Z5310,Z622,Z622⟩,⟨(R u96 Z1656 96),Z6660,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2665,(R Z7394 u75 75),Z2665,Z2665⟩,Z3536⟩,⟨⟨Z1017,Z5744,Z1017,Z1017⟩,⟨Z1990,(R Z7046 u71 71),Z1990,Z1990⟩,⟨Z2865,(R Z7608 u101 101),Z2865,Z2865⟩,Z3817⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6042 u70 70) u77 77),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2203,(R Z7134 u71 71),Z2203,Z2203⟩,(R Z3046 u115 115),Z4874⟩,⟨⟨Z1466,(R Z6300 u77 77),Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R (R Z7301 u75 75) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3235,Z5163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5183,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1488 u21 21),(R (R Z6320 u77 77) u101 101),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2390 112),(R Z7307 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3260⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5386,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6692,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2672,(R Z7404 u77 77),Z2672,Z2672⟩,Z3561⟩,⟨⟨(R u68 Z1023 68),Z5757,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2020,(R Z7052 u71 71),Z2020,Z2020⟩,⟨(R Z2890 u118 118),Z7615,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3829⟩,⟨⟨Z1317,(R (R Z6072 u70 70) u101 101),Z1317,Z1317⟩,⟨Z2214,(R Z7139 u71 71),Z2214,Z2214⟩,Z3054,Z4903⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5231,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),Z6408,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2435 112),(R Z7328 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3328⟩,⟨⟨Z737,Z5500,Z737,Z737⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6899 u70 70) u71 71),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7446 u77 77),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3639⟩,⟨⟨(R u54 Z1108 54),Z5811,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u112 Z2070 112),(R (R Z7071 u71 71) u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,Z7714,Z2959,Z2959⟩,Z3862⟩,⟨⟨Z1354,(R Z6134 u71 71),Z1354,Z1354⟩,⟨(R u48 Z2254 48),(R Z7160 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3109,Z5059⟩⟩,⟨⟨⟨Z459,Z5260,Z459,Z459⟩,⟨(R u32 Z1580 32),(R Z6540 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2480 112),(R Z7356 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5622,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1854 68),(R Z6946 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2789,(R Z7488 u77 77),Z2789,Z2789⟩,Z3703⟩,⟨⟨(R u85 Z1189 85),Z5848,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7092 u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2989,(R Z7774 u101 101),Z2989,Z2989⟩,Z3882⟩,⟨⟨Z1397,(R (R Z6234 u75 75) u77 77),Z1397,Z1397⟩,⟨Z2303,(R Z7193 u77 77),Z2303,Z2303⟩,Z3152,Z5093⟩⟩,⟨⟨⟨(R u3 Z530 3),Z5291,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1645 96),(R Z6606 u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2557 113),(R (R Z7376 u75 75) u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465⟩,⟨⟨Z941,Z5712,Z941,Z941⟩,⟨(R u54 Z1941 54),(R Z7003 u70 70),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2833,Z7584,Z2833,Z2833⟩,Z3765⟩,⟨⟨(R u96 Z1245 96),(R Z5883 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2171,(R Z7121 u71 71),Z2171,Z2171⟩,⟨(R (R Z3021 u51 51) u57 57),Z7822,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4779⟩,⟨⟨(R u32 Z1432 32),(R Z6270 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7262,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,(R Z3206 u118 118),Z5140⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5189,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u85 Z1501 85),(R Z6328 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2405 48),(R (R Z7312 u75 75) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z678,Z5408,Z678,Z678⟩,⟨Z1749,Z6704,Z1749,Z1749⟩,⟨(R Z2676 u115 115),(R Z7409 u77 77),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3595⟩,⟨⟨(R u68 Z1031 68),Z5784,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z2028 u71 71),(R (R Z7057 u71 71) u75 75),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u113 Z2924 113),Z7631,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3842⟩,⟨⟨Z1336,(R Z6088 u70 70),Z1336,Z1336⟩,⟨Z2229,(R Z7144 u71 71),Z2229,Z2229⟩,Z3077,Z4923⟩⟩,⟨⟨⟨Z309,Z5238,Z309,Z309⟩,⟨(R u96 Z1549 96),Z6428,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2461 48),(R Z7343 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3337⟩,⟨⟨Z748,Z5537,Z748,Z748⟩,⟨Z1818,(R (R Z6909 u70 70) u101 101),Z1818,Z1818⟩,⟨(R u54 Z2742 54),(R (R Z7453 u77 77) u101 101),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3656⟩,⟨⟨(R u85 Z1122 85),Z5815,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2076 112),(R (R Z7075 u71 71) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7741 u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3868⟩,⟨⟨Z1358,(R Z6148 u71 71),Z1358,Z1358⟩,⟨(R u48 Z2261 48),(R Z7169 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3126 u57 57),Z5063⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5264,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),Z6564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2484 112),(R Z7361 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3436⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5648,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1865,(R (R Z6963 u70 70) u101 101),Z1865,Z1865⟩,⟨(R Z2808 u51 51),Z7513,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3710⟩,⟨⟨(R u32 Z1212 32),Z5860,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2146,(R Z7097 u71 71),Z2146,Z2146⟩,⟨Z2993,Z7780,Z2993,Z2993⟩,Z3886⟩,⟨⟨(R Z1407 u75 75),(R Z6242 u75 75),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2311,Z7206,Z2311,Z2311⟩,Z3156,Z5110⟩⟩,⟨⟨⟨Z588,Z5303,Z588,Z588⟩,⟨(R u96 Z1649 96),(R Z6624 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R Z7382 u75 75),Z2645,Z2645⟩,Z3493⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5724,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z7021 u70 70),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨(R Z2838 u115 115),(R Z7597 u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3773⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5930,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2181,(R Z7126 u71 71),Z2181,Z2181⟩,Z3028,Z4821⟩,⟨⟨(R u96 Z1446 96),(R Z6284 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),(R Z7270 u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3222,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5211,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u85 Z1510 85),(R Z6340 u77 77),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2409 48),(R Z7318 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z695,Z5455,Z695,Z695⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z6885 u70 70) u71 71) u75 75),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2681,(R Z7416 u77 77),Z2681,Z2681⟩,Z3616⟩,⟨⟨(R u85 Z1072 85),Z5794,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u48 Z2047 48),(R (R Z7061 u71 71) u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z7702,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3852⟩,⟨⟨Z1340,(R (R Z6108 u71 71) u75 75),Z1340,Z1340⟩,⟨(R Z2238 u75 75),(R (R Z7149 u71 71) u101 101),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3093,Z4933⟩⟩,⟨⟨⟨Z353,Z5243,Z353,Z353⟩,⟨(R u96 Z1560 96),Z6446,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2472 112),(R Z7347 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3380⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5561,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1845,(R (R Z6923 u70 70) u75 75),Z1845,Z1845⟩,⟨(R u54 Z2749 54),(R Z7459 u77 77),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3665⟩,⟨⟨Z1167,Z5827,Z1167,Z1167⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7080 u71 71) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R Z7746 u101 101),Z2978,Z2978⟩,Z3874⟩,⟨⟨Z1374,(R Z6162 u71 71),Z1374,Z1374⟩,⟨(R u112 Z2275 112),(R (R Z7173 u75 75) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3132,Z5067⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5272,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1607 96),Z6580,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2507 113),(R Z7367 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3446⟩,⟨⟨Z922,Z5679,Z922,Z922⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6968 u70 70),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2815,(R Z7531 u101 101),Z2815,Z2815⟩,Z3756⟩,⟨⟨(R u96 Z1229 96),Z5865,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2162,(R Z7101 u71 71),Z2162,Z2162⟩,⟨Z2997,Z7792,Z2997,Z2997⟩,Z4759⟩,⟨⟨(R Z1411 u75 75),(R Z6252 u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2315,Z7224,Z2315,Z2315⟩,Z3165,Z5118⟩⟩,⟨⟨⟨(R u68 Z606 68),Z5307,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1653 96),Z6640,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7387 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3512⟩,⟨⟨Z1002,Z5733,Z1002,Z1002⟩,⟨Z1977,(R Z7043 u71 71),Z1977,Z1977⟩,⟨(R u54 Z2843 54),Z7604,(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3810⟩,⟨⟨(R Z1302 u81 81),(R (R Z6032 u70 70) u71 71),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2185,(R Z7130 u71 71),Z2185,Z2185⟩,Z3038,Z4854⟩,⟨⟨(R u96 Z1456 96),(R Z6292 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R (R Z7297 u75 75) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3229,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5222,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1522 32),(R Z6348 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2429 112),(R Z7323 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3318⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5478,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u3 Z1774 3),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u49 Z2692 49),(R Z7440 u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3620⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5807,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R u112 Z2061 112),(R (R Z7066 u71 71) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),(R Z7709 u101 101),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3858⟩,⟨⟨Z1349,(R Z6118 u71 71),Z1349,Z1349⟩,⟨(R u48 Z2243 48),(R Z7154 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3103,Z5028⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5253,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1575 32),Z6520,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R Z7352 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5595,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1850,(R (R Z6933 u70 70) u77 77),Z1850,Z1850⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7471 u77 77),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3688⟩,⟨⟨(R u85 Z1178 85),Z5833,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2115,(R (R Z7087 u71 71) u101 101),Z2115,Z2115⟩,⟨Z2984,(R Z7769 u101 101),Z2984,Z2984⟩,Z3878⟩,⟨⟨Z1383,(R Z6170 u75 75),Z1383,Z1383⟩,⟨(R u112 Z2285 112),(R (R Z7180 u75 75) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3141,Z5071⟩⟩,⟨⟨⟨Z518,Z5287,Z518,Z518⟩,⟨(R u32 Z1636 32),Z6598,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2550 113),(R (R Z7371 u75 75) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3454⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5702,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u54 Z1930 54),(R Z6985 u70 70),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2822,(R Z7539 u101 101),Z2822,Z2822⟩,Z3761⟩,⟨⟨(R u96 Z1238 96),Z5869,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2167,(R Z7106 u71 71),Z2167,Z2167⟩,⟨Z3006,(R Z7799 u101 101),Z3006,Z3006⟩,Z4770⟩,⟨⟨(R u32 Z1425 32),(R (R Z6262 u75 75) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7248,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,(R u54 Z3176 54),Z5124⟩⟩,⟨⟨⟨Z628,Z5312,Z628,Z628⟩,⟨(R u96 Z1657 96),Z6664,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2668,(R Z7396 u75 75),Z2668,Z2668⟩,Z3553⟩,⟨⟨(R u68 Z1018 68),Z5745,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1993,(R Z7047 u71 71),Z1993,Z1993⟩,⟨Z2872,(R Z7609 u101 101),Z2872,Z2872⟩,Z3818⟩,⟨⟨Z1307,(R (R Z6044 u70 70) u77 77),Z1307,Z1307⟩,⟨Z2204,(R Z7135 u71 71),Z2204,Z2204⟩,(R Z3047 u115 115),Z4875⟩,⟨⟨Z1476,(R Z6306 u77 77),Z1476,Z1476⟩,⟨(R u112 Z2378 112),(R (R Z7303 u75 75) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3236,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5184,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1490 u21 21),(R Z6322 u77 77),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2402 48),(R Z7309 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3261⟩,⟨⟨Z671,Z5387,Z671,Z671⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6696,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2673,(R Z7405 u77 77),Z2673,Z2673⟩,Z3564⟩,⟨⟨(R u68 Z1025 68),Z5760,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z2024 u101 101),(R (R (R Z7053 u71 71) u75 75) u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2891,Z7616,Z2891,Z2891⟩,Z3830⟩,⟨⟨Z1327,(R Z6074 u70 70),Z1327,Z1327⟩,⟨Z2217,(R Z7141 u71 71),Z2217,Z2217⟩,Z3055,Z4904⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5232,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1535 32),Z6416,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2436 112),(R Z7329 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3331⟩,⟨⟨Z738,Z5501,Z738,Z738⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6900 u70 70) u71 71),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7447 u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3641⟩,⟨⟨(R u54 Z1113 54),Z5812,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u112 Z2071 112),(R (R Z7072 u71 71) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z7717,Z2962,Z2962⟩,Z3863⟩,⟨⟨Z1355,(R Z6136 u71 71),Z1355,Z1355⟩,⟨(R u48 Z2255 48),(R Z7161 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3113,Z5060⟩⟩,⟨⟨⟨Z471,Z5261,Z471,Z471⟩,⟨(R u32 Z1581 32),Z6548,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),(R Z7358 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5623,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1856,(R Z6952 u70 70),Z1856,Z1856⟩,⟨Z2795,(R Z7493 u101 101),Z2795,Z2795⟩,Z3704⟩,⟨⟨Z1192,Z5849,Z1192,Z1192⟩,⟨Z2136,(R Z7093 u71 71),Z2136,Z2136⟩,⟨Z2990,(R Z7775 u101 101),Z2990,Z2990⟩,Z3883⟩,⟨⟨Z1399,(R Z6238 u75 75),Z1399,Z1399⟩,⟨Z2305,(R Z7198 u77 77),Z2305,Z2305⟩,Z3153,Z5097⟩⟩,⟨⟨⟨Z531,Z5293,Z531,Z531⟩,⟨(R u96 Z1646 96),(R Z6608 u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2558 113),(R Z7379 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩,⟨⟨(R u3 Z944 3),Z5720,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u54 Z1943 54),(R Z7005 u70 70),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2834 u115 115),(R Z7589 u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3767⟩,⟨⟨(R u96 Z1247 96),Z5887,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2172,(R Z7122 u71 71),Z2172,Z2172⟩,⟨(R (R Z3023 u51 51) u57 57),Z7829,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4780⟩,⟨⟨(R u96 Z1440 96),(R Z6272 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2349 48),Z7264,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3208 u118 118),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5192,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u85 Z1503 85),(R Z6334 u77 77),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2406 48),(R Z7313 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z679,Z5413,Z679,Z679⟩,⟨Z1750,Z6708,Z1750,Z1750⟩,⟨(R Z2677 u115 115),(R Z7410 u77 77),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3613⟩,⟨⟨Z1037,Z5785,Z1037,Z1037⟩,⟨(R u48 Z2032 48),(R (R Z7058 u71 71) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),(R Z7689 u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3847⟩,⟨⟨Z1337,(R Z6092 u70 70),Z1337,Z1337⟩,⟨Z2232,(R (R Z7145 u71 71) u101 101),Z2232,Z2232⟩,Z3078,Z4926⟩⟩,⟨⟨⟨Z310,Z5239,Z310,Z310⟩,⟨(R u96 Z1556 96),Z6436,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2466 48),(R Z7344 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3339⟩,⟨⟨Z749,Z5540,Z749,Z749⟩,⟨Z1821,(R (R Z6918 u70 70) u75 75),Z1821,Z1821⟩,⟨(R u54 Z2743 54),(R Z7454 u77 77),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3660⟩,⟨⟨(R u85 Z1126 85),Z5816,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2083,(R (R Z7076 u71 71) u77 77),Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7742 u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3869⟩,⟨⟨Z1359,(R Z6156 u71 71),Z1359,Z1359⟩,⟨(R u112 Z2269 112),(R Z7170 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3128 u57 57),Z5064⟩⟩,⟨⟨⟨Z501,Z5265,Z501,Z501⟩,⟨(R u96 Z1602 96),Z6568,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2485 112),(R (R Z7362 u75 75) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3437⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5649,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1873,(R Z6964 u70 70),Z1873,Z1873⟩,⟨(R Z2809 u51 51),(R Z7514 u101 101),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3716⟩,⟨⟨(R u32 Z1215 32),Z5862,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2153,(R Z7098 u71 71),Z2153,Z2153⟩,⟨Z2994,Z7781,Z2994,Z2994⟩,Z4744⟩,⟨⟨Z1408,(R Z6243 u75 75),Z1408,Z1408⟩,⟨Z2312,Z7217,Z2312,Z2312⟩,Z3157,Z5115⟩⟩,⟨⟨⟨(R Z590 u4 4),Z5304,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1650 96),(R Z6626 u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R Z7384 u75 75),Z2646,Z2646⟩,Z3495⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5727,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R Z7037 u71 71) u75 75),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨(R Z2839 u115 115),Z7598,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3774⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5942,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2182,(R Z7127 u71 71),Z2182,Z2182⟩,Z3031,Z4829⟩,⟨⟨(R u96 Z1450 96),(R Z6286 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2359 48),(R (R Z7293 u75 75) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3223,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5213,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1515 u77 77),(R Z6342 u77 77),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2410 48),(R Z7319 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z697,Z5459,Z697,Z697⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6888 u70 70) u71 71),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7422 u77 77),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3617⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5798,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u48 Z2048 48),(R (R Z7062 u71 71) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2934 113),(R Z7705 u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3854⟩,⟨⟨Z1341,(R (R Z6110 u71 71) u77 77),Z1341,Z1341⟩,⟨(R Z2239 u75 75),(R (R Z7150 u71 71) u101 101),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3099,Z4934⟩⟩,⟨⟨⟨Z357,Z5244,Z357,Z357⟩,⟨(R u96 Z1561 96),Z6500,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2473 112),(R Z7349 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3394⟩,⟨⟨Z777,Z5564,Z777,Z777⟩,⟨Z1846,(R (R (R Z6924 u70 70) u75 75) u101 101),Z1846,Z1846⟩,⟨(R u54 Z2750 54),(R Z7460 u77 77),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3666⟩,⟨⟨(R Z1172 u21 21),Z5828,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7082 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z7747 u101 101),Z2979,Z2979⟩,Z3875⟩,⟨⟨Z1375,(R Z6164 u71 71),Z1375,Z1375⟩,⟨(R u112 Z2279 112),(R Z7177 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3133,Z5068⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5280,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1628 32),Z6588,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2508 113),(R Z7368 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3447⟩,⟨⟨Z924,Z5681,Z924,Z924⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6969 u70 70),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2816,Z7533,Z2816,Z2816⟩,Z3758⟩,⟨⟨(R u96 Z1232 96),Z5866,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2164,(R Z7103 u71 71),Z2164,Z2164⟩,⟨Z2998,Z7793,Z2998,Z2998⟩,Z4761⟩,⟨⟨(R Z1412 u75 75),(R Z6254 u75 75),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2327,Z7226,Z2327,Z2327⟩,(R u54 Z3166 54),Z5119⟩⟩,⟨⟨⟨(R Z614 u75 75),Z5308,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1654 96),Z6644,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7392 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3514⟩,⟨⟨(R Z1015 u4 4),Z5738,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1980,(R Z7044 u71 71),Z1980,Z1980⟩,⟨(R u54 Z2852 54),(R Z7605 u101 101),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3813⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6038 u70 70) u75 75),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2188,(R Z7131 u71 71),Z2188,Z2188⟩,Z3041,Z4871⟩,⟨⟨(R u96 Z1457 96),(R Z6294 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),(R (R Z7298 u75 75) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3233,Z5160⟩⟩⟩,⟨⟨⟨⟨Z261,Z5224,Z261,Z261⟩,⟨(R u32 Z1523 32),Z6368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2430 112),(R (R Z7324 u75 75) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3322⟩,⟨⟨(R Z723 u70 70),Z5479,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u3 Z1783 3),(R (R Z6894 u70 70) u71 71),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u49 Z2693 49),(R Z7441 u77 77),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3632⟩,⟨⟨(R u85 Z1083 85),Z5808,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u112 Z2064 112),(R (R Z7067 u71 71) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2942,(R Z7710 u101 101),Z2942,Z2942⟩,Z3859⟩,⟨⟨Z1350,(R Z6120 u71 71),Z1350,Z1350⟩,⟨(R u48 Z2248 48),(R Z7155 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3104,Z5053⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5256,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1576 32),Z6524,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),(R Z7353 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5599,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1851 68),(R (R Z6935 u70 70) u77 77),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7472 u77 77),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3697⟩,⟨⟨Z1181,Z5835,Z1181,Z1181⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7088 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2985,(R Z7770 u101 101),Z2985,Z2985⟩,Z3879⟩,⟨⟨Z1388,(R Z6174 u77 77),Z1388,Z1388⟩,⟨(R u112 Z2286 112),(R Z7181 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3144,Z5072⟩⟩,⟨⟨⟨Z519,Z5288,Z519,Z519⟩,⟨(R u32 Z1642 32),Z6600,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2551 113),(R (R Z7373 u75 75) u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5704,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1931,(R Z6992 u70 70),Z1931,Z1931⟩,⟨Z2823,(R Z7545 u101 101),Z2823,Z2823⟩,Z3762⟩,⟨⟨(R u96 Z1241 96),Z5870,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2168,(R Z7118 u71 71),Z2168,Z2168⟩,⟨Z3009,(R Z7802 u101 101),Z3009,Z3009⟩,Z4771⟩,⟨⟨(R u32 Z1426 32),(R (R Z6264 u75 75) u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2344 u77 77),(R Z7257 u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3181,Z5127⟩⟩,⟨⟨⟨Z634,Z5364,Z634,Z634⟩,⟨(R u96 Z1658 96),Z6668,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2669,(R Z7397 u75 75),Z2669,Z2669⟩,Z3555⟩,⟨⟨Z1019,Z5746,Z1019,Z1019⟩,⟨Z1996,(R Z7049 u71 71),Z1996,Z1996⟩,⟨Z2873,(R Z7610 u101 101),Z2873,Z2873⟩,Z3820⟩,⟨⟨Z1311,(R Z6060 u70 70),Z1311,Z1311⟩,⟨Z2205,(R Z7136 u71 71),Z2205,Z2205⟩,(R Z3049 u115 115),Z4878⟩,⟨⟨Z1479,(R Z6310 u77 77),Z1479,Z1479⟩,⟨(R u112 Z2385 112),(R (R Z7304 u75 75) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3248,Z5167⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23531 ok23531)
