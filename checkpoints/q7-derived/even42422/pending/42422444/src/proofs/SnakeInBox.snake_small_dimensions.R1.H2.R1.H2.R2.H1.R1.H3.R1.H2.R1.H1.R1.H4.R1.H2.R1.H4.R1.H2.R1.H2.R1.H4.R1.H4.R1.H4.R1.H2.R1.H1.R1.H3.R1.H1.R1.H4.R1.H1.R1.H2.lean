import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s16475 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7231862344203410636812) (lf 90117) (lf 90117)) (lf 31339638579221) (lf 14832804045) (lf 3482023)) (node (node (lf 918828892453707908) (lf 135247849472020) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228309023) (lf 1648386740367253582) (lf 9371756731943835041836)) (node (node (lf 1269787) (lf 91267652796454) (lf 1269787) (lf 1269787)) (lf 8560262142083443769480) (lf 2105593) (lf 1157507577001721868)) (node (node (lf 98967590576260) (lf 8188231790) (lf 98967590576260) (lf 98967590576260)) (lf 64327672045637) (lf 3506473) (lf 141300532674630))) (node (node (node (lf 11074084997) (lf 1044912087552032780) (lf 11074084997) (lf 11074084997)) (lf 65425170161715) (lf 14967070879) (lf 3441021)) (node (node (lf 26939175854093) (lf 82468338548758) (lf 26939175854093) (lf 26939175854093)) (lf 1548465) (lf 8389599349) (lf 9150512902146787754038)) (node (node (lf 981886983952629915) (lf 108859436351538) (lf 981886983952629915) (lf 981886983952629915)) (lf 121509793800333) (lf 3383707) (lf 141298250317844)) (node (lf 97318121824421) (lf 119311441649815) (lf 3547567) (lf 10805526644))) (node (node (node (lf 92919001325701) (lf 78072707956750) (lf 92919001325701) (lf 92919001325701)) (lf 12416639145) (lf 1810649) (lf 7600869289869380583448)) (node (node (lf 46732801155093) (lf 7231871359099246788634) (lf 46732801155093) (lf 46732801155093)) (lf 116561924391109) (lf 113643749955258445950943288) (lf 9371927886321861476428)) (node (node (lf 52228882882575) (lf 135247849963570) (lf 52228882882575) (lf 52228882882575)) (lf 114363102445710) (lf 3277077) (lf 1157552657918656538)) (node (lf 90673421238059478307602444) (lf 8120901705) (lf 3162443) (lf 693629112761401352))) (node (node (node (lf 1155085) (lf 882790193923571732) (lf 1155085) (lf 1155085)) (lf 4094074909) (lf 136904835670185) (lf 6641602578033813061672)) (node (node (lf 118208171548823) (lf 882795691481907236) (lf 118208171548823) (lf 118208171548823)) (lf 57729259987013) (lf 114852675792886373586534460) (lf 9372081016405773746266)) (node (node (lf 270353) (lf 108859839381574) (lf 270353) (lf 270353)) (lf 14027448521) (lf 3522845) (lf 141302814277682)) (node (lf 3288719401) (lf 14832853147) (lf 3473761) (lf 1107960283312078856)))) (node (node (node (node (lf 1089541) (lf 76970780409868) (lf 1089541) (lf 1089541)) (lf 64324987412501) (lf 1826911) (lf 3375481)) (node (node (lf 43432789811215) (lf 108859839004692) (lf 43432789811215) (lf 43432789811215)) (lf 12819292335) (lf 62129856913457) (lf 9372026947921477763116)) (node (node (lf 50031738724379) (lf 1107976775718043686) (lf 50031738724379) (lf 50031738724379)) (lf 1486230763086635018) (lf 3227907) (lf 141296640294924)) (node (lf 161631833538599) (lf 102762974726248130400518164) (lf 3277107) (lf 17247977546))) (node (node (node (lf 13221798021) (lf 76974002176012) (lf 13221798021) (lf 13221798021)) (lf 65424633159703) (lf 17114587343) (lf 3408255)) (node (node (lf 82209907429036952849072136) (lf 1107967979624480790) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 2105521) (lf 2023543) (lf 9372026953419035902006)) (node (node (lf 51131384569877) (lf 7248363570) (lf 51131384569877) (lf 51131384569877)) (lf 1695823) (lf 3293449) (lf 17247862804)) (node (lf 128104984289447) (lf 16577650887) (lf 3293509) (lf 6051162634893771505672))) (node (node (node (lf 110512261177481) (lf 882783600478027790) (lf 110512261177481) (lf 110512261177481)) (lf 16711622837) (lf 2105561) (lf 9372026936926361485336)) (node (node (lf 1237015) (lf 84669643505690) (lf 1237015) (lf 1237015)) (lf 116561924366468) (lf 136905775456441) (lf 9150548944137946316878)) (node (node (lf 86441664369572614550798358) (lf 135248118464562) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1712209) (lf 3408153) (lf 141298250907684)) (node (lf 11611185293) (lf 14564384969) (lf 3342667) (lf 1044909887320375304))) (node (node (node (lf 80999653353768227677749252) (lf 90163309215764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8389107741) (lf 136355079848104) (lf 9372080988917983051816)) (node (node (lf 963870386017198226) (lf 1107975676205875236) (lf 963870386017198226) (lf 963870386017198226)) (lf 99135754527527676485861384) (lf 69827243729007) (lf 141302814277665)) (node (node (lf 1319057) (lf 8188166218) (lf 1319057) (lf 1319057)) (lf 16174948557) (lf 3473695) (lf 17247928370)) (node (lf 7583703057) (lf 6241869901) (lf 3211625) (lf 639588117866725388)))) (node (node (node (node (lf 4630585349) (lf 76973598982156) (lf 4630585349) (lf 4630585349)) (lf 103366442524836) (lf 6376087583) (lf 3473785)) (node (node (lf 96217938927759) (lf 1108013059601661972) (lf 96217938927759) (lf 96217938927759)) (lf 499761) (lf 140753663295664) (lf 9371864822732938641460)) (node (node (lf 87421711769747) (lf 1044942872669356082) (lf 87421711769747) (lf 87421711769747)) (lf 59928551710789) (lf 3318163) (lf 1157515273717448718)) (node (lf 12215238823) (lf 1761367) (lf 3522875) (lf 17247879276))) (node (node (node (lf 40133852274697) (lf 747675606824828942) (lf 40133852274697) (lf 40133852274697)) (lf 855785096552431766) (lf 761945) (lf 9371765723749927010320)) (node (node (lf 7674638256168252850316) (lf 82471559970838) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 46734412161093) (lf 69826975031351) (lf 8043708259921224646714)) (node (node (lf 121506572230797) (lf 8187887666) (lf 121506572230797) (lf 121506572230797)) (lf 61028197556239) (lf 3244303) (lf 1157509776696098838)) (node (lf 8560081976655523119240) (lf 135804116066455) (lf 3227975) (lf 693629111150739464))) (node (node (node (lf 900812294115631236) (lf 1107963581578444814) (lf 900812294115631236) (lf 900812294115631236)) (lf 1531963) (lf 66528037642313) (lf 9371864809538799108124)) (node (node (lf 47832447049751) (lf 84670583029786) (lf 47832447049751) (lf 47832447049751)) (lf 179226167279687) (lf 8523849851) (lf 9298239990318203011150)) (node (node (lf 105014032031887) (lf 107760327688260) (lf 105014032031887) (lf 105014032031887)) (lf 5436465169) (lf 3522841) (lf 90170759004196)) (node (lf 61026049777679) (lf 16711885013) (lf 3391829) (lf 74774978379784))) (node (node (node (lf 112710479126669) (lf 1107975676205760532) (lf 112710479126669) (lf 112710479126669)) (lf 12685058221) (lf 62129722466349) (lf 7379508371979579588652)) (node (node (lf 84628054252200188107210772) (lf 90168141643812) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 128107132035271) (lf 1153061708849987774) (lf 141296371138568)) (node (node (lf 1315079681447600132) (lf 135248118464586) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 14698602709) (lf 3195173) (lf 1157533969039278148)) (node (lf 16174686383) (lf 6241820701) (lf 3309933) (lf 882782497342128140)))) (node (node (node (node (lf 2483200005) (lf 882782500966400012) (lf 2483200005) (lf 2483200005)) (lf 12617949348) (lf 6375989279) (lf 3219847)) (node (node (lf 113261375783055) (lf 8188231700) (lf 113261375783055) (lf 113261375783055)) (lf 1564857) (lf 958515) (lf 9371846809433940754486)) (node (node (lf 120407060603027) (lf 107760327360562) (lf 120407060603027) (lf 120407060603027)) (lf 100344237589254090412032012) (lf 3449251) (lf 141296774529038)) (node (lf 57727112241161) (lf 65426780905495) (lf 3440961) (lf 17247928430))) (node (node (node (lf 9740205143287027277828) (lf 882783596854001678) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3825541145) (lf 1827037) (lf 7379454317788934766616)) (node (node (lf 1237139) (lf 1107967979625021462) (lf 1237139) (lf 1237139)) (lf 1459212463857246212) (lf 1144050661371592886) (lf 9372080998813587701818)) (node (node (lf 17044242358287) (lf 7382859826) (lf 17044242358287) (lf 17044242358287)) (lf 114912858267791) (lf 3457297) (lf 141297311449110)) (node (lf 1433773) (lf 8120901719) (lf 3424585) (lf 1044909887320129544))) (node (node (node (lf 5033271307) (lf 78073513803790) (lf 5033271307) (lf 5033271307)) (lf 12685107355) (lf 1621361844068098088) (lf 9371765731446508404766)) (node (node (lf 87421443301523) (lf 84670583521306) (lf 87421443301523) (lf 87421443301523)) (lf 13826064583) (lf 8523833435) (lf 9372081013107238862932)) (node (node (lf 8191210140627843072142) (lf 108859839037510) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7583965257) (lf 3391773) (lf 141298385240102)) (node (lf 11745419407) (lf 16711884953) (lf 3318163) (lf 9076842994153359736840))) (node (node (node (lf 112711552966797) (lf 127550328553492) (lf 112711552966797) (lf 112711552966797)) (lf 16980091053) (lf 69826572574799) (lf 7896017206044386557996)) (node (node (lf 972865490711134344) (lf 91266713272358) (lf 972865490711134344) (lf 972865490711134344)) (lf 128107132035269) (lf 1056889) (lf 141296371875848)) (node (node (lf 99517413499013) (lf 7785529452) (lf 99517413499013) (lf 99517413499013)) (lf 14363033746) (lf 3162407) (lf 1157560357318737988)) (node (lf 32439284441139) (lf 14832853205) (lf 3342703) (lf 675616913275142156))))) (node (node (node (node (node (lf 17314168836) (lf 738667312487628812) (lf 17314168836) (lf 17314168836)) (lf 33538661834773) (lf 16980353237) (lf 3506545)) (node (node (lf 7527046286980976582788) (lf 8187691028) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12819325111) (lf 1648386740299874350) (lf 9371765739143089799212)) (node (node (lf 32437673631771) (lf 882796794617561126) (lf 32437673631771) (lf 32437673631771)) (lf 8560262142083443753096) (lf 2105585) (lf 738678858970333196)) (node (node (lf 1368103) (lf 135248118464622) (lf 1368103) (lf 1368103)) (lf 51132995510293) (lf 3522857) (lf 1157560357452955718))) (node (node (node (lf 13221568645) (lf 76974002110476) (lf 13221568645) (lf 13221568645)) (lf 30239992635415) (lf 14967038159) (lf 3473789)) (node (node (lf 44531361898509) (lf 82470620250134) (lf 44531361898509) (lf 44531361898509)) (lf 2105533) (lf 68727597867093) (lf 9371873831031705026614)) (node (node (lf 981886983818403986) (lf 1107994367903711282) (lf 981886983818403986) (lf 981886983818403986)) (lf 990906280989720716) (lf 3178761) (lf 17247387668)) (node (lf 101716168335525) (lf 14967038151) (lf 3178821) (lf 17247977588))) (node (node (node (lf 110512261111941) (lf 78073110609934) (lf 110512261111941) (lf 110512261111941)) (lf 12416639129) (lf 1810641) (lf 9297969744653746339864)) (node (node (lf 46732801187861) (lf 891797393312727066) (lf 46732801187861) (lf 46732801187861)) (lf 954875284611965060) (lf 113643749955258445950812216) (lf 9372026965513663807564)) (node (node (lf 52231030431767) (lf 8188182578) (lf 52231030431767) (lf 52231030431767)) (lf 122059751022734) (lf 3326229) (lf 141297579884570)) (node (lf 11879686309) (lf 5973286937) (lf 3195211) (lf 738665109035188232))) (node (node (node (lf 24740957921293) (lf 84667361607700) (lf 24740957921293) (lf 24740957921293)) (lf 8389107765) (lf 136355549880520) (lf 9371765736944066543656)) (node (node (lf 118209782161559) (lf 891802890870865956) (lf 118209782161559) (lf 118209782161559)) (lf 40136939708425) (lf 17181941980) (lf 9372063014101892137072)) (node (node (lf 1319071) (lf 1108013059601662026) (lf 1319071) (lf 1319071)) (lf 16174948559) (lf 3359007) (lf 17247862834)) (node (lf 7583703085) (lf 14967070875) (lf 3490145) (lf 5682236762817187397644)))) (node (node (node (node (lf 872488965) (lf 1044912086343630860) (lf 872488965) (lf 872488965)) (lf 64324987297813) (lf 6376087639) (lf 3408249)) (node (node (lf 43433863553039) (lf 127550328750100) (lf 43433863553039) (lf 43433863553039)) (lf 17114325175) (lf 111225898279995991998988336) (lf 9372080991117006307372)) (node (node (lf 50031738740763) (lf 91267653337126) (lf 50031738740763) (lf 50031738740763)) (lf 1486237360156401674) (lf 3260675) (lf 141296640360460)) (node (lf 100617059377319) (lf 14564368581) (lf 3309875) (lf 141302814310504))) (node (node (node (lf 882795696314450053) (lf 1107962482335334412) (lf 882795696314450053) (lf 882795696314450053)) (lf 135802102669479) (lf 14966972575) (lf 3506559)) (node (node (lf 82209907429036952849055752) (lf 82471559774230) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105505) (lf 69827109511255) (lf 9372062982216054931510)) (node (node (lf 85837127663781805736280084) (lf 7382581298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 61028197556295) (lf 3326217) (lf 17247879188)) (node (lf 128105521160359) (lf 14430036119) (lf 3342661) (lf 630578717978099720))) (node (node (node (lf 110512261243017) (lf 891790799732785166) (lf 110512261243017) (lf 110512261243017)) (lf 12416524441) (lf 2105553) (lf 9372080980121890029592)) (node (node (lf 30238650343447) (lf 84669777723418) (lf 30238650343447) (lf 30238650343447)) (lf 1630279) (lf 1153058410315186360) (lf 9371909873022863589454)) (node (node (lf 86441664369572614550798350) (lf 107760327409732) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 5436465229) (lf 3424537) (lf 141298250924068)) (node (lf 12684992653) (lf 16711885015) (lf 3391821) (lf 74774038855688))) (node (node (node (lf 86321394720901) (lf 882795691481792532) (lf 86321394720901) (lf 86321394720901)) (lf 12685107381) (lf 1117024664621220008) (lf 6641611587432091074604)) (node (node (lf 963870386419851410) (lf 90168141168676) (lf 963870386419851410) (lf 963870386419851410)) (lf 119310502125765) (lf 115457138711704186634616894) (lf 17247862817)) (node (node (lf 1351717) (lf 8188182602) (lf 1351717) (lf 1351717)) (lf 14027432081) (lf 3490079) (lf 141303753916466)) (node (lf 11879702701) (lf 8389369947) (lf 3309929) (lf 639588121087950860)))) (node (node (node (node (lf 1409392645) (lf 76974001635340) (lf 1409392645) (lf 1409392645)) (lf 103366442524836) (lf 6376054863) (lf 3506553)) (node (node (lf 113810124972175) (lf 8188166164) (lf 113810124972175) (lf 113810124972175)) (lf 1056817) (lf 1153054011328954544) (lf 9298086853637220974644)) (node (node (lf 102815008792731) (lf 107759387836466) (lf 102815008792731) (lf 102815008792731)) (lf 42336231399437) (lf 3326211) (lf 141296774037518)) (node (lf 1384489) (lf 48934106488855) (lf 3350935) (lf 17247928428))) (node (node (node (lf 40134926016521) (lf 7231871352502177021966) (lf 40134926016521) (lf 40134926016521)) (lf 1107989974287311014) (lf 761937) (lf 9371864802941729341456)) (node (node (lf 7674638256168252850312) (lf 82470754942998) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1459212463857270853) (lf 136905775308983) (lf 9298086856935755857978)) (node (node (lf 990895282853224602) (lf 127550597431346) (lf 990895282853224602) (lf 990895282853224602)) (lf 52232104501263) (lf 3375377) (lf 1157515274254319638)) (node (lf 8560118005452542083208) (lf 9076798002144061472918) (lf 3260743) (lf 738665108095533064))) (node (node (node (lf 900812294652502148) (lf 78073513738254) (lf 900812294652502148) (lf 900812294652502148)) (lf 67624193450035) (lf 66528037642281) (lf 9372026939125384740892)) (node (node (lf 1252030385236410391) (lf 891797396802551834) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 179226167328839) (lf 69827377979483) (lf 9372062995410194464846)) (node (node (lf 122606218043535) (lf 107759925051460) (lf 122606218043535) (lf 122606218043535)) (lf 5436448841) (lf 3244315) (lf 141298251022372)) (node (lf 11879702695) (lf 14564368537) (lf 3424599) (lf 882780301943144456))) (node (node (node (lf 112711552868493) (lf 90168141053972) (lf 112711552868493) (lf 112711552868493)) (lf 12685058205) (lf 68726792233005) (lf 7527082324569524437036)) (node (node (lf 84628054252200188107210760) (lf 90168141709348) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 128107668906183) (lf 140754602934462) (lf 1157533965012746248)) (node (node (lf 99517413531813) (lf 1108013059601711208) (lf 99517413531813) (lf 99517413531813)) (lf 14430150803) (lf 3227941) (lf 1157552660737228868)) (node (lf 11879686313) (lf 8389369933) (lf 3211631) (lf 1044912086343385100)))) (node (node (node (node (lf 4630683653) (lf 891789700221157388) (lf 4630683653) (lf 4630683653)) (lf 103366442524836) (lf 14967070935) (lf 3375485)) (node (node (lf 113261375897743) (lf 747680008897871894) (lf 113261375897743) (lf 113261375897743)) (lf 1564849) (lf 1007735) (lf 9371864823832450269238)) (node (node (lf 120409073901723) (lf 108856617779250) (lf 120409073901723) (lf 120409073901723)) (lf 100344827939109294114947084) (lf 3482023) (lf 141296774578190)) (node (lf 57727112224777) (lf 103367511432038939215052822) (lf 3473729) (lf 141303753916526))) (node (node (node (lf 9740205152083657170948) (lf 891790796242960398) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 8120639529) (lf 1827033) (lf 7527028270378879615000)) (node (node (lf 1269907) (lf 82471560314902) (lf 1269907) (lf 1269907)) (lf 117111747322053) (lf 136356019486902) (lf 9371864833728054919240)) (node (node (lf 34636696870935) (lf 7785513010) (lf 34636696870935) (lf 34636696870935)) (lf 122609439662223) (lf 3490065) (lf 1157560354231730198)) (node (lf 12483674284) (lf 5973385289) (lf 3457353) (lf 74774978134024))) (node (node (node (lf 1812062219) (lf 1107963581846962190) (lf 1812062219) (lf 1812062219)) (lf 12819325083) (lf 1621357445551554600) (lf 9371864810638310735902)) (node (node (lf 100615582834835) (lf 1107970178648277018) (lf 100615582834835) (lf 100615582834835)) (lf 14362935495) (lf 69827243499579) (lf 9372026971011221946454)) (node (node (lf 270367) (lf 108859839316038) (lf 270367) (lf 270367)) (lf 5436416017) (lf 3440925) (lf 141300532297778)) (node (lf 12819226767) (lf 1794139) (lf 3375457) (lf 74774978871304))) (node (node (node (lf 774704907479523460) (lf 7248166932) (lf 774704907479523460) (lf 774704907479523460)) (lf 16980091037) (lf 69826572574767) (lf 8043591158634331406380)) (node (node (lf 972878685320454294) (lf 91266847490086) (lf 972878685320454294) (lf 972878685320454294)) (lf 128106595131529) (lf 1056881) (lf 141296371925000)) (node (node (lf 98967590600869) (lf 8188182636) (lf 98967590600869) (lf 98967590600869)) (lf 14631469202) (lf 3211559) (lf 141300532330566)) (node (lf 3691421747) (lf 14832853197) (lf 3408241) (lf 693631311784656908))))) (node (node (node (node (node (lf 1204357) (lf 738667312890281996) (lf 1204357) (lf 1204357)) (lf 29140480991253) (lf 14832803997) (lf 3539313)) (node (node (lf 1171471) (lf 107759924707348) (lf 1171471) (lf 1171471)) (lf 12819325103) (lf 1974385) (lf 7600977387255553949740)) (node (node (lf 50029859676187) (lf 91267653271590) (lf 50029859676187) (lf 50029859676187)) (lf 50033081294923) (lf 3162371) (lf 1157515273583230988)) (node (node (lf 161631296618535) (lf 135248118464628) (lf 161631296618535) (lf 161631296618535)) (lf 64327672045589) (lf 3391789) (lf 141300532723782))) (node (node (node (lf 11074117765) (lf 76974002126860) (lf 11074117765) (lf 11074117765)) (lf 65424633258023) (lf 17114587351) (lf 3359103)) (node (node (lf 26939175854089) (lf 82470754467862) (lf 26939175854089) (lf 26939175854089)) (lf 1515697) (lf 68727597867061) (lf 9371900852629469298742)) (node (node (lf 1286173) (lf 108859839004722) (lf 1286173) (lf 1286173)) (lf 120960239378572) (lf 3211529) (lf 141300532297748)) (node (lf 92919941079177) (lf 16577716439) (lf 3195205) (lf 141303753949302))) (node (node (node (lf 92919001391241) (lf 1107963581577969678) (lf 92919001391241) (lf 92919001391241)) (lf 16711622839) (lf 2105565) (lf 9371765728147973521432)) (node (node (lf 10182836931263069331460) (lf 84667361804314) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 112163609419908) (lf 113643749955258445145505848) (lf 9372062994310682837068)) (node (node (lf 86440483642843358226989070) (lf 135247850012722) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 999913480378695822) (lf 3277079) (lf 1157560354500165658)) (node (lf 11879686285) (lf 8120901657) (lf 3244363) (lf 882780298319118344))) (node (node (node (lf 42333143965709) (lf 1044919782924828692) (lf 42333143965709) (lf 42333143965709)) (lf 4094009373) (lf 136355549880488) (lf 9371864816135868874792)) (node (node (lf 100615985488019) (lf 90164919943204) (lf 100615985488019) (lf 100615985488019)) (lf 57729259986953) (lf 17181941948) (lf 9372081028500401651824)) (node (node (lf 1319069) (lf 127551536955466) (lf 1319069) (lf 1319069)) (lf 14027448465) (lf 3408159) (lf 17247879218)) (node (lf 3288670225) (lf 122060556427418) (lf 3514795) (lf 6124958620587021942796)))) (node (node (node (node (lf 1409359877) (lf 76973062111244) (lf 1409359877) (lf 1409359877)) (lf 93091568025198314593337380) (lf 6376087631) (lf 3424633)) (node (node (lf 9961593105863934074890) (lf 7785234452) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 17114325167) (lf 111225898279995991730552880) (lf 9372080992216517935150)) (node (node (lf 10404224882845128286218) (lf 1107976775986495526) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1486237360290619402) (lf 3285391) (lf 141296640409612)) (node (lf 11678318759) (lf 14832804037) (lf 3391797) (lf 141302814376040))) (node (node (node (lf 1122313) (lf 6125012664882062114830) (lf 1122313) (lf 1122313)) (lf 135802505322663) (lf 17114587295) (lf 3539327)) (node (node (lf 79724190736521) (lf 882787997719232534) (lf 79724190736521) (lf 79724190736521)) (lf 9445588753034933305504) (lf 69827109511223) (lf 9372080996614564446262)) (node (node (lf 85837127663781805736280076) (lf 7785234482) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 43435743043599) (lf 3178765) (lf 17247928340)) (node (lf 128104447402121) (lf 16577650839) (lf 3162439) (lf 630578722809937928))) (node (node (node (lf 756688309946753156) (lf 78073513459726) (lf 756688309946753156) (lf 756688309946753156)) (lf 16711622825) (lf 9445732885817342951584) (lf 6641602571436743295004)) (node (node (lf 47830836387863) (lf 84670180376602) (lf 47830836387863) (lf 47830836387863)) (lf 47834058006599) (lf 1153058410315055288) (lf 9298140911126400680014)) (node (node (lf 86441664369572614550765582) (lf 9076843027138708570180) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436465225) (lf 3473689) (lf 141298250973220)) (node (lf 846773498580074636) (lf 14564384921) (lf 3457357) (lf 74774173073416))) (node (node (node (lf 112709673787525) (lf 1044925280483049492) (lf 112709673787525) (lf 112709673787525)) (lf 12685107357) (lf 68727060930637) (lf 6715425585324827770924)) (node (node (lf 13745439023113) (lf 882795695105933348) (lf 13745439023113) (lf 13745439023113)) (lf 128106595147973) (lf 115457138711704186097745982) (lf 1157502079175065608)) (node (node (lf 1315075283132653572) (lf 135247850012746) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14027399313) (lf 3522847) (lf 10805526578)) (node (lf 11879702697) (lf 6241869853) (lf 3178861) (lf 738667307118788620)))) (node (node (node (node (lf 2483134469) (lf 882782497745174540) (lf 2483134469) (lf 2483134469)) (lf 12617973941) (lf 6376054815) (lf 3539321)) (node (node (lf 113811198713999) (lf 7785529364) (lf 113811198713999) (lf 113811198713999)) (lf 96718788214909369626001440) (lf 974965) (lf 9372026952319524274228)) (node (node (lf 120407194837147) (lf 107759522054194) (lf 120407194837147) (lf 120407194837147)) (lf 59928551710733) (lf 3350935) (lf 141296774234126)) (node (lf 22542605918217) (lf 52232641372183) (lf 3375425) (lf 141303753916524))) (node (node (node (lf 40134926082057) (lf 747675608435441678) (lf 40134926082057) (lf 40134926082057)) (lf 1107989974287310998) (lf 729169) (lf 9372026932528314974224)) (node (node (lf 7674638256168252833928) (lf 82471560249366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1459208065542299652) (lf 139654621749462) (lf 9371873833230728282170)) (node (node (lf 990895282853224588) (lf 127551134302258) (lf 990895282853224588) (lf 990895282853224588)) (lf 61028197523471) (lf 3408145) (lf 1157552657650221078)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3293511) (lf 74770146295816))) (node (node (node (lf 1006739467) (lf 78073111101454) (lf 1006739467) (lf 1006739467)) (lf 67623924949019) (lf 62129453998121) (lf 9372080982320913285148)) (node (node (lf 1252047979033067543) (lf 84670180573210) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 118211393167559) (lf 69827377979451) (lf 9372081009808703979598)) (node (node (lf 8191210140627843104918) (lf 107760327753796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7583965261) (lf 3277083) (lf 1157533967026012198)) (node (lf 11879702671) (lf 16711885001) (lf 3359067) (lf 891787501197901832))) (node (node (node (lf 95118293049477) (lf 107756703334420) (lf 95118293049477) (lf 95118293049477)) (lf 16980091061) (lf 1639378441600868428) (lf 7600869300864496861228)) (node (node (lf 84628054252200188107194376) (lf 882796790993535014) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 119310502125705) (lf 2105473) (lf 1157552656710696968)) (node (node (lf 95119098552453) (lf 127551537053800) (lf 95119098552453) (lf 95119098552453)) (lf 14698586259) (lf 3309861) (lf 141300398391364)) (node (lf 16174686381) (lf 6241755165) (lf 3285391) (lf 76973598736396)))) (node (node (node (node (lf 4630814725) (lf 76974001831948) (lf 4630814725) (lf 4630814725)) (lf 1499191) (lf 14967070927) (lf 3391869)) (node (node (lf 1187857) (lf 747680009703178262) (lf 1187857) (lf 1187857)) (lf 2105535) (lf 974899) (lf 7896134305132256542774)) (node (node (lf 837756402579759250) (lf 108858899480626) (lf 837756402579759250) (lf 837756402579759250)) (lf 100344827939109294114897932) (lf 3514795) (lf 141296774627342)) (node (lf 89464347826477860678582280) (lf 14564384967) (lf 3506497) (lf 17247977582))) (node (node (node (lf 84122371432581) (lf 78070292037646) (lf 84122371432581) (lf 84122371432581)) (lf 8120639513) (lf 1827025) (lf 6641602569237720039448)) (node (node (lf 29139004497941) (lf 738675004639838234) (lf 29139004497941) (lf 29139004497941)) (lf 112713432342661) (lf 139654554370230) (lf 9372026963314640552008)) (node (node (lf 52228882915343) (lf 8188166194) (lf 52228882915343) (lf 52228882915343)) (lf 122059751022790) (lf 3522833) (lf 882790198017556506)) (node (lf 1417261) (lf 8120901717) (lf 3490121) (lf 675614714251886600))) (node (node (node (lf 5033287691) (lf 82466727706644) (lf 5033287691) (lf 5033287691)) (lf 104466222637210) (lf 1621361843598065704) (lf 9372026940224896368670)) (node (node (lf 118207768879251) (lf 84670583570458) (lf 118207768879251) (lf 118207768879251)) (lf 14362984647) (lf 68727732084845) (lf 9372081014206750490710)) (node (node (lf 270365) (lf 108859839332422) (lf 270365) (lf 270365)) (lf 7583965201) (lf 3473693) (lf 10805133362)) (node (lf 105015105872015) (lf 67626072629275) (lf 3408225) (lf 1107960283043627016))) (node (node (node (lf 918828891648401540) (lf 7382384660) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341791) (lf 62129856700463) (lf 8855247897879028072492)) (node (node (lf 7969822190145161576584) (lf 91267250143270) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8560262142083443769540) (lf 2105599) (lf 1157503178955145228)) (node (node (lf 94569275629700) (lf 8188231788) (lf 94569275629700) (lf 94569275629700)) (lf 14631485586) (lf 3309863) (lf 1157552660871446598)) (node (lf 1378133375436881971) (lf 16980353243) (lf 3441009) (lf 693631316616495116))))) (node (node (node (node (node (lf 1196164) (lf 882782497342373900) (lf 1196164) (lf 1196164)) (lf 64324987412517) (lf 16980353229) (lf 3252619)) (node (node (lf 25840603766799) (lf 107760327360532) (lf 25840603766799) (lf 25840603766799)) (lf 12819325087) (lf 62129856946281) (lf 9371864818334892130348)) (node (node (lf 32437539397643) (lf 91267653287974) (lf 32437539397643) (lf 32437539397643)) (lf 43435877294091) (lf 3195139) (lf 1157552656979132428)) (node (lf 161631833489447) (lf 64327135043605) (lf 3162419) (lf 17247879242))) (node (node (node (lf 13221601413) (lf 1107962482066882572) (lf 13221601413) (lf 13221601413)) (lf 65424633258007) (lf 14967038111) (lf 3383707)) (node (node (lf 82209907429036952849072140) (lf 82471157121046) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 2105529) (lf 66528305913909) (lf 9371909859828724056118)) (node (node (lf 15944730714125) (lf 127550328750130) (lf 15944730714125) (lf 15944730714125)) (lf 990906280989720716) (lf 3260681) (lf 141302814277652)) (node (lf 128104447402149) (lf 14967038103) (lf 3227973) (lf 630578715964833800))) (node (node (node (lf 110511187435657) (lf 78073513263118) (lf 110511187435657) (lf 110511187435657)) (lf 12416622761) (lf 1777873) (lf 9371864807339775852568)) (node (node (lf 10182981059645284720644) (lf 1044919782925025306) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 116561655931012) (lf 113643749955257345633878072) (lf 9372081008709192351820)) (node (node (lf 86441664234464075638292494) (lf 8188231730) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 122059683840142) (lf 3326231) (lf 1157552658589745188)) (node (lf 12684992677) (lf 14564384981) (lf 3293515) (lf 74771757154312))) (node (node (node (lf 42334217805837) (lf 84669643309076) (lf 42334217805837) (lf 42334217805837)) (lf 8389107757) (lf 131957033337000) (lf 9372026945722454507560)) (node (node (lf 963857191877664914) (lf 90167738515492) (lf 963857191877664914) (lf 963857191877664914)) (lf 99135754527527676485877768) (lf 2089087) (lf 9372081032898448162936)) (node (node (lf 1319065) (lf 7785513034) (lf 1319065) (lf 1319065)) (lf 14027432137) (lf 3440927) (lf 10805477426)) (node (lf 7583703081) (lf 1810525) (lf 3539297) (lf 639588116256112652)))) (node (node (node (node (lf 2483101701) (lf 76973196328972) (lf 2483101701) (lf 2483101701)) (lf 93091568025198314593222676) (lf 8523604059) (lf 3449251)) (node (node (lf 9961593105864873598986) (lf 8187887636) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 516145) (lf 111225898279994892218925104) (lf 9371765743541136310324)) (node (node (lf 10404369013426501148682) (lf 107757106135090) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1679437) (lf 3293443) (lf 141296773791758)) (node (lf 12215189671) (lf 120960776315076) (lf 3424565) (lf 141302814425192))) (node (node (node (lf 22541666230281) (lf 693632411296284686) (lf 22541666230281) (lf 22541666230281)) (lf 135801968320663) (lf 778329) (lf 6641602564839673528336)) (node (node (lf 114908697059465) (lf 882787998524538902) (lf 114908697059465) (lf 114908697059465)) (lf 1613893) (lf 66528440148023) (lf 9371864826031473524794)) (node (node (lf 85837127663781805736230924) (lf 135247849668658) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 61029271330891) (lf 3211535) (lf 141303753916436)) (node (lf 128104447385737) (lf 135804653068487) (lf 3211591) (lf 639585917232857096))) (node (node (node (lf 900803498022609028) (lf 9076842997451894620174) (lf 900803498022609028) (lf 900803498022609028)) (lf 16711622809) (lf 1908841) (lf 9371765730346996776988)) (node (node (lf 47832447000599) (lf 1107970178647736346) (lf 47832447000599) (lf 47832447000599)) (lf 179225630408775) (lf 1153058409375531192) (lf 9371927887421373104206)) (node (node (lf 87421577519247) (lf 107759925035076) (lf 87421577519247) (lf 87421577519247)) (lf 7583965263) (lf 3490073) (lf 1157560355171254308)) (node (lf 1433647) (lf 14564368585) (lf 3359055) (lf 74774575726600))) (node (node (node (lf 95118293082253) (lf 90167738400788) (lf 95118293082253) (lf 95118293082253)) (lf 16980091067) (lf 68727060930605) (lf 6862999537914772619308)) (node (node (lf 31337759301653) (lf 90168141365284) (lf 31337759301653) (lf 31337759301653)) (lf 110514274869385) (lf 115457138711701987074490430) (lf 1157503178686709768)) (node (node (lf 1315079681179164676) (lf 8188231754) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 16174948497) (lf 3178789) (lf 17247977522)) (node (lf 11879702673) (lf 8389369941) (lf 3244397) (lf 76969169551372)))) (node (node (node (node (lf 4630618117) (lf 882782500563746828) (lf 4630618117) (lf 4630618117)) (lf 12349513892) (lf 8523604047) (lf 3187075)) (node (node (lf 95668115996815) (lf 135247850012692) (lf 95668115996815) (lf 95668115996815)) (lf 1564861) (lf 1007733) (lf 9372080995515052818484)) (node (node (lf 102814874558611) (lf 107759924707378) (lf 102814874558611) (lf 102814874558611)) (lf 59928551661581) (lf 3416479) (lf 1157552657113350158)) (node (lf 57727112241189) (lf 65427317907479) (lf 3408193) (lf 17247977580))) (node (node (node (lf 9740061028098951421956) (lf 747675611254013966) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8120639541) (lf 106390194915959185433296928) (lf 9372080975723843518480)) (node (node (lf 10403111059) (lf 82471560265750) (lf 10403111059) (lf 10403111059)) (lf 1459212463588810756) (lf 139654621749430) (lf 9372026955618059157562)) (node (node (lf 1302559) (lf 127551536955442) (lf 1302559) (lf 1302559)) (lf 100949364644900102929465358) (lf 3440913) (lf 141297311383574)) (node (lf 8560118009301034107016) (lf 5973401673) (lf 3342663) (lf 882780298318872584))) (node (node (node (lf 1812045835) (lf 1107963581578510350) (lf 1812045835) (lf 1812045835)) (lf 94905178124558541550665754) (lf 66527500509225) (lf 6641602572536254922782)) (node (node (lf 1252047979033116695) (lf 1044919784133427226) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 117661570236615) (lf 68727731871803) (lf 9372026969911710318676)) (node (node (lf 8191210140627843104910) (lf 1107993268660912196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448785) (lf 3375389) (lf 141298385190950)) (node (lf 12819226791) (lf 14564270233) (lf 3391835) (lf 74774978576392))) (node (node (node (lf 112710479093893) (lf 4966465556) (lf 112710479093893) (lf 112710479093893)) (lf 12684992669) (lf 1639371844329504812) (lf 7822230229749414133804)) (node (node (lf 828750302635278472) (lf 891803990382493734) (lf 828750302635278472) (lf 828750302635278472)) (lf 128106595147913) (lf 1056895) (lf 141296371859464)) (node (node (lf 99517145063557) (lf 1108013059870212200) (lf 99517145063557) (lf 99517145063557)) (lf 14631485652) (lf 3326245) (lf 141300398456900)) (node (lf 11879653521) (lf 8389369885) (lf 3309935) (lf 76974001389580)))) (node (node (node (node (lf 9463472261) (lf 9076842996352382992396) (lf 9463472261) (lf 9463472261)) (lf 31339772796951) (lf 17114587355) (lf 3416479)) (node (node (lf 9346855575561) (lf 882787994900512790) (lf 9346855575561) (lf 9346855575561)) (lf 1548473) (lf 1007667) (lf 8855364996966898057270)) (node (node (lf 981871590655615122) (lf 108859033698354) (lf 981871590655615122) (lf 981871590655615122)) (lf 114912724033677) (lf 3547567) (lf 141297310679060)) (node (lf 89464347826477860678565896) (lf 135804250415303) (lf 3522881) (lf 141303753916532))) (node (node (node (lf 92918464454789) (lf 78072573739022) (lf 92918464454789) (lf 92918464454789)) (lf 12416639157) (lf 2105567) (lf 7822194189957278826520)) (node (node (lf 46731190542357) (lf 738675009471676442) (lf 46731190542357) (lf 46731190542357)) (lf 117111478853765) (lf 66528440393833) (lf 9372081006510169096264)) (node (node (lf 34636696838159) (lf 7785529394) (lf 34636696838159) (lf 34636696838159)) (lf 999913480378695822) (lf 3195157) (lf 891797397272313882)) (node (lf 59926403915789) (lf 5973385241) (lf 3539273) (lf 675614719083724808))) (node (node (node (lf 5033385995) (lf 738675003700232212) (lf 5033385995) (lf 5033385995)) (lf 1548349) (lf 136905372803241) (lf 9372080983420424912926)) (node (node (lf 100615985504407) (lf 1107970178916728858) (lf 100615985504407) (lf 100615985504407)) (lf 1646665) (lf 114852675792889672658288700) (lf 9372026973210245202010)) (node (node (lf 270361) (lf 1107994367904088134) (lf 270361) (lf 270361)) (lf 14027448525) (lf 3490077) (lf 17247584306)) (node (lf 855780697969049742) (lf 104576584825608357357895706) (lf 3440993) (lf 74774978920456))) (node (node (node (lf 918828892453732493) (lf 7785037844) (lf 918828892453732493) (lf 918828892453732493)) (lf 8523341883) (lf 69826438094895) (lf 9150395803058917769260)) (node (node (lf 972878685320454280) (lf 1107976775717503014) (lf 972878685320454280) (lf 972878685320454280)) (lf 7969930299079227113608) (lf 2105597) (lf 141296639574028)) (node (node (lf 98967322140804) (lf 135248118464620) (lf 98967322140804) (lf 98967322140804)) (lf 1744981) (lf 3326247) (lf 141300532625478)) (node (lf 1482805) (lf 14832853149) (lf 3457393) (lf 738667308058443788))))))
set_option maxRecDepth 524288 in
private def p16475 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x173428b851b0bf6188c247829103c6079c27086830cc612944e7868e8123147415f82af09fa140c35484ff0d5a0cbc34d846d0dd60d541f9831b005a140435584f505520a9c176878b08a6198c0db81b503221964030831d072e172c28b85dd086e02440e4807c812313f422582ab055202cc04a809113b5196627e832f0d360c6c016844b05560aa405a89ad0c61147618d802d0892112c17f84fd0a061aa427f86ad065e1a6c23682ab054e1ca407f864501da1cdc05c83ab01d10fbe35284a30f250cbe19783ef0f25122e05b800687df13f428086ab09fe1ab4224844509461d4c352432f863600b427e85030d5213fc356844b0892111423789fb0d0627a4318832f064e0c0c0308079089e193c0ab838f0d490e5e18d802d09fa1404355844905560a9c1e289ea827b13fc27e86ad04d20fdc28186a906ba07a40b085010d5613d4155813c82af13fc27e86ad04d20fdc28186a906ba07a40b085010d5613d415584a3077a04f6263860b0c1a145c28c85590a6e177c09680a7086e040409e808502ae1962197c4fd0a061aa427f86ad08de1a0c4fd831b005a140435584f50892111415582a705460abc15d86a509460ef41f7832f089e131c30585170ba20e2407f8645017e27ba197c4ff09fa1ab415d86a50a021aac25185030d521e342438798863713f428086ab0a061aa427f86ad05520a9c4fa844f08a6198c18d86f7036e11bc34181730d1e129437d431b89fa140c35485010d5627d42298663089e13fc35684f513ee27f402580490c8a18c40af83c506ba279434d83f308da26b403080ab0a6a14dc29c853b0a2e146428d851d0b96152c2f08603063a0c6c079843709160abc19786a3130e1a9c25c83970f2926b627e85030d5213fc356846d0e1201944d6864e93cb13f428186a90a021aac4fa84530cc60124318804b0c8a010c4fe89f7089611144fc8327057627924fcc4fd0a061aa41ae85010d560f140af844505560a8c03080ab0a6a14dc29c85170a32146c2ac854b0b361784079814307fe193a0a1c0c909fe13f435684f5087e0aac14e83f704d210dc0968295028604040aa865893eb27ec4fc89f513e527ee27e85010d56112415582a7047a27f44f549f989fa140435586a509fe1ab425186fb09fa140435586a5077a13fc35684a309ea131c30685190a6e140c35489f908da1a6c2378683089611144fb89f1064e0bec3c649f180c201cc318816113e127e627e85010d56140c35484ff0d5a13d437b878b05ee0bec4fb89f90bfa146430689fd13f61a9425183bd098d280615b89ff8b4616b24fec23b047a198c025864493f71bdc3c582fb13e527e627e85030d5213d42258445087e123c1aa834f06ba1a6c3518631064e02b41a249f783ce07a433180490c6127d627e85030d5213fc35682bb0d3611b437b82fb0f1527ce2248445071d27c61ae80aa93df193c03c813493db09a41fb84c709c2182c30f861c93d703fc32249e988960aac1548073016915e62bc818693cf15d42d4c5d90b511436286868e93cb13fc27e86ad0a021aac35284a30e85278e021800693c31cbc25f872693bf0a8c153821493bb0a9c151821293b71a8c20c865893b312943a689d90e5926b622282ab054604d23a1c70b09fa111415582a3135a1d0c09a864e8e871d0c27e844905560a9c15180b7042a03ec396868f017a19123a1c743024e1cb24d6c4fd088a0aac15382a30e5a04d43278007135a1d3410d868f13b308143b449ad89fa112415582a7135a008435280ff017e19124ebc2a3053a09724eac05d0611185e3c2832b0f39148e30b852293a70eac16e49d18f3a127c3b249cd89fa10a4226440b89f20ee4205843682af0a7421f815687ff2724099416582ca0ffc4e647038a021c0a08bc117000d270e14489c2939f05cc10849cd883a11324e3c41d139a271a191c2bb08020c8a249c503092527361fc83fb0591271e1b089c70899272e1e683d306f1272605d8006938f0bac19f49c58a3e179a4e1c18b0461270628c860c8bc714742f184368ea70aec1c746258c4e1892382c61f0b191c0e23084ce83e707cc13881730e0a1c0c15647518ea21d4c15649bf82ce03f422482ac8b6704bc107855b0c1e163a2a2c009000d14360b98271042503de0b380f689df151428685b305a103f60b380fc882f13dc20b84ee937b187c2ac49bb8c3e17ea03dc1c900f5173e31385ce8bdb185c2f649a78bea15124cbc0b902a91a7e15482a30052009c0e645b58bb216d22bfc9a70619142628480028af315bc2bc4553934a154a288c0030a1f144428745158afe0b4c28a85b68a5f186429745c58046001a2bbc6070b8911fe28a857682e3000c4cb817088f711fc23d869e93730bb423149b783a206224dac027000d26ce28084fd054e0a7425a84b7075a08c24d8c375000d26be060872c8af718642bd8186935b11242228029071d26ae10a81808adf185c2b7452d8c2e14b22c4c5f50b1126a618589a7800617144d2c6070a111b4e25786d29347267c15a45c78bb2171a4c9c9930b85268618582b9133f17042d1c6170b45267628084fd075212d24c8c9910f01266e0b789998006265e2b786170a09265618882b8932718642d74991892a1e0a4c7c3ab06f9263630c857a93170cac169498986b2079c22a848c930f112c22482d505f9) (q (ReplayFast.packedGroup 6 0x1c22482ab054e007c07f4535888a0aac151851d016e04ca28ec2ab054e112407d44558df60b8c3bb403388aa00ca097c269025d078e153829d0e721d5c3b4823103c505de22981768a3712842ed44e18a3614e2250c6270ac511be07a832f025d0fbe28184ff09fa0fbc23786e4806700cc37a44738a0213fc27e86e7095e1b72237c4710d150fbe28184fd07dd11b6281850108d613f437186490cce1af422b80350de90fbe23684730d110e5e28185010896112417f846284cf12944d740a78a0213f436284ff0d8e029c15382a3042627643484253856a083e4f3816e841b140c28081ad08c9078e1118078838307640c6412589fa140c36184ff0d8e0a8c15480a7039a1a1c2378749054e1ca4092876282ef00bc37a41258422081434840a7824a0094053817d03920492053c12500c205ac27e85010d8a13fc36385030d8613d405386bb06b211440bb868702e61a4425284630f1905de0f1846f04ce070424789bb0b09029e092806102d613f427f86c70a061b0c0bb802d009218cc0b081e906ba02ac29a85170b0a029c34881730d0e11bc13381c0814f13f40bb804b0c8e012431985010d8a13fc36384a5014d05de27e85010d8a13fc36382a7054605dc25282150d2105de092802500c205ac28084fd0d8a13fc363844905560a9c106863302ee194404083f704d205cc3488237041e02f4270420f82ba16ca0bbc12509fa13fc36385030d8601bc0bb420d89fa13fc36385030d8608340b98176841b13f422482ab054e1a4427080a78a0213f4362823709fe1b1c13185030d8607a40b08125004a05ac27a844505560a9c151829d078a029c05e86510266083c28b858d0c3a083412982950b32146430684c30952045c00386af016e07e411a807884a713f427f86c709ea0e5c32d8113022a1abc360825307d6137a1cbc4fd04fa0e5a107c50109fa1b1411b84ff0d8e098c28186c303d2058427a8597052a045c00386af022209f432d40a78a0213f436283c5046e13fc36382630a061b0c1ae81e902c20494030816b09ea10fc155829d041e163428b85350a92165c05380f1052a0214064813f02b2196a092c16b0a0213f436284ff0d8e140c3618449088a0aac15382a307de114422986bb0cca1284319812502c214740b9869104c604d4328858f01fe191c05e872b090e1ca22c7c237005a012c32383c5017a03d410787050a91147609284fd0a061b0c27f86c702ef1a1c2378792824b13f428086c50a061b0c1f784510d76114c33284a10c6613fc363844505560a8c252869102e605dc34381250a39128622582ab0552012405a43ef89fa111415582a307de128428ec1350ca10fbe1f7850d8a06140423244e181fe191a250c4fd09421a441f784ff0d8e140c361844b05560aa40b98177035e1a1c05a81250c6513062818501034e1192250c4fd09fe1b1c28086c5046e098c252816b09ea1284106858d0b1e145c28c860b0c42131c26084310936137a250c3ef0a0213f436284ff0d8e12942818465034e12744d9879e87e7089403c43ef89fa13fc36385010d8a12843c64397822e1aba197c5590c3e152218ec4530f190a4628d85fe824b04940de846f00c6020c38441578a0614043c6874d035e11aa0a1c4c705d2184409ec6010b750246010800680f3140c28084ff09fa13d422484450d5a1aa435580910d320d641e0845102ae01e434181e308de123c2fe85190b7204f40a182e8827b04f403084fd05221914048869908960aac154802d006202d4318413d89fa140c35480910d320d6428086ab08a213fc35680790d0611bc27a81e3091e17ec28b85850f2612943478267054e0a8c0e0816b043501e627e85030d52140435580910d32114427f86ad054e0a8c09e84a50d1e01e434d846d0f16086c281850102e611aa0a1c2af071d01e627e85010d560a44322823d02be024434c83c10a061aa41ac831d065e018403c80730c9e18c40f489f10a6a14dc29c85170a32146c2ac854b0b3617840a180f2865f0c7427e85010d5613fc356813d094a1a3c1488645047a140c35480910d3211441e083590896111415482a3064e0734157816b02e60ba433185bf03ce067c28f8582827b13f428086ab0522191411e85030d52024434c845107820d6427f86ad09ea112c2228793098e11b4308869b0a3616ec18e82e9027a0abc193431d89fa0a4432280910d3200b401889e90c610a4614881570892111415582a7071e03ec34f831b8172001a148c15709fa140c35485010d56024434c845109fe1ab4224844505560a9c151868308de1e2c3c984a50d1e0e3c10d80ff004606bc0be413d80c213f428186a90a021aac048869908a20f041ac84f5047a131c3068519027a057c29b864f00de18c40f480aa827b018427e85030d52140435580910d3211441e084ff0d5a13d44f6813d08da18c4039869a82af13f428086ab012213fc35686a50946055c16380270e85055e27f84fd0d5a140435586a50946140c35480910d3211442258445054e0a4434d832700c21e4c237868300e601e4318864f02ae08ec11b850d0cc50a4623682b10ee9024627e85010d56140c35484ff0d5a0cbc34d846d07de112c18d802d08920244180844f0a3a0abc27e85030d520cbc34d835509fe1ab423683f30a021aac27a82a705461964030831d0b96) (ReplayFast.packedGroup 6 0x13f436a868d01161c62097c1590282197a092c3b30db9045628084fd0969033e27f84fd054e0a74067410582ee19a207ec317064e1b1a078c23b047a19a4025864a81cb0d6422883c10285033e11a80cf0d5900ce01986be81b3076404d40a781b2029a067c4ff09fa11cc06786dc81c717942af40cf819e1cea065c7070e82049c39340b785760c9a052c0b9131d028e28f856c80cf0a8c05b8445055613f42818067026a194a033c0b709fe13f428186e50a021b8c22582ab05520a9c151829d00ce032405180b5137e18d432480a5014e0194376802f0cce1c2c2528695019603661f7870881970aa415181730399029627e85010a061b8c154829d05460a9c03380c9014626fc324844b055602dc05a863509fe1b9405284a3094a1b5c34a83230d7a11b401886ed00c6273c34440a589fa140c154829d05460a9c03380c9014626fc2c68648814713f4281802d01c61b5c065864909fe1b941fb82690146140437183c5047a036405e80a481b3057406c40cb80ce032428e40a380ce032428184fd089210fc15582a7053a04040aa865d020a1b7c05180ca81c7019c06484fd0a06111421f82ab053a038c08081550cba04141f286de81c713f428085030dc613fc3728067019209a41fb844905560a9c06580e1877a057411e80bf01b303d4197812a819703ec32440a389fa140c14e843f00ce032415581550cba03341b886da80cf02dc222844b064a028c05b850309fa0aa415180a7039a1a241f780670e11028e05180210196001c05c80bb0e3e049c39840cb8146008405b831b0e01028e28184fd0146145c06c86d70ab2038c06584fd0a060aac153844901fe192405e869508960aa405b80b50c6a1af423680e102e6018c34440e389fa140c22582a9055602dc05a863509fe1b941fb815d088a04bc0328125064e0aec35e84fd0a06112c15482ab016e02d431a8449054e03fc37880310c91036627e850308960aa415580b7016a18d42e8855909fe1b941fb815d0a021b8c22284a3077a0364097838900ca0abc193812481b3140c27e844905560a9c05f80d881c313f4281844b05520aac05b80b50c6a112415386ed0062036607f8648819713f4281844b05520aac05b80b50c6a028c28b85cb0ab213fc372826907ee0574222843f13e60abc15d80a700ca0d5c096831902021c341f280d8814713f428180a3014b277c34a40a38b2e15942a484ff09fa140c372826902ba02dc28086e309ea112c15582a9094a08dc0658649014610bc1dc83c10db61af439c80e101c6197403c8281052a053404280b10c6a029428184fd08920a9c14781e50142199c0a6804b0cba038407e40a589fa140c28086e301460f0435e83b90db610bc2a480cb0c9208dc2cb856509fe1b94134815d016e13d438080e101c6197403c8281052a05340f280a50cce012c37640a389fa140c28086e309fe1b9425280b70e160aac15384fd0a06140437185490196192422480e501f608dc27f86e5094a13d430584c30b2e1594134815d016e112c154812701461b6c07080e30cba01e41408145052a021405080f0814717742b284ff09fa140c37283f702ba02dc28086e309ea112c15582a9095e01e406f865d082a10dc0a38085014603c6058863481cb13f428085030dc613fc37284a50e59032e11b815d078a02f407840b789fe13f428186e50a021b8c03080b70c92057c1e2823d13be1a5406581150196099c27e850301ca197405b864902be111415582a30266040408b8263000e1adc30d811904fa148436f856308220522131c4ff09fa140c37285010dc6277c34a84a504c6099c27a8117000e1adc08c86df07d6135c26f40cb89fe13f428186e50a021b8c4ef8695094a099c072865d016e192411e83c500c213d4153829d0192032c03c82350952130c30585170ab2115432982219392088222ac15f07ee02f40974221888a0aac15181328423278439641e382be11ba089c60f0a95039628184fd09fe1b9428086e3054e0a8c14e811303c608d40728007004a08444ec869483c713f428184ff0dca1404371844b08920a9c15181e3000e26d4012801f04221a54252899d05fe1af40fcc4550f01078e14e843f0556044c0f1822f0b09044e27e8501096e01e427e85010a061b8c05b8649047a0f140af806109fe1b9422282ab054e0a8c29b8007004a007c1088695094a163c06481130266045632983f7017a04bc19780f08227032427f84fd0a061b941518537000e0a9c01282110d2a098c29a801f0a021b8c05b8649047a0f140af84f508960aac154814f016618d408980f10e461c3c378854b0442029428c85990529044e28184fd0a6e001c15182a7004a084434a80b70c9213fc37280bd0ca601d403b8113022a029c35b86df07de135c0fc893c8b1f1ce42c6c6fb01da1cb22c2c0bb02a914de05d843f05560a744cb4111888a0aac1518111026514d63b5850309fa0a9c151802504221d3c39782050d29078e0f182670635078e15382a3042a140c27e869509fe13f428186e50a021b8c25281e284cf13f428180b70c9213fc37285010dc6112422282a705460094013838f04361b5c13386948973057c07a80ab0a96183c29b40d987ba1b7a05bc51d0b0a140c27e85010dc6036429a80dd01b602dc32e86530db601e425c84af0e8a040c4eb86b68b0b))) (q (q (ReplayFast.packedGroup 6 0xbbc17b838f00661b643c6872d0e16030c22980630d2e19a40b9868a809f13fc27e82a3088a0aac017802100de04d432a8067013a14043738449054e1afc027805108a203ec0d7848b019501be016806706ba07a40b08043059613fc27e85010dce0184055853d0a72168430085e70b7e153403786bf08a20f04173406f805a010c27f84fd0a021b9c03384f505561124222843f053a0bbc17b838f0db20ef403a80330e361e343bb8453070619a421b804b0c960c6c11e812f01e500ce27f84fd0a021b9c03a82370ee612fc4ce8778805f010c27f84fd0a021b9c2248445054e0a8c0178061004a00cc35f806f0e5a020c176838f013f1b64045c4a700ed020e27f84fd0a021b9c03ac99d042101be27f84fd00c200cc35f82ab054e112407f864b013a010c28086e700ce11141108655017e1b641c782ed01060412019c4fd09fe0aac153844901fe192c28086e700ce00c404586fb046e1bc2017c4fd09fe0aac153844901fe192c0b58067088a0a8c09a80750caa02fc05e86d90d2e0e3c017806300ca1a2c3638173057619a42868032805f0abc27f84fd0a021b9c03382a7053a1bb4045802f0d7e19a415d81f3014d010e27f84fd0556112c224844505520a9c1518043016618dc03780ff026a192c32a8075017a01de10a869680eb1bfc378809f0e1d01be27f84fd00de1954030844b05520aac02180b30c6e1404373806708920a9c07f864b00ea01dc157808b0d7e0394017866901061c3c39282630e55039602186ef0de6098c37c408b878a0d740f4816108a200c405582e90a7a16842df407789fa13fc15582a7089203fc325844b088a0bfc1c786bf0db200c405f86f080eb13fc27e844b0892009c01282ff02ee07e435f406f89fe13f40378007004e01dc03a81430d1501be1558445054602ec099404389fe13f428086e700ce0aac2258449088a0a8c016806f089e114422986bf0cd2051417e804b0092010c325863702be08f41e2835d011602ac25c853b0a7a14e42f285a10c0216742f3854d01e603941ff808389fe13f415382a30caa02fc05e86d90d2e0aec10d81730105039627f84fd087e0a7415580c902b2197c27a844505461bf409a813f0282195414a8129086d022e27e84ff00ce1404373806f08a21afc2298669009218dc07281a501150396030806709fa13fc28086e700de114435f84530cd2012c32580e501e313fc27e82a705461cb410d87210d2e081c39140e589fe13f41558445054e0a8c09a821b00e3195405e869680df13fc27e85010dce039407880e5028a049417d814709fa13fc037863702c200b403885e50a7602a405580fd0c0a16842c185ff0c02184428086e709ea0674334804b035e192c1e28177098d03f6030806709fe13f427a844b088a1234247826301fa1dc20cec19d0306022a038c4fd09fe01bc31b80e5024a051401685010dce16040458183035a19a411d819c80df039409282fb028a00b427f84fd0a021b9c155844b055202c4024804700c219a4325823b02be0f1403889f30db2050c345806f0caa02fc0f180f504c2153c34b85e513ba16040b5819e828713f427f86c700ce11c43c98775046e1ca2038c4ff09fa140437383c500c21124222807300e21a2c32a82650286078e05f83f103c5051e01684ff09fa140437380670556112c2248445055210d4219835d06aa18dc36380b10092011c039807100c219a4325868b0caa08ec13281e3017e050a092c0e5028a019c27f84fd09ea112c21f87170efa098c092848d069e051a092c0e50f1a051401684ff09fa140437382a7054617fc30286010b42160c092864b009619a411d819f02d6079e393821b04161a5a092c54d0c221ba43be84ff09fa140437384f5089210fc11e83c5098a03cc2548399019204920a2c06709fe13f40f381e90cd2012431b40e5805a13fc27e85010dce019c27a86bf06b20f04072864b028a1e3438b877d0e4e08dc17485bd0bca180c131848d131207a433480450c6d098e27f84fd089610fc19a8146846f13fc27e8449088a0abc1c38142828b13f427f80e50c961404281846b035a011431b808b889610fc154829d0115039607280c909fe13f428086e70d7e0f040338359005a140c27a815f047a03cc2a785510bca168430985bf098e0ba4157814508d606bc0bbc4ff09fa14043738449088a0a9c151821b071e1a5c25386d8828b13fc27e85010dce13d411e86bf078200b407280c902be03cc03383590aa216842df82e70bce112c21f8717028a10dc1998147867e1b520a2c06709fe13f435f8359005a140437383c10192057c11e80f30aa216842df82e9055e13d42a785e50c26131c22484450702050a072c4ff09fa1afc01682ab087e0a740ac865f0a3a192c072878d0e2e051439a40e589fa13fc28e864b0d7e00b4281850108d606bc0bb84ff09fa1404373823d00ce13d42248445054e0a8c10d8697028e039439682af0182050a0bbc4fd09fe1474325843f053a0aac0ac865f0d7e00b40ab8733028a1c420a3c4ff09fa10fc14e82ab02b2197c105871f0e1e05160a0815b09fe13f428086e70782019c228835909ea1124222843f047a033436e83b30952131430686110c26183c30085e50bbe16ec2a7843705d203d41c282af02870e3c36c408b868a077c27f84fd0daa019c346847d09fe) (ReplayFast.packedGroup 6 0x52a054c161015100ce0b38032828300a4163407b804a01ea05ac169016902ce0b480b2816305a4058413f82c60562099c16302a904be281849081ff059c07f40f982ce03e207dc16701f5049628084ce822b1404266410d8a02132a082c4fd09e503d627e84f081e313fc27240e589fe138a053c295086e27142cf40798b2a0a5203bc2950b42167a03ac347087a0d02017c02f01e9019e02d8074805f140403b84fd096e019c08a83ad0722140c225843f067a01e4260846308ca0834082818b014e03940a382d30b5e18642e1802f027e001c15f837b07b6127c0a6402f85460a7400280bb025e0dcc12e82c9005e0c3c3c489d50e39039615182a70426112c21f833d09fe1e743b287190e961e443cc82070266137434940a78556112c21f82a9053a036404c8155016a02ec4da4079936601de4c8850100ce140c2318079020a03c405c8465098210fc22580e5068a001c0928027014e01da078c2a7053a08d40784105841a0e5a03bc2a9054607343c4871d00ee1c32078c43f089603941a28449076604140a3810d01e1041621f844b068a1e6c38c81330219039603c844b088a10fc153829d03b2032c11a80b902820cf407283e480f301e408241418a02019c281846508c6112c224837b13c6001c15f82fe80f3029c14e82a7046601e2092c44b0892278c0a040798eb21dbc3d2822500f1019e07a850109fa112c21f8083096a0e441d6833d136627440ab814705a616bc30c85c3024a04fc24f8763029a121c03341578556112c21f82a9054e0a740ec80d9031a02640aa80bb000e00fc0db802501690536389875f00ba0c3209fc76f09321e8a041c0a70105043609f850109fa04320a3c13306561c520a2c50b0005032e0ec819080f301e43ce85030a02112c21f833d0f1211ec30b80ca82872804167409f803a0ada045c4dd08e900be045802f09fe13f404f4141857a0bfa09fc50109fa04fc3698078827f12ac25886a08197032c25586a0826b007415c4125824a1e3a086c10d0d9504ce09a81330efd04d619883350ef504ce1968786825f111421f80bb07c9019e28184ff00ce134c368412980be0f7418640f581ea1e12092c49f0ec104660c481178006143c2be4111802a05b2082c29d054e08cc3bf87850f061d54082875a821b1a7425686c8820b13a41f9410185a603f600185af0c32141a07ac49f0eb503c605387a481cb053c04d40cf8c3217ca065c5150311029e24d849f0ed500be26d84d7005d027e04586cf09aa1b32045c4ff09fa1ac435a84d30d65020e3d284950f4501de15482a705460a743c287970ea20cb418a81bf0d0901d609c808f00062694298407382ba02fc11c80f480e30d9c1fd844c80df13ec24640638792108c1b0844c809f10dc28d814c8087000c2a9810c80670f3407d402f85460a9c2228449055613f427f8033071e00bc02186d9026a013c32a402f80de00bc04284ff09fa019c1558445054601c401680ad000e18dc031816103d20d7405486550a6604cc08b81110232189c08086b90cbe1b842b1827d0822052a038c2a7054613f427f8449006611141c786d90a021b9c04584fd09fe0aac153844901fe192c0198445071e1b6403782a30df61cb405f80ed0caa1ce4245813280df00cc00f802500dd018e01984ff09fa112422282a705460e3c36c8043009f030c03b404389fe13f42248033088a0e3c36c85010dce0a9c151808b0e5900ce01984ff09fa140437382ab0896112422282a9054e0a8c0118027005204d405a821b01fe195431b86970c9602f439686f1094e00c436c82bf0d7d00ce0038063008613fc27e85010dce0aac22482a7054600cc39682fb01fe192c027809e80c7010c27f84fd05561124153803305f603fc325804f0db202fc1108654809f0dcc05c8115019d00ce0198043805e021427f84fd0a021b9c033844b08920a9c1518043009e1b641de806308a2114c35f866906020124025802d028a18dc325816106ba02a411e85390c02153407a80c100ed018e27e84ff009e1b6428086e70f1a129c4ef8696809f018c021802f010a13fc27e85010dce019c225844908a2114c35f866906020aec15f8049005a051436380070c6e0d540b080a90a7a16842f3837306ea1b7437083e90815010e03384ff09fa140437380430d7e11440278029000e02ec03384ff09fa140437386bf08a20a8c14e825d0e821d8427f84fd0d7209543c7404385de010c0148007017613fc27e82ab0892111415382a301fe020c099821500e2192a031c78d09fe13f415382a30e4e08543b082090d2d010e27f84fd0a021b9c03382a9054e06dc3348453009d00be017804300c601cc17b82ed00df13fc27e82ab0892111415382a3043603fc0bb838f0d2e192c037872c80e7018c017804309fe13f428086e700ce112422282a9054e0a8c10d804f0d2e114c33481b705de012c078838f0c9601be06086d880c700bc27f84fd0a021b9c03386bf08a200cc027c78d0e8e13fc27e82a70546079a019c5010a06118a017c16b008613fc27e85010dce019c28182ab08960aa415382a3005e18dc05980b10042013c35f845102ae018c231803280c70b1403989aa809f13fc27e85010dce019c17782f7009200cc18e8668805f010c27f84fd0a021b9c03382ab08921114151802f004201bc09a8655009e)) (q (ReplayFast.packedGroup 6 0x12d22a4c0bb118d151e1c382bc8a8702e442e45418176231222cc4fb09f21162033c32d00cd14f605d88648a7705740af80c48a73017428845378932259a29ac499111914ce272832d0b922752298c5c907fd14ae24c88d48a53146c4004519802e1462292c0b9114d148621581328a3f06fc0b8451d81761fea28dc015002621aa273c4e70979146600d87ec8a2f08143fa4515892e220a289c8e1003221d2287c5790a190d1e00e83468a1b0064102816e882b0b8c20a421b843a086a120c19104820632273c4e70905142e02d80fc8a0f08ac0c84415882a12ba0dbc18d032209040db4505892e2462281c49711d5140624f87de89fb125c3e84477893221ba235c46b08ed10d6117818e8797127c424421385c60b3a09ac2e5086a0f2a028c01904160e1c063821302690136028804c8337066c1e584fd010513b6170841509d9135600780190f6d0f2e00c82e50336129a028c0f701f60f5c02841f1883a0f920d6c4d5035a06340c783cb03e113fe188833e80a7001417b805289fb08342ba41a983520862235c19f0ae510fe14d82a5035210fa1cec1ad031d0e3e21c843b071d0cce12180fa85ab0de41ce837c83e30b540f882d5066611aa1cec3f9071d0bce1ce82f305b50a36146810483e307c423544f587fa0392279c9cb01f513c60d6805287430bcc1d082da89a7017c0a6448f85ee0b6a107c2e3032a083a140c05d05010c760af831c88fb01742694413869a104a060c01d018106ce0eb818c82d3074c0b441b183660a940d840df8486037a239c3d508f90f2e1e5848e87a3093c239404b87ae012a0d0c18f0322068c0d083d089db0b8422944eb87821144130449387520df218ec3c50639117e22f849289d302e400281ad031e014c234824308e50c0e271830288270edc20981768493092409244e580b60532271c2db06c20b72161c023058512be00884ae89bf0cc42bf41db8b920c320eac1db03aa0862154c0270551119e1768466822306fc08844d78a46000a060c5a30ade0adc060816e848f090c0c7409586ca025211fc247047e063a26ac2f705b1134e196810080df07a41ae806e899f0f3c1e382da899b16a42f54213842616aa017c18f051208fc017430386060b6a0dcc1b902f507be0f784cd06620cd448d44cd92560cb448f44ad9192232c24388c687a3075c10c41ef908220ec195883c812b07bc04a80b082830f541e8814087930a3425642bf88360f2215cc313057e0ae2265c181048e05f2263c1c9004a112c1238180898b00840d2827089870f54092440188020ab2138c17d04e205fa260c1a7031d12fe0e3807b004a09cc0c044b9896e12f41e58124896710a408244af85c60ad2256c42901e9129e076803a894b06b40c643c9879201c2251c33106191246122812482d306840c6416782d2059c01081a50099058e0b4816305a7076404b421b81ae0b4c10d85b6830f088c0c3448f89660d52246c0b9075a0de223ec24d0e05037e06f80fa88f70f6412780fe88e70f6407d43eb87620b72017c02f07d50ba601782e880e300bc0384063805e018a226c02f138d05960178164855b00bc2264219805e0ab210bc219053e085a238c47f02dd083e00e820f056d0aae22d82ab08ed11be4d380d288db00a40be4455803e2722041c0190105114e00e82b488970724012817c888b008422244498292028c0bb4445834a05f2041c20b02dd00be041899d005d0e5e0c98396811f04e4047443f846a063a21bc1d10309047602d851080d704740358096830f045c0c34435859e084610885b68867002c288442f834a063220ac9ff059d0f961fc83e4882300a4162404b8096092c07f440b879e0f1c16b40fd81fa0b3a1ffc32b06110fee11f823487ef0c4415c830b06eb0dfc1ed837a83eb06bc17b837502fa0b640fa833287e702e445243ef86fe0dda155c1bd05550fae13881eb05590efe1b4849287670f4c07d439783fe05fa192c40106490e261b182d8870b069c0c64383848e06d21c0c025000d0dd60d782f708cd0dce00f800686e30bec18c433f8a120cfc2bb829486ab091408a4281865a0a041674347803621a2085c10b011d0af615e82b8852b0b7c14a434587b60d061c8837c867f0af415a433d801a0512199c363025d0cbe243845a8647008c028432185ba0b6c19482df13460c2218ec23d014d0c6e17682d8854f0654153431980460b1a180c35f05890bfe007851085fb0f6c18642ef85da0b6a174c027058e0b141e3840108990b461e58114857f267c18442bd8b46000a157c2e505a10aae0c9817c85530c841644295852a0b62153c00f02d90a8e2f1862a853b00a4164429586520c22147c02903010a0618482df061e0b12134c3150611099e19682d284cb09044e140e187e20382039c3bf00e5098e27c84c684c313e4262412d82ba04b2095c15d0255097627b84ea847313dc276423789f2130a055c161015503ce0af80f2846716842c842258b421582110c5e50ad505362c9814c8437164c2a342138b26150a108c5930a5508362ec852883f3183c2e941f38c3e175a0f3c6270ba9078e2fa8554839b17d42a0419f8c0e17ba0cec6190bd1062630c852482ef179c21b41738bc210da0acc5dd086d055e2ed843682ab167414a40038a0a000a0a6c5130005052e28380028293056c0a4414782b6) (ReplayFast.packedGroup 6 0x19c427c80d10cda021c317804501621984030823b08ae04b42ad80e3044a27040aa841304c2078433a84a9095619ac1e48680810f13e4337827d0206056c12f808706b619ac0ac89bd025a0284053823b04ca1982158c35302b226f4096806100ca0a1e058862e817f02f406186730aca12844de812d00c202d402382c30ce20d4c15883bb0e7a055a05ec0bd0c7a02fc33b40bd818602f431f404f82b60d440448419009d04fe143813e849f0f641278114896312c412e435d82be0f142f141e986ba07a218cc37f05be0c62079c0cd01e50a1613582850431121e00a81bf062a05162438144895b0d941f441df85420a5c0ef81ba86c30f541b08242881b065c3e443a18932215a1cec49911710ce610587ee84c7125413143019106081c44c42a592260c4c49441f3881a0d2c0f941e983d202a20f8c2a1054a0852075c41d07f20e2c19c8243073a0c02073c0e701d60f4c25641d393a602941d583a1083a07c427183e1048507160e281d3037511361af82e985f20b120f8c37903e20df215fc2c5063e0ba20bfc37902fe0afa190c17f06410c160bf8304867705fc19d402f82fe00ba0eac17f03a90ce60bf8338834305fc0d042e982fe0ba2038c17f00e1018e0bf8062873b05fc22642ad82fe2732121c17f055908660bf821881b70e7427880db04860eca15cc059057112b612180fe894f0cb44ea447581da0cf40e680c488d70f744d4410f87ba043a0bfc17f0932127c3d0446387520b6a134c05904d111860c98082888b0b1416f80fc84930ea416e417f8ece125c3b64141828211cc176824902fd10de18989a0885f063c0f6819087d307dc05a4305878e100c15641f3860a0fa40ac81f307bd08c60c6823084ef09dc0dd4401839206ea0bfc02902fd026604b85210131030600d8523032a030401d40c781da0034063438985ca03f219dc3f9078e106c15642bf857e0b1a164c05906260c2a15fc2c9057e0dea190c2c7058a0f1c20042f185e20e24231406b800a01aa17bc00d094d0ace1c28474854f005c28d41af807e06da0d4c03f0131058e0e0816303ba06ac0d441a593320a9a0b3c4c502ce069422281c3035d077611681dd03210aae0ad815f01a506be0d98218822f15f421b40dd80ba015440440d5822e26da03ec0ed01a9014e03e848f035e0374029429580ba137a000c001036a126424f896f0003000400e833b052a02ec22742958002007419d8499093e02ec46e414588d605b209cc5ab0b920a5206bc0d70289043e02d8139021e0512145c4b30969035e4d380d680f7059c03d425b8392060203ec1af05ee01f402941f587ba0c2a0f5c2f1025d075610c81d504b606ea0b2c259039606ea03ec3d108d101ee262842f034a11140c7817f03d60a2411f82188003000403e83210a7a02ec42f800503ea1ec4008828a80030c8403e800505560044000886910f207d43da40018556004400b80010642001403d816503ea067624f87ba82cb1ecc24783a9033901ee190807d10da222c3f987b908c20c441d482f505b60b7427182df06520c242e085a305660dfc1bb841d02ca0d0c056807a85570c84155833b10ed118624e8890870b127424f8982852b0c4402f829484e305fc1388214805f0e140d3817f005e05f2227c8d1092e2332197c847092e210a190c01b065e0a2e03e844f062202e405d8321117a152419f80590a3a112c46881a70936233c1d4828b05b50c8603e844f062202ec24e849f0ac2118446f80b901760ea416d832100b21ff422581a70515118624f80bb11ad113e05d8540865f006c2b6833b03690ad622788a88517112c2638461097612d4145823085570cec2b14295852a0ad20cfc31100be0c820cec869093a21c2067c0cf092a126c4a340cf9292125c4a2407d80fa067443b886910fa121c06783a91102125443f419d80fa14d423b819d090e126444a419d893a126406783a9112d033e188800505b60b7416f8329033e000418485c30b8206742f682aa80fb0cbc03e80cf0ad5113e24d88aa819f113c05d8475019e017c46784818936234223ac9410936250a067c01b0622121c0cf82df05b20ca418485c30b82033c2d185ed0902265423a838709a2251a227c0bb0622006c227855f07520b6c16f84ad033d15ae197807d062202ec45e855f11d2126c475407d865e239403e84cd925e125449641b59262125c496407d80360ea416d82df0eba113c002892b090e067c18783171012072422584c700fa02040c081f7009209cc10c81b5045a0682197c32f099904661118118843f087c11b419f800a067a2afc01b00be157a197c49f093a12642b6896f0176237c188801b0ad623641d4805905b61ff416f844b056a064c197456d893e127424c856300be0c442b5c01b06420ea44c24563893e12644b7419f856a16942d3819d033e0aaa266c49f099a158605d88be8abf0ea419044cd893e23bc00d833a865f133419743af832e0eba2acc26b0429155605d882e8aa7154c47e849d1211154e24c849511fd154624a88448a9f125c492454d893220da2a0c52b0a810ebe08b84368677017c27f433986760ce4156439f875e0cec16e41e380ae1fa2028c0ed00a106b60d6848e821f078c08742f5873e0bd416d44b389760a2c259454b873e0b6a2a3c01b0a8d076e02f832d09ca076a248c4bd0922)))) (q (q (ReplayFast.packedGroup 6 0x18e171819504a5013e24f849912a9012e24e8956808f0b7427182ac808b10741a1403d9372119c12682d105dd00ce00282c4806300c422180e4806309e413a827b0c9a00c41f684f50cf500c613c8275006200cc34080e50062011c13c8275007a19c413d864d04de19bc12f82a1080e100c1fe86730cee19ec1dd835302ba042426d81f3081e0ac433a8177010a08940518045025a195c03280930c5d011e13a827909ee1a04019c297020900c613a827904de19bc13d864d008e102401e867102ba097c15080310c5e00cc32b827d009618b4027806d04ea09e4137866f04f61934023843b087219c427b8681055a107c2128675024219e416682d70e7d013e21d840904f209bc13a866f053e0f041db867f0cf2045420d8425095219ec34084db04b9012e12f82a1044a028c096804500c202140584033808e10240ae8421085a10ac213867b0d0219d433c84db09ee09fc1a68413076e012a018c27504f209bc337827b0c9a011c204803d0ce2057414f825f06b600c4019863d0786013c32b8421085a10ac213867b0d0219d433c84db09ee09fc209804b8bc6012a027c43b081210e413e804f011219d415684230d0219e427b80cd0891013e0a38569094213840ab8293015100ce13d827904ea1934137866f007a19c414f803106b610240ae82a100c6195c043804f0ad200cc270867f03d202a433e81e508be1982031c43b08121084216842701be19ec34086790cda136c27b827f076e0a8c258404f86b610ec204843902ba0224043867509420ab421186810cf213dc1db8156806310ec016803101fe18f2025c2330c56095c24e825c808f040c0848657084219ea01ec03d01c9011613e8146807b09ec13c82750c9a09bc337829f04be0a8414b84390882101c20183fd0ce619ec08480450ab6157408984e1008e012c01e866f0c9a19ec08486770ce618f402780b501020014013812310c2219c1888862809f00b402480730cc1012e3268673008e19bc33d807f0c5e01943fb84db009d011e05e80ff009600b402386610c5e01941ab81e501550116096812b00ca02f4317803d808e03fa019c06304f209d401980450cea09bc337827d04f61934081815d04be159411089bd0c5604b409580a700de19c40388243080e100c339867700ca00f43174071879e0f5c05e406f80c609e413a827b0c9a028c01984f902ba0a841e0806d82ee0d6405f406384f209d401980450cea09bc337827d04f6193408182a107ce10c41f883f507da19dc339867b083a0cec121867907a60f3c31e8671019a08f40a48567022603cc01680310c5e02d403689b0806709e413782750cde09f413d864d02060a5c21e844700660fd41f686730cf601c41b5836906be19c4317867d0cea114404481470ad20a440378479009f04143404033869209e413782750cde09ec326810309f2057414f804f0942055c1e083b9078a19c433c863d06ce00cc03c8672809f0d24221866f04fa040c27c815d028e013c4de815907820ee4338867900c60db433a80890c5d013e337827d0206051c0a4834909f2097c096812b010e18f418e83c501de0d7405086130c5e0dbc1b6867d0ce2114413184ea808b09e413782750cde09f413d864d020613e40ae825f0542011433c8095009e155c4de86250942079c0a38085011218bc059802d016e19dc1de80e102b218f41a680470ce102de13c826f04ea19bc13e827b0c9a040c19d83050cf6109434084db04720cc41ef409584ea09e4022867904f619341f880d1078e19da027c27504f2011433c826f0cde09f413d864d020613e40ae829f04be04ac04a8677017a0ef40198087019200f4027862e812b09d413c80450cf213e414f833b060a19ec2128681012a0f1431e83a70065025613c826f04ea19bc26d827d04f61934081825f0542038c0618238808b09e413782750cde09f413d864d020613e40ae829f04be0a841dc80450aca128405189bd01ea04b4209815700c219c41a8834f069618bc33e8673016a025420380b681eb0a8414f827504f209ec326826f0cde040c13e80450ace07e41dc829707e219dc068843b07a60f3c31e8671019a0b341cd84a9095603d434040d184f209d413d864d07da19ec1f380d1048501161dc84f902ba051c0a4808501120324066862f0c7a02cc022802d008e19843388457069a0b34173813d02e60fc41d9867681c70574314862b137a08842f1812d028e0d440308085050d034613c826f04ea19bc13e827b0c9a040c20d841f0cf21a0425580e3082e18ac110814901920344066866d066618f2071c27904ea0a84061c479017f04bc33e40a7881210a420e84230d0219ec33c84db0956097203cc0c904f209bc13a866f04fa05242b289bd014612841a4827b0c9a057412f83f5025a0194317836f06da0d9433e86710cea13ec20981570cf20f041e1867f0c7a0eb4127403d84be15944de812d00c2028c250827904ea030c1bf80bd053e0a8403c80fb01fe011c01e86710776029c0bb84fb0cfa0dbc24580bf080e0c6419340a784f209d4150834906a60d64339867d012b101c1df8371064d01e622383d907ae0f3405a867f0ce219e402284f90cc2104c11d867500f202540f0866a810f19bc13e810302b60a7c12f82a10292051c064808501f603dc1e88033088e0ed41eb867f0cf2) (q (ReplayFast.packedGroup 6 0x25240e8808a822f017401e80d5056503ae064806f80ba01bc01e40a19232125c48b4047810a011a037c06f070a074408c409f813e025413788ab092e229a04fc03d013e0284197805d016603341d780cf927e125c4a140cd926e125c49a40b38a06239a050c09f007a06ac02e849f0932061c479819712e9027e04383a9007a123c042809f04460cbc02e806d09fe245447081170f89027e043809f065e021c042809f007a017406a893909fe245204fc085007a06ac02e80d501de13fc048c49912f1022e19885c90bf20334054404b893a0e8201ec04b007a021c1d4824905b6138c04484bd096a08ac261408988520d0a043c065019d01b649e84971275011e1d4806d07b60ddc267838d008e1242036c14d0b920ea42bf830b06520c3c075829d03c205040a4404b8096154c02e814d0b920ea405180bb05ba0844194812900d9014e0a6857f0b560f6c1f7809e808b127c13a403d808a022404580450122014c418890111ea14e404282ed082217c418788fd010e00f2048c053011613fc02e8830811723e4029c04500a6022601780a7012a13040d3818d051210fc11a82450111021e242808a80a70114043805304c602cc0f24087812201140ae8087120620cc05088c0810f00a4043409183ce024427f805d023d0246022809100b201743f28173804a2722048c4ff03cd014e029809082bb02ec0518262821707b4085413f803a146209cc05902b9038e02e80e281bf004406f4131893e240c0988211093a24341d4819f120904c64e480a704c101160228139010a04c209cc2ef0089045602f810f87ba15fa022c095008901b613a8900808b011403682110096154c1d4810f1206241c14a83db120a00041be410f80be0f7408a8255021e09e42bf4115852a23ea036c0bb0146154a025c54d10610116022808504bd01160368211012a012c02281150272211c24e885a8273017c24d84ff10a104561e588388097012c022c3a90492138c022404b8096045409f84e5027212744bf413f80be04fc49e411587ba045412a810f052a017c459813f89ca000409f411587ba139414a8238809704540258918822b0f7408a8255021e0a544564115852a2452022c04502e60d0a050c255021d01b617980bb0146001c04a80a1074606b4036811505e101b6121806d005509e6198889a84eb1264485426f893e126445d41ab893e126442c4115822a0d540d5818e84cb08141804263893e098624e890c84bf0bbc098c31b07460d0c1b1803c80db02ec21c813107c201b212ec00d0f8500de076803684af017c108425390160dcc3e4424f8b6a171c0a1c32b07fe050c167424d92520004487424b86260cfa123c47f027d08f60a685c906260b241ba82bc8477017402a881482bf06f40af4239827224e2049c3a90926024c1bc8447008a102a078c0f11241078e02f805b03c508ce00587a9001a1fb2116c01d09a9051618b8015037e05120dbc05b01a905ce1d2838f06ed045e0ca82ff022d050e18782df006503061718213018216b2057c32b020101261718142807f07740e080cb03b208bc0858099036e00fc02480ad015e001c019832502e5089619584ec8287050c167837f0b620dec2bb82fc820304040fbc3450afd07ae1d681ea835f0b4c0ec81c103ee06bc0034221829a14c2108c44f0413127c24c88dc840f234c24f88c283f30c4425341f58f820dcc3fd409587560252039c1f500e6233a0fac49d090107ce2ba811083d702e4246822f06fa12f420f83e4812b02e404a80a483d314ac46241e7893e24120f2c49f1139054e24f88b681f3272c07c4149871a0522073c0b9074e054c07341e187160bac16041df9262137449441d38172039a0d2c0231391066614784cb0ab102d61e380b482ef090c1c682a882e70014163416187fe264c4c5413f8b9204fa0afc00f0349002e009801500161eca0aec05f00ba1f8a0adc05f08d5023e19a808e82b320440abc4971025055624f882881e701740794149808e12d20a3c509029a15dc09fc5ab07ed04f60e581de8257214c4ad832d12d1042e14d812a81ef042c07b40f1892a248a018c03101e104be2b8812d83120bda095c1f7013104862a88842811f016c047411f905a017c41a411385d6152a085c24b048d042624c849d12bd040e10e84e681cb03940d04071801e065403840ff80be07d207ec0170571019624e806481f70a0c1fd407b804201ea07ac4bb084a12da01dc2e5033200ec15740e18032006c29440c381c2030c19c87fe81e70cb407e4063803a018a077c49912a503ae1d482d681cb08b4115821881c70cc408580a881c3030c10482070fd9037e171832b01f9036e056809881a3003423a408785da021a066c4d90905030e4018517102102fe01382be817b001411780b081670fac1d880a7091a029407580b2816f10bc0c8823f050902d61c68242810f0b6c16c844d010d02ce26783030172074a01cc15f02c2003429d8039031214fa058c0e908f612ea055c01b00221ed4008801b033902a602e84a2814f0014051c3a901430df404ac37905ba138c20e83f9099e090a049c3a905a9022623481eb08c9021e2118320810b0bb4231407f85ca0bda03cc2fb00460dc406d80068077084401d4073893a126446d40718af205ba037c49d073901b608f813f0245019624f84991309) (ReplayFast.packedGroup 6 0x77401580590a2215d40ec81c1017e064c2528111007e24cc49c8913054a0892015c09300c2021c00e80b90176002c0ee802b038202fc01889288057021c03081dd038201e405f401d810e0104005801d008e014c01588a3000e15144068939065602bc02f806b119100ae04980870382064c020800b012a0c4404d802b06e600b443e87cd05c604b4257402d8622002c2a28007010e0cac057841500be01ac0fa402b800e0764005880f0056089401684a504a5026e18888a50ff20cac1b984150f7902560058545000e021c0208915113e201c195810100d6095a029c047003a016404980150016014c11e891280a70164049801500c2002c0ec8007038200ac0c984a50222091c0924047801606d2018c1d903821294495890f03260514493401d8126021c020800b03ba26d4018801d0ff2203c40981d903820cac28385c5101a1fbc27987ab017e03b409a880b01d213d410b80c310221374321401d80b226d402080471146076406585c5043a007409b809a808f016400a81c1032626640884031936a002c4948809001621dc0238093010e01040df85c501ee085c49687c70416077c07680310c85011e04380411141007643d81210f95002e24f800b0176084404380b90126077406b81d90382064c137804701b608b400e805f00a5011e0438093001602ec05c80d7042207040c981dd008e02fc04a805f0a22266c2ba820502da1fdc0df889281af002c05d80b90126021c0ee81d90196070401f84a5043a064c0b180bf039606ec128826503fa161c2b781330a1a04fa029c265133500763eb894b111e0b8c097400b893e024c0058373010e171400e8041012a09bc0ec800701961294081821d035e0ca409b805300b2209440c88230262208200ec01d002a206204ac09312d620744a581d9038212944b48193028a2592005c49f0015014e0fb80d68017158c005832b0129002e04385630162002c02985450202017c02c8007042201ac40c87ad023e208a035c1d900d605940b181af022e046c1a04053916e1efc457832b023e22d2005c0930ac626d4029832b0015014e3ed882503820164219805312f5002e2b189b50016040402c8140825f04bc2864141893220a2096c12d0b4904fe00787ba826705bc0c981c082630c4411240d9802a00643fb40bf83b2026425683e9017e0362092c807121e245448984871221048e24f89608137026c04b84ad03190486076846f067901f6277807c820707742838191035208c205fc43d026502d605c8102816302e4058406b83b2059403581c502a2090410c401f839e064c00f40b380be0cac05a4093812602ca05ac0a7020101e603c803e804f009c05d817f071602d41be83e302ee0c7c17440b5874a02d405f411f8622105208bc1af019604dc10d40e983b2058c12c8277024502f60098872808307ac24583ad045e10d405e804101d102f61d680bc816b0be405a4103875a0df2058c22f075a02c2053c05f014705342db85c90285024e24f849911e5021609284b908760a32037c3350a15014e0c981f2809709640dd403d80ba01643f34001807a021c1d482db073e092414583d500a6028c0258085049a013c000853680a700f404383a905b6029c124839f05160f54029804b08e613241384053807a021c124832907520e7c14582db07aa012c042806f014e2724108805f022e014c087809280a7045c01e80870146092419483a9073e0a2c16d83d50096021403780a71392084402f82df093e040c000805311e1045e01e80870146092419483a9073e0a2c16d83d50096021403780a71392084408b84d30b9204a403680011231045e01e808704920ca41d4839f05160b6c1ea83610096021403784730382123c05389c90422017c16f849f0262134c2e485ab0afe0c241ed830f06ee0dfc20282b701021f4c0af88ec8127024c48c4113802e004c43a404b8922012c09240d1824e0342081c9511032134c2e48268809b009412d401f86e6007c05680bb009a0a6404c40ef862224f2075c0170479038600b843681531f0c3da80830f9d029624f897e8127092c409404b8532041201ec0a5009600f404940a5814a00f405480eb01c2243a075c03d0ac5038649480010145035602a881c814b00f405240a992e2125c4b640a5893612544b7409f88aa207204ac4991301024e266803d0123127c24e89708117127c426408981121ed400788688113006412e400b8466002c00780190f4d00f604383a9007a0b742718089091e0bd4248406f80de144c24f88ed0032221a037c01d003611dc1a3403d810e012c01e806f093e02ac3e2800d10e901be05587d3001a221a025c3a9010a044c27182dd01121242023c2a701c204fc3f8403d809601bc04f803d03060244023805900be1f9c2aa81c906e6024c042846d051e07c41c140478122027c02580470115024603781aa809701bc090806f0095022e037883909fe20fa037c03d011601bc1d48095014a024445240a5812a0ea40a9809183a20cc402e853901aa17dc081406f80de02941ed805d029a172405482b280df022c03782b48117024401e808b013e0ea402e8539008e17dc07589150662074408180d481d7017427f806c8123022c01e809f0122017411180d5008e03ba048c05d09fe017411180d50121022e01e80eb00ba053408b82291282))) (q (q (ReplayFast.packedGroup 6 0x34001884f09ca0cd44b185b70426029c4a64003801a0264002802f03b2016c0c0804d037a25dc40f82550005016e0ec8099000a00bc04a80c903fe023440f840101f602da01cc0390142126403d849d0fb900e60058099012a0b94034800b013a03b424c80a3032601fc0478527041a148c02d805f039a269c2c485eb0b5a117422d8459055e0b3c1a7839500720e4c100820303f608dc06982ab0c12185409d85cf00ee122419b4039801a02540768039018e03141f88107077a178c0fe8613043d028e225882680e701cc00e809b008a028604c800a813f008c03a4045808a01d204ec095000a015c0468397011d01d600e809b00ea002c04c808680f701ec0054073817601ca04dc001013623dc4718001013203c204dc0450002024c0848099800a00bc0b4809102fa06042658099052e09ac0dd818b0972021407a8104813305a407240978026024a016c001005a019c00a80bb0422006424f84990082029c4c0402d80ce000401680cf0176084400c80a70081025605c826f0a4a125c455404b838e012a048c1c701c9023e17b800d09ad023602b80d08117068c11f817a80c7065418882e308a6018c2d281fb0af501f6195811480d30e64113807c8007049c00140438002206a001c0570006010c296813700d2027404b4089803a024a040c05d01a9007603c816b0002002c016816b0016007203cc04500eb23f424b890080930c442354033891a0eb405a80e703a6053c1f2401b81b200ca00bc49f1055004e00b8013004621fa00bc01309321452009c0130ac601e2009c0810026012403c8001002a005c00d849f00ce082401bc97d00be0c4411089808037006c033401783920094000844b006e064c200849f002a08240e78981030a017c2be824f000d004e04080790026000400a8017093e25f200bc01702aa016418a8221093e2602009c0130052000424f80750029004e0098154809305cc0448079010202ec24f804900cd022601489c880eb20a403a89808103126403cc1b50116022403c89171276251c466801b0622056a03cc0790112022c0e480250a0a0134263821504e602041878547092e017c468408b82e601e2044c07903920094000818308960a3c01b84c70326100410a81cf097e04f405689b5139206142be898d008200b412b814b049e00343e640798002022403c808b102224b4490891700b20c4c110893e81170104044815900b201b418a854700cd0226000808912422044009892d005201d449f40898002153c014804102b2033c00980748107008c01a407982261fbc00d8806802f005c40b801b0fe9005e00b8013110901d602c832b04420c3c222406f893e00043ea406b80c201ba033c04f01410126029882880230044024405583c604e40f4405380b203aa020c563036900fe02c80e0806f00a40cc400f83560cba005c00b001e024a019c0bd1009003e019800f003200d628a887e8067003c00c80238932019a007c00f065e06ac007c037004600d44898031001e00cc494832d0afe11f407983db07220b7c170837d09d224ca01ac023006e00c40078035006605342e481f9036900ce02d803301b900d6018890f123200d4196857f029a0f742e4821104d211544034037806e127c01882cb12d204ac02e8101017600fc4494037806e127c24c800f0062010402d805d00aa027c1084041829a17240fc896e806f1264011894f0062003c0118035093e221c0a5852f029a1724288858b0aea127c10280411032115401b403580b608ec019c4550421008e0078033004620f40188841034a02cc41740238046069400740238062084402d8033001e0b2c0f780230a2205340a585750b6e17242978281006a24b42308876806700cc0078053034a00c4108805f093201e442a4053811600ce0188563065a01740198053042100ce29981db08fa03cc18783db07220b7c019837c806b0b3c16f8323013a02340e7818c801f00d40448035001e00640ce403580d600d4197406f89fa1f3a01ac031006a06d4035c1ab0062158c01ac035065a0174029c0bb0201010602a851e806b01040448211006a00c402087af107a017c029883901be2102029c041006220f402f8079108100d60188041006a13942e4805300de24ac029c4e50b9216dc03a80530fa201ac48c40758f8e01ac4874035808200c427285c9011e00d4495806f80a6250a01ac031023a15d402d82cb066a01bc03a8389042e024401a80a3020100d616f892710ee082c0418193006a11a423d86408123016c03c892c811f016c3e387cd00f3028c057406b866a084a033c49f1131018624c85008083127c0204053865a04a2020c041008f006409f40418082126444c4041808206ac02e805b03d101060d58031007f05342e4814b0a5e14442c58575006f0844102850d032606340c781cf043a07f401b822f007e019c07188b6807f25ac04788b0806f127404880e3130500c6000801d005b249424b89208057127c444401d8002005624c81228017011c00e80bb0422017c00a8093010e02e4002800b03ba07640e085070132064c0858219013a00b401580db039602240dd84d30a22052c13685c90aea062404080a9061e266c01b80ff060100ae02f88130fde00ac407402d80be0fcc2a188ab00570cac00c810e802b024c00a8061003a02e405d800b010e) (ReplayFast.packedGroup 5 0x401088a7127e0cac00489170182002c0034009806e00cc0434005800a126401080310002000c0208497010e22ac44180b5070e082c1ed820f007e0072002c0870932008401880010006010403384971156220c01b8019041600cc3e8800f032a11c40084001800a000c01080410002019c0048499002a127c00f8829001a25f40318060801300140338041001201b418880cf00022484020832b001610540034009892e24f424b80050042019c020831100120164409800d0fa201444414009800a019c0048039008100160018021000a126424f822304ca01c401b87de800b009424b8009008200044908023000600840438001004a125c49080350012032402080130306017c02c821102b200dc0038027008a001407681b1019a04d401d82e5060e0e4431c863b057600b2012c035004201040008925128e021c012805f00b208444098037004e1f440cd8936804b002402080238086033a010c09700050046196805d0b6e17241338011061900760038157092e00343e84007800e1f3a005c0590055001e00688108007001c03c8089003a00a4010800b03820004001400b80460a5c0448079007a069c012818b001600bc0434025811200a403c8023052e00040108025003a012c04380b1017e000a011c023007a01e404481690432075c0dd82830341008e01e8079011205a4011403d811200f40bc808900f2068c0dc8240807b01e4045808880070104033806b001e02ac01e832d000500f600a8039123900be07a8105096d0076044802f00f200f40b3801d00aa076400381c102ea06ec0658283017e08bc043403d803a01e40d184c70382015200ec079003a01240b9803c809305a40ec804b0116075200ec079003a021a01ec049007a0204426404980b201743f5803d893e037401e883c80570c4c195816101fa0e441bf802c80230e441ed802a80130024003400380060042022c00301f1010e00180ae8073000c0a3403780061712017c003070100b600183788057000c1be40078006001a011c175038e06cc10c401f8006014a00ec1c3012100360018372801702140864005832a1032001c0030026024c002800b005a00d2005c005017608440da80050006004c1a3800100be033c005892500922472005c05f000a000c0098347044201f407740058006004c04980050016127c0118019005a126401b8562801702ec108400581760004103849f000602540028019040a00040058043044603244ae8959036e017c28780710232212c00f806e8017000402b8171037e256a002c0010055000e00e809b00ea011404f80730072127403d8005001600bc04c89730fb2)) (q (ReplayFast.packedGroup 2 0x24020800b0002001c24e801f002d002e00080210012001c001803100820034005849d00c6127c3f0400b8002001c24e80a480030004005800d0065002e0048001000e0104246837f016a0f6c01f800502a900260008007001200dc01980648013013c0034001800e000413740078106000c02080050062) (ReplayFast.packedGroup 1 0x2003c0018031004201040088005000e006443f4007808201740a6400380620084020801100ba000c009849f029a011c006801a8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16475 : (runProg 6 (evenMask 217) (s16475,get4 s16475 0) p16475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h67 h69 h74 h85 h89 h105 h117 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s16475 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6949,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1310,(R u112 Z2385 112),Z3830⟩,⟨⟨(R Z298 u69 69),(R (R Z7246 u74 74) u89 89),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1578 32),(R (R Z2808 u51 51) u53 53),Z5442⟩,⟨⟨Z618,(R (R Z7587 u89 89) u125 125),Z618,Z618⟩,Z1869,(R u112 (R u96 Z3309 96) 112),Z6040⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R (R Z7850 u119 119) u122 122) u125 125),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2153,Z3514,(R Z6592 u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7026 u125 125),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1373,(R u112 Z2431 112),Z3876⟩,⟨⟨Z356,(R (R Z7345 u89 89) u101 101),Z356,Z356⟩,(R u96 Z1649 96),(R u57 Z2947 57),Z5684⟩,⟨⟨(R Z668 u69 69),(R (R Z7702 u89 89) u122 122),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1968,Z3341,(R Z6180 u74 74)⟩,⟨Z1016,Z2224,Z3620,(R (R Z6706 u122 122) u125 125)⟩⟩,⟨⟨⟨Z181,(R (R Z7124 u89 89) u119 119),Z181,Z181⟩,(R u96 Z1444 96),(R u112 Z2477 112),Z4983⟩,⟨⟨Z475,Z7413,Z475,Z475⟩,(R (R Z1759 u97 97) u114 114),Z3074,Z5810⟩,⟨⟨Z742,(R (R Z7728 u89 89) u119 119),Z742,Z742⟩,(R (R Z2026 u101 101) u119 119),Z3417,Z6328⟩,⟨Z1121,(R u48 Z2259 48),Z3661,(R Z6782 u89 89)⟩⟩,⟨⟨⟨Z247,(R Z7192 u74 74),Z247,Z247⟩,(R u32 Z1531 32),Z2674,Z5314⟩,⟨⟨Z545,(R Z7512 u89 89),Z545,Z545⟩,Z1821,Z3184,Z5868⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7795 u122 122) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2061 112),Z3458,(R Z6512 u89 89)⟩,⟨(R u32 Z1206 32),(R u105 Z2328 105),Z3761,(R Z6883 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6984 u89 89) u101 101),Z35,Z35⟩,Z1317,Z2401,Z3858⟩,⟨⟨Z309,(R (R Z7264 u74 74) u125 125),Z309,Z309⟩,(R u96 Z1603 96),Z2847,Z5505⟩,⟨⟨Z628,(R Z7630 u122 122),Z628,Z628⟩,(R (R Z1894 u33 33) u53 53),Z3321,(R Z6084 u118 118)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2162,Z3559,(R (R Z6628 u101 101) u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7035 u122 122) u125 125),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1380,(R u112 Z2435 112),Z3882⟩,⟨⟨Z378,(R Z7351 u89 89),Z378,Z378⟩,(R u96 Z1656 96),Z2999,Z5704⟩,⟨⟨Z690,(R (R (R Z7707 u89 89) u101 101) u118 118),Z690,Z690⟩,Z1977,Z3357,(R (R Z6216 u74 74) u118 118)⟩,⟨Z1022,(R u105 Z2229 105),Z3639,Z6717⟩⟩,⟨⟨⟨Z186,(R Z7136 u125 125),Z186,Z186⟩,(R u96 Z1452 96),(R u112 Z2482 112),Z5053⟩,⟨⟨Z512,(R (R Z7439 u89 89) u118 118),Z512,Z512⟩,(R (R Z1763 u97 97) u114 114),Z3087,Z5825⟩,⟨⟨Z747,(R (R Z7732 u89 89) u125 125),Z747,Z747⟩,Z2030,Z3433,(R Z6384 u118 118)⟩,⟨(R u85 Z1127 85),(R u112 Z2273 112),Z3670,(R Z6833 u89 89)⟩⟩,⟨⟨⟨Z268,(R (R Z7204 u74 74) u89 89),Z268,Z268⟩,(R u32 Z1535 32),(R (R Z2678 u114 114) u115 115),Z5417⟩,⟨⟨(R Z562 u67 67),(R Z7520 u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1844,Z3222,Z5930⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7811 u101 101) u118 118) u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2070 112),Z3464,(R (R Z6524 u89 89) u122 122)⟩,⟨(R u32 Z1221 32),(R u48 Z2350 48),Z3794,(R Z6893 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6989 u89 89) u122 122),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1354 u74 74) u89 89),(R u48 Z2405 48),Z3862⟩,⟨⟨Z334,(R Z7281 u74 74),Z334,Z334⟩,(R u32 Z1633 32),(R (R Z2890 u118 118) u119 119),Z5624⟩,⟨⟨Z645,(R Z7691 u89 89),Z645,Z645⟩,Z1930,Z3326,Z6116⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2189,Z3596,(R (R Z6676 u118 118) u119 119)⟩⟩,⟨⟨⟨Z159,(R Z7096 u89 89),Z159,Z159⟩,(R Z1407 u89 89),(R u48 Z2461 48),Z4848⟩,⟨⟨Z403,(R (R Z7376 u101 101) u125 125),Z403,Z403⟩,Z1723,Z3018,Z5727⟩,⟨⟨Z706,(R (R (R Z7711 u89 89) u101 101) u125 125),Z706,Z706⟩,Z1993,Z3385,Z6236⟩,⟨Z1038,Z2235,Z3645,(R Z6749 u74 74)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7165 u118 118),(R Z190 u67 67),(R Z190 u67 67)⟩,Z1466,Z2645,Z5164⟩,⟨⟨Z531,(R (R Z7443 u89 89) u125 125),Z531,Z531⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u57 Z3106 57),Z5833⟩,⟨⟨Z764,(R (R Z7762 u118 118) u125 125),Z764,Z764⟩,(R u48 Z2039 48),Z3439,(R Z6398 u125 125)⟩,⟨Z1167,(R u112 Z2280 112),Z3708,(R (R Z6838 u89 89) u125 125)⟩⟩,⟨⟨⟨Z288,(R Z7213 u74 74),Z288,Z288⟩,(R u96 Z1556 96),Z2750,Z5433⟩,⟨⟨Z588,(R (R Z7560 u118 118) u125 125),Z588,Z588⟩,Z1850,(R Z3260 u125 125),(R Z5964 u74 74)⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7817 u101 101) u125 125),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u105 Z2110 105),Z3489,Z6536⟩,⟨(R u96 Z1236 96),(R u48 Z2361 48),Z3816,(R Z6907 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7000 u125 125),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1358 u74 74) u89 89) u122 122),(R u48 Z2410 48),Z3868⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z7291 u74 74) u122 122) u125 125),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1644 96),(R u57 (R u49 Z2902 49) 57),Z5671⟩,⟨⟨Z651,(R (R Z7696 u89 89) u125 125),Z651,Z651⟩,Z1946,Z3333,(R Z6156 u119 119)⟩,⟨Z999,Z2209,Z3616,(R (R Z6692 u119 119) u122 122)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z7118 u89 89),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u32 Z1430 32),(R u112 Z2472 112),Z4942⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R Z7395 u122 122),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,(R (R Z1737 u33 33) u50 50),(R Z3048 u121 121),Z5752⟩,⟨⟨Z735,(R (R (R Z7723 u89 89) u118 118) u119 119),Z735,Z735⟩,Z2010,Z3395,(R Z6284 u122 122)⟩,⟨(R u117 (R u85 Z1072 85) 117),(R u48 Z2248 48),Z3654,(R Z6758 u74 74)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7171 u122 122) u125 125),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u85 Z1500 85),(R (R Z2650 u50 50) u51 51),Z5257⟩,⟨⟨Z539,(R (R Z7485 u119 119) u125 125),Z539,Z539⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R u57 Z3117 57),Z5852⟩,⟨⟨Z775,(R (R Z7775 u101 101) u125 125),Z775,Z775⟩,(R u48 Z2047 48),Z3452,(R Z6448 u125 125)⟩,⟨(R u85 Z1186 85),(R u112 Z2287 112),Z3756,Z6872⟩⟩,⟨⟨⟨Z293,(R (R Z7242 u74 74) u89 89),Z293,Z293⟩,(R u96 Z1560 96),Z2795,Z5437⟩,⟨⟨(R Z613 u74 74),(R (R Z7583 u89 89) u118 118),(R Z613 u74 74),(R Z613 u74 74)⟩,Z1856,(R u48 (R u32 Z3283 32) 48),(R Z6016 u119 119)⟩,⟨⟨Z926,(R (R (R Z7843 u118 118) u119 119) u122 122),Z926,Z926⟩,(R (R u105 (R Z2133 u97 97) 105) u121 121),Z3498,Z6564⟩,⟨Z1255,(R u112 Z2375 112),Z3825,(R Z6921 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R Z6956 u122 122),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,Z1313,(R u112 Z2386 112),Z3831⟩,⟨⟨Z299,(R (R (R Z7247 u74 74) u89 89) u125 125),Z299,Z299⟩,(R u96 Z1599 96),(R (R Z2813 u51 51) u53 53),Z5453⟩,⟨⟨Z621,(R Z7596 u125 125),Z621,Z621⟩,Z1870,(R u112 (R u96 Z3310 96) 112),Z6046⟩,⟨⟨Z936,(R (R Z7851 u119 119) u125 125),Z936,Z936⟩,Z2154,Z3515,Z6596⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7030 u118 118) u125 125),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1374,(R u112 Z2432 112),Z3877⟩,⟨⟨Z357,(R (R Z7348 u89 89) u118 118),Z357,Z357⟩,(R u96 Z1651 96),Z2958,Z5686⟩,⟨⟨(R Z669 u69 69),(R Z7703 u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1972 u101 101),Z3351,(R (R Z6192 u74 74) u89 89)⟩,⟨Z1017,(R u105 Z2226 105),Z3632,(R (R Z6708 u122 122) u125 125)⟩⟩,⟨⟨⟨Z183,(R (R Z7125 u89 89) u122 122),Z183,Z183⟩,(R u96 Z1445 96),(R u112 Z2478 112),Z4989⟩,⟨⟨Z478,(R Z7435 u89 89),Z478,Z478⟩,(R Z1760 u97 97),Z3075,Z5813⟩,⟨⟨Z743,(R (R (R Z7729 u89 89) u119 119) u125 125),Z743,Z743⟩,(R (R Z2027 u101 101) u119 119),Z3420,(R Z6340 u122 122)⟩,⟨(R u85 Z1122 85),(R u48 Z2260 48),Z3663,(R Z6795 u89 89)⟩⟩,⟨⟨⟨Z261,(R (R Z7194 u74 74) u101 101),Z261,Z261⟩,(R u32 Z1532 32),(R (R Z2675 u114 114) u115 115),Z5362⟩,⟨⟨Z548,(R Z7513 u89 89),Z548,Z548⟩,Z1822,(R (R (R Z3205 u118 118) u122 122) u125 125),Z5870⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7806 u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2064 112),Z3460,(R (R Z6516 u89 89) u118 118)⟩,⟨(R u32 Z1216 32),(R u105 Z2334 105),Z3762,Z6886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6986 u89 89),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1327,(R u48 Z2402 48),Z3859⟩,⟨⟨Z310,(R (R Z7266 u74 74) u101 101),Z310,Z310⟩,(R u96 Z1605 96),Z2864,Z5508⟩,⟨⟨Z634,(R (R Z7631 u122 122) u125 125),Z634,Z634⟩,(R (R Z1896 u33 33) u53 53),Z3323,(R Z6092 u122 122)⟩,⟨Z967,(R u105 Z2164 105),Z3560,(R Z6656 u118 118)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z7036 u125 125),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1395,(R u112 Z2436 112),Z3885⟩,⟨⟨Z379,(R (R Z7352 u89 89) u125 125),Z379,Z379⟩,(R u96 Z1657 96),Z3005,Z5706⟩,⟨⟨Z694,(R (R (R Z7708 u89 89) u101 101) u119 119),Z694,Z694⟩,Z1989,Z3359,(R (R Z6220 u74 74) u119 119)⟩,⟨Z1024,(R u105 Z2230 105),Z3641,(R Z6720 u89 89)⟩⟩,⟨⟨⟨Z187,(R Z7144 u125 125),Z187,Z187⟩,(R u96 Z1456 96),(R u112 Z2484 112),Z5056⟩,⟨⟨Z518,(R (R Z7440 u89 89) u119 119),Z518,Z518⟩,Z1765,(R Z3100 u122 122),Z5827⟩,⟨⟨Z748,(R (R Z7747 u101 101) u125 125),Z748,Z748⟩,(R u48 Z2032 48),Z3434,(R Z6388 u119 119)⟩,⟨(R u85 Z1129 85),(R u112 Z2274 112),Z3672,(R (R Z6834 u89 89) u118 118)⟩⟩,⟨⟨⟨Z284,(R Z7205 u74 74),Z284,Z284⟩,(R u96 Z1546 96),(R Z2680 u114 114),Z5418⟩,⟨⟨(R Z564 u67 67),(R (R Z7521 u89 89) u125 125),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1846,Z3234,(R Z5934 u118 118)⟩,⟨⟨Z883,(R (R (R Z7814 u101 101) u119 119) u125 125),Z883,Z883⟩,(R u112 Z2071 112),Z3465,(R Z6528 u89 89)⟩,⟨(R u96 Z1229 96),(R u48 Z2351 48),Z3799,(R Z6900 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6991 u89 89) u125 125),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1355 u89 89) u122 122),(R u48 Z2406 48),Z3863⟩,⟨⟨Z335,(R (R (R Z7286 u74 74) u118 118) u125 125),Z335,Z335⟩,(R u32 Z1640 32),(R Z2892 u118 118),Z5630⟩,⟨⟨Z647,(R (R Z7692 u89 89) u118 118),Z647,Z647⟩,Z1931,Z3327,(R Z6128 u89 89)⟩,⟨Z989,Z2198,Z3613,(R (R Z6680 u118 118) u122 122)⟩⟩,⟨⟨⟨Z160,Z7097,Z160,Z160⟩,(R Z1408 u89 89),(R u48 Z2462 48),Z4875⟩,⟨⟨Z404,(R (R Z7388 u118 118) u119 119),Z404,Z404⟩,(R (R Z1733 u33 33) u50 50),Z3035,Z5730⟩,⟨⟨(R Z720 u74 74),(R (R Z7718 u89 89) u118 118),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1995,Z3392,Z6240⟩,⟨Z1039,Z2240,Z3647,(R Z6750 u74 74)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7166 u118 118) u125 125),(R Z191 u67 67),(R Z191 u67 67)⟩,Z1479,Z2646,Z5189⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7460 u125 125),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3108,Z5836⟩,⟨⟨Z768,(R (R Z7763 u119 119) u122 122),Z768,Z768⟩,(R u48 Z2041 48),Z3445,(R Z6400 u125 125)⟩,⟨(R u85 Z1175 85),(R u112 Z2281 112),Z3719,(R Z6847 u125 125)⟩⟩,⟨⟨⟨Z289,(R (R Z7214 u74 74) u125 125),Z289,Z289⟩,(R u96 Z1557 96),Z2754,Z5434⟩,⟨⟨Z590,(R (R Z7565 u122 122) u125 125),Z590,Z590⟩,Z1852,(R (R Z3261 u119 119) u125 125),Z5996⟩,⟨⟨Z920,(R Z7838 u119 119),Z920,Z920⟩,(R u105 Z2113 105),Z3491,Z6548⟩,⟨(R u96 Z1238 96),(R u48 Z2362 48),Z3820,(R Z6911 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7008 u125 125),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1359 u74 74) u122 122),(R u112 Z2428 112),Z3873⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z7328 u119 119),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1645 96),(R u57 (R u49 Z2904 49) 57),Z5679⟩,⟨⟨Z660,(R (R Z7697 u89 89) u101 101),Z660,Z660⟩,Z1948,Z3335,(R Z6160 u122 122)⟩,⟨Z1005,Z2214,Z3617,(R Z6696 u119 119)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z7119 u89 89),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u32 Z1431 32),(R u112 Z2473 112),Z4943⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R (R Z7396 u122 122) u125 125),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,Z1749,(R (R Z3049 u115 115) u121 121),Z5760⟩,⟨⟨Z736,(R (R (R Z7724 u89 89) u118 118) u122 122),Z736,Z736⟩,Z2021,Z3397,Z6288⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u48 Z2253 48),Z3656,(R (R Z6763 u74 74) u125 125)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7172 u125 125),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u85 Z1506 85),(R (R Z2651 u50 50) u51 51),Z5284⟩,⟨⟨Z541,(R Z7486 u122 122),Z541,Z541⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3121,Z5859⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7790 u118 118) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2048 48),Z3454,(R Z6500 u89 89)⟩,⟨(R u85 Z1188 85),Z2295,Z3758,(R (R Z6880 u119 119) u125 125)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R Z7243 u74 74) u89 89) u118 118),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1561 96),Z2796,Z5438⟩,⟨⟨(R Z614 u74 74),(R (R Z7584 u89 89) u119 119),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1860,(R u48 (R u32 Z3284 32) 48),(R Z6020 u122 122)⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z7845 u118 118) u119 119) u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R u105 (R Z2134 u97 97) 105) u121 121),Z3500,(R Z6572 u101 101)⟩,⟨(R u57 Z1258 57),(R u112 Z2376 112),Z3827,(R Z6935 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6958 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1315,(R u112 Z2387 112),Z3832⟩,⟨⟨Z300,(R (R Z7254 u74 74) u122 122),Z300,Z300⟩,(R u96 Z1600 96),Z2840,Z5473⟩,⟨⟨Z622,(R (R Z7626 u118 118) u125 125),Z622,Z622⟩,Z1873,Z3317,Z6048⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7852 u122 122) u125 125),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2155,Z3528,(R Z6600 u125 125)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7033 u119 119) u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1375,(R u112 Z2433 112),Z3880⟩,⟨⟨Z359,(R (R Z7349 u89 89) u119 119),Z359,Z359⟩,(R u96 Z1652 96),Z2959,Z5692⟩,⟨⟨Z671,(R (R Z7704 u89 89) u125 125),Z671,Z671⟩,(R (R Z1974 u101 101) u118 118),Z3352,(R Z6200 u74 74)⟩,⟨Z1018,(R u105 Z2227 105),Z3633,(R Z6712 u125 125)⟩⟩,⟨⟨⟨Z184,(R Z7126 u89 89),Z184,Z184⟩,(R u96 Z1446 96),(R u112 Z2479 112),Z5001⟩,⟨⟨(R Z480 u9 9),(R (R Z7436 u89 89) u101 101),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R Z1761 u97 97) u114 114),Z3077,Z5815⟩,⟨⟨Z745,(R (R Z7730 u89 89) u122 122),Z745,Z745⟩,(R Z2028 u119 119),Z3427,Z6344⟩,⟨(R u85 Z1124 85),(R u48 Z2261 48),Z3665,(R Z6829 u89 89)⟩⟩,⟨⟨⟨Z262,(R Z7196 u74 74),Z262,Z262⟩,(R u32 Z1533 32),(R (R Z2676 u114 114) u115 115),Z5389⟩,⟨⟨Z550,(R (R Z7514 u89 89) u101 101),Z550,Z550⟩,Z1828,(R (R (R Z3206 u118 118) u122 122) u125 125),Z5871⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7807 u101 101) u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2065 112),Z3462,(R (R Z6520 u89 89) u119 119)⟩,⟨(R u32 Z1218 32),(R (R Z2345 u101 101) u125 125),Z3763,Z6888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6987 u89 89) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1329,(R u48 Z2403 48),Z3860⟩,⟨⟨(R Z323 u3 3),(R (R (R Z7269 u74 74) u101 101) u122 122),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1607 96),Z2865,Z5586⟩,⟨⟨(R Z639 u9 9),(R Z7632 u125 125),(R Z639 u9 9),(R Z639 u9 9)⟩,(R (R Z1897 u33 33) u53 53),Z3324,(R Z6100 u125 125)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u105 Z2167 105),Z3564,(R Z6664 u122 122)⟩⟩,⟨⟨⟨Z141,Z7069,Z141,Z141⟩,Z1404,(R u112 Z2437 112),Z3886⟩,⟨⟨Z380,(R Z7358 u119 119),Z380,Z380⟩,(R u96 Z1658 96),Z3006,Z5707⟩,⟨⟨Z695,(R (R (R Z7709 u89 89) u101 101) u122 122),Z695,Z695⟩,Z1990,Z3372,(R (R Z6224 u74 74) u122 122)⟩,⟨Z1025,(R u105 Z2231 105),Z3642,(R Z6730 u125 125)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7151 u101 101) u125 125),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1457 96),(R u112 Z2487 112),Z5089⟩,⟨⟨Z519,(R (R Z7441 u89 89) u122 122),Z519,Z519⟩,Z1770,(R Z3101 u122 122),Z5830⟩,⟨⟨Z749,Z7757,Z749,Z749⟩,(R u48 Z2035 48),Z3436,(R Z6392 u122 122)⟩,⟨(R Z1147 u118 118),(R u112 Z2275 112),Z3675,(R (R Z6835 u89 89) u119 119)⟩⟩,⟨⟨⟨Z286,(R Z7209 u74 74),Z286,Z286⟩,(R u96 Z1548 96),Z2748,Z5431⟩,⟨⟨Z567,(R Z7530 u125 125),Z567,Z567⟩,Z1847,Z3235,Z5956⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7815 u101 101) u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u112 Z2074 112),Z3467,(R (R Z6530 u89 89) u125 125)⟩,⟨(R u96 Z1232 96),(R u48 Z2352 48),Z3810,(R Z6903 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6993 u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1356 u74 74) u89 89) u122 122),(R u48 Z2408 48),Z3864⟩,⟨⟨Z336,(R (R (R Z7287 u74 74) u119 119) u122 122),Z336,Z336⟩,(R u32 Z1642 32),(R u57 (R u49 Z2895 49) 57),Z5649⟩,⟨⟨Z648,(R (R Z7693 u89 89) u119 119),Z648,Z648⟩,Z1934,Z3328,(R Z6140 u101 101)⟩,⟨Z992,Z2207,Z3614,(R Z6684 u118 118)⟩⟩,⟨⟨⟨Z161,(R Z7099 u101 101),Z161,Z161⟩,(R Z1409 u89 89),(R u48 Z2465 48),Z4900⟩,⟨⟨Z405,(R (R Z7391 u118 118) u125 125),Z405,Z405⟩,(R (R Z1735 u33 33) u50 50),(R (R Z3046 u115 115) u121 121),Z5731⟩,⟨⟨(R Z723 u74 74),(R (R Z7720 u89 89) u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1996,Z3393,Z6272⟩,⟨Z1040,Z2242,Z3649,(R (R Z6753 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7167 u119 119) u122 122),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1485,Z2647,Z5192⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7465 u101 101) u122 122),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1796,Z3109,Z5837⟩,⟨⟨Z773,(R (R Z7767 u122 122) u125 125),Z773,Z773⟩,(R u48 Z2044 48),Z3446,Z6416⟩,⟨(R u85 Z1177 85),(R u112 Z2285 112),Z3733,(R Z6855 u125 125)⟩⟩,⟨⟨⟨Z290,(R (R Z7238 u74 74) u89 89),Z290,Z290⟩,(R u96 Z1558 96),(R (R Z2755 u50 50) u53 53),Z5435⟩,⟨⟨Z591,(R Z7578 u89 89),Z591,Z591⟩,Z1853,Z3264,Z6008⟩,⟨⟨Z921,(R (R Z7841 u122 122) u125 125),Z921,Z921⟩,(R u105 Z2116 105),Z3495,(R Z6552 u118 118)⟩,⟨(R u96 Z1242 96),(R u48 Z2363 48),Z3823,(R (R Z6914 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7015 u101 101) u125 125),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1360,(R u112 Z2429 112),Z3874⟩,⟨⟨Z353,(R Z7331 u125 125),Z353,Z353⟩,(R u96 Z1647 96),(R u57 (R u49 Z2908 49) 57),Z5681⟩,⟨⟨(R Z665 u69 69),(R (R Z7700 u89 89) u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1950,Z3337,(R Z6168 u125 125)⟩,⟨Z1014,(R u105 Z2217 105),Z3618,(R (R Z6700 u119 119) u125 125)⟩⟩,⟨⟨⟨Z178,(R (R Z7120 u89 89) u101 101),Z178,Z178⟩,(R u32 Z1432 32),(R u112 Z2474 112),Z4953⟩,⟨⟨Z471,(R Z7400 u89 89),Z471,Z471⟩,Z1751,(R (R Z3051 u115 115) u121 121),Z5785⟩,⟨⟨Z739,(R (R (R Z7726 u89 89) u118 118) u125 125),Z739,Z739⟩,(R (R Z2024 u101 101) u119 119),Z3399,Z6311⟩,⟨Z1095,(R u48 Z2254 48),Z3658,(R Z6768 u89 89)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7177 u74 74) u89 89),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1515 u89 89) u125 125),(R (R Z2652 u50 50) u51 51),Z5309⟩,⟨⟨Z542,(R (R Z7487 u122 122) u125 125),Z542,Z542⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3163,Z5862⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7793 u119 119) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2050 48),Z3455,(R (R Z6502 u89 89) u101 101)⟩,⟨Z1191,Z2315,Z3759,(R Z6881 u122 122)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R Z7244 u74 74) u89 89) u119 119),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1575 32),Z2797,Z5439⟩,⟨⟨Z616,(R (R Z7585 u89 89) u122 122),Z616,Z616⟩,Z1865,(R u112 (R u96 Z3300 96) 112),Z6032⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z7847 u118 118) u122 122) u125 125),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R u105 (R Z2135 u97 97) 105) u121 121),Z3505,Z6580⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 Z2377 112),Z3828,(R Z6945 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R Z6982 u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,Z1316,(R u112 Z2388 112),Z3854⟩,⟨⟨Z308,(R (R Z7256 u74 74) u125 125),Z308,Z308⟩,(R u96 Z1601 96),Z2841,Z5480⟩,⟨⟨Z626,(R (R Z7629 u119 119) u125 125),Z626,Z626⟩,Z1875,Z3319,Z6080⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2156,Z3553,(R (R Z6616 u101 101) u119 119)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7034 u122 122),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1376,(R u112 Z2434 112),Z3881⟩,⟨⟨Z377,(R (R Z7350 u89 89) u122 122),Z377,Z377⟩,(R u96 Z1654 96),Z2962,Z5697⟩,⟨⟨Z676,(R (R Z7706 u89 89) u101 101),Z676,Z676⟩,(R Z1976 u118 118),Z3355,(R Z6212 u74 74)⟩,⟨Z1019,(R u105 Z2228 105),Z3635,(R Z6714 u74 74)⟩⟩,⟨⟨⟨Z185,(R (R Z7127 u89 89) u125 125),Z185,Z185⟩,(R u96 Z1450 96),(R u112 Z2481 112),Z5028⟩,⟨⟨(R Z483 u9 9),(R Z7438 u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R Z1762 u97 97) u114 114),Z3078,Z5816⟩,⟨⟨Z746,(R (R (R Z7731 u89 89) u122 122) u125 125),Z746,Z746⟩,(R (R Z2029 u101 101) u119 119),Z3430,Z6380⟩,⟨(R u85 Z1126 85),(R u112 Z2269 112),Z3668,(R (R Z6831 u89 89) u101 101)⟩⟩,⟨⟨⟨Z267,(R (R Z7197 u74 74) u118 118),Z267,Z267⟩,(R u32 Z1534 32),(R (R Z2677 u114 114) u115 115),Z5414⟩,⟨⟨(R Z560 u67 67),(R (R Z7519 u89 89) u122 122),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1843,Z3211,Z5872⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7809 u101 101) u118 118) u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2067 112),Z3463,(R (R Z6522 u89 89) u122 122)⟩,⟨(R u32 Z1219 32),Z2348,Z3764,(R Z6890 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6988 u89 89) u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1333,(R u48 Z2404 48),Z3861⟩,⟨⟨(R Z326 u3 3),(R (R (R Z7271 u74 74) u101 101) u125 125),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u32 Z1629 32),Z2866,Z5597⟩,⟨⟨(R Z644 u9 9),(R (R Z7689 u89 89) u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1924,Z3325,(R Z6104 u74 74)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z2188 u74 74) u122 122),Z3566,(R Z6672 u125 125)⟩⟩,⟨⟨⟨Z158,(R Z7071 u89 89),Z158,Z158⟩,Z1406,(R u48 Z2457 48),Z4800⟩,⟨⟨Z386,(R Z7361 u125 125),Z386,Z386⟩,Z1712,Z3009,Z5724⟩,⟨⟨Z697,(R (R Z7710 u89 89) u101 101),Z697,Z697⟩,Z1991,Z3384,(R Z6228 u74 74)⟩,⟨Z1031,Z2232,Z3644,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7161,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1458 96),Z2628,Z5137⟩,⟨⟨Z522,(R Z7442 u89 89),Z522,Z522⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3104 u122 122),Z5831⟩,⟨⟨Z761,(R (R Z7760 u118 118) u122 122),Z761,Z761⟩,(R u48 Z2038 48),Z3437,Z6396⟩,⟨Z1148,(R u112 Z2279 112),Z3680,(R (R Z6836 u89 89) u122 122)⟩⟩,⟨⟨⟨Z287,(R (R Z7212 u74 74) u122 122),Z287,Z287⟩,(R u96 Z1549 96),Z2749,Z5432⟩,⟨⟨Z568,(R (R Z7545 u101 101) u125 125),Z568,Z568⟩,Z1848,Z3236,Z5960⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R (R Z7816 u101 101) u122 122) u125 125),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u112 Z2076 112),Z3488,(R (R Z6532 u89 89) u125 125)⟩,⟨(R u96 Z1235 96),(R u48 Z2360 48),Z3813,(R (R Z6906 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6998 u122 122),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1357 u74 74) u89 89) u122 122),(R u48 Z2409 48),Z3866⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7290 u74 74) u122 122),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1643 96),(R u57 (R u49 Z2898 49) 57),Z5652⟩,⟨⟨Z650,(R (R Z7694 u89 89) u122 122),Z650,Z650⟩,Z1943,Z3331,Z6148⟩,⟨Z993,Z2208,Z3615,(R (R Z6688 u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z7104 u122 122),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u32 Z1426 32),(R u48 Z2471 48),Z4903⟩,⟨⟨(R u65 Z443 65),(R (R Z7394 u119 119) u125 125),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1736 u33 33) u50 50),(R (R Z3047 u115 115) u121 121),Z5749⟩,⟨⟨Z724,(R (R Z7722 u89 89) u125 125),Z724,Z724⟩,Z2001,Z3394,(R Z6276 u118 118)⟩,⟨Z1041,(R u48 Z2247 48),Z3651,(R Z6754 u74 74)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7170 u122 122),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1489,Z2648,Z5209⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7478 u125 125),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1812 u97 97) u115 115),Z3115,Z5849⟩,⟨⟨Z774,(R Z7768 u125 125),Z774,Z774⟩,(R u48 Z2045 48),Z3451,(R Z6440 u122 122)⟩,⟨(R u85 Z1185 85),(R u112 Z2286 112),Z3735,(R (R Z6862 u101 101) u125 125)⟩⟩,⟨⟨⟨Z291,(R (R (R Z7240 u74 74) u89 89) u101 101),Z291,Z291⟩,(R u96 Z1559 96),(R (R Z2757 u50 50) u53 53),Z5436⟩,⟨⟨(R Z612 u74 74),(R Z7579 u89 89),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1854,(R u48 (R u32 Z3274 32) 48),(R Z6012 u118 118)⟩,⟨⟨Z923,(R Z7842 u125 125),Z923,Z923⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3496,(R Z6560 u122 122)⟩,⟨(R u96 Z1244 96),(R u48 Z2364 48),Z3824,(R (R Z6916 u74 74) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7025,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1363,(R u112 Z2430 112),Z3875⟩,⟨⟨Z354,(R Z7343 u89 89),Z354,Z354⟩,(R u96 Z1648 96),(R u57 (R u49 Z2911 49) 57),Z5683⟩,⟨⟨(R Z666 u69 69),(R (R Z7701 u89 89) u119 119),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1963,Z3339,(R Z6172 u74 74)⟩,⟨Z1015,Z2223,Z3619,(R Z6704 u122 122)⟩⟩,⟨⟨⟨Z179,(R (R Z7123 u89 89) u118 118),Z179,Z179⟩,(R u96 Z1440 96),(R u112 Z2475 112),Z4959⟩,⟨⟨Z472,(R Z7410 u125 125),Z472,Z472⟩,Z1753,Z3054,Z5788⟩,⟨⟨Z741,(R (R (R Z7727 u89 89) u119 119) u122 122),Z741,Z741⟩,(R Z2025 u101 101),Z3413,Z6315⟩,⟨Z1114,(R u48 Z2255 48),Z3660,(R Z6778 u125 125)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7188 u74 74),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1519,Z2672,Z5312⟩,⟨⟨Z544,(R Z7488 u125 125),Z544,Z544⟩,Z1818,Z3181,Z5865⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7794 u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2058 112),Z3456,(R (R Z6504 u89 89) u101 101)⟩,⟨(R Z1199 u119 119),Z2319,Z3760,(R (R Z6882 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R Z7245 u74 74) u89 89) u122 122),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1576 32),Z2807,Z5440⟩,⟨⟨(R Z617 u74 74),(R Z7586 u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1866,(R u112 (R u96 Z3306 96) 112),(R Z6036 u74 74)⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z7848 u118 118) u125 125),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2136,Z3506,(R Z6588 u119 119)⟩,⟨Z1307,(R u112 Z2378 112),Z3829,(R Z6948 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16475 ok16475)
