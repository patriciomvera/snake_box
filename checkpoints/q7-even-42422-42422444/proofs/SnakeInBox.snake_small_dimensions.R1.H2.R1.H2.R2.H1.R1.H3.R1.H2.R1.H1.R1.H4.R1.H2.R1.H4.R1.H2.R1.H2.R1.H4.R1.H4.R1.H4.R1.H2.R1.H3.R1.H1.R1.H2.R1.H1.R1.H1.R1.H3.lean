import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1056881) (lf 91266444738593) (lf 90117)) (node (lf 26940786663433) (lf 7895963147455695224848) (lf 6272568606372032331796) (lf 26940786663433)) (node (lf 1056825) (lf 9371783744745506291740) (lf 1062960569982451786) (lf 1056825)) (node (lf 14832738461) (lf 9371846805035894243374) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000833945388945089052676) (lf 3440927) (lf 1108015261510713452) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 6198808653873847435288) (lf 1071939182068449302) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 8043591150937750011934) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584161865) (lf 8043735281518988918842) (lf 7584161865) (lf 7584161865))) (node (node (lf 116558702772373) (lf 3391821) (lf 8781541966586139164680) (lf 116558702772373)) (node (lf 11363716799950966136852) (lf 8855220865286147522584) (lf 6272640672762163413028) (lf 11363716799950966136852)) (node (lf 14027399313) (lf 7895990182247599030312) (lf 14027399313) (lf 14027399313)) (node (lf 9372022478413690945710) (lf 725162012774154252) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85837127663781805736280076) (lf 3416479) (lf 7748542315054057996300) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 7600770212876601507868) (lf 130853293113386) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 7379508371979579588652) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 765700457405693974) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1630351) (lf 3350935) (lf 1107978977626996778) (lf 1630351)) (node (lf 828755251310133384) (lf 6715398548333900709904) (lf 1062930883167862804) (lf 828755251310133384)) (node (lf 1450145) (lf 9298086840443081441308) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 7527091336166825705524) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863667727) (lf 3195179) (lf 5534689829625983565832) (lf 43433863667727)) (node (lf 131403519221931) (lf 6420178589958019465240) (lf 7748398205363540017174) (lf 131403519221931)) (node (lf 1062970472097464460) (lf 9297996769550045495326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846250155) (lf 9371909869724328706120) (lf 16846250155) (lf 16846250155))) (node (node (lf 10256777044239291965458) (lf 3539285) (lf 7305550241306580729868) (lf 10256777044239291965458)) (node (lf 31339772698647) (lf 7896026202248525037592) (lf 108862657576996) (lf 31339772698647)) (node (lf 51132995624981) (lf 9371765736944066543656) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 1107974028415385612) (lf 8121131093) (lf 8121131093))) (node (node (lf 86441664369572614550798358) (lf 6420151563962208682000) (lf 6272568603073497448462) (lf 86441664369572614550798358)) (node (lf 8389107765) (lf 7895963154052764991516) (lf 1107978974741200938) (lf 8389107765)) (node (lf 16711884953) (lf 7822257251347178405932) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 91270269943834) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 9740205152083120300036) (lf 3260687) (lf 15972810785) (lf 9740205152083120300036)) (node (lf 128655344124075) (lf 9371756716550672252944) (lf 9224119715764967358484) (lf 128655344124075)) (node (lf 57729796874311) (lf 9372080982320913285148) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056857) (lf 7822338320538517733428) (lf 1056857) (lf 1056857))) (node (node (lf 82209907429036952849055752) (lf 3506485) (lf 747672307484540936) (lf 82209907429036952849055752)) (node (lf 3288719405) (lf 6641584554839210524696) (lf 8781596017478249103382) (lf 3288719405)) (node (lf 114912858300615) (lf 9371873817837565493278) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399416012) (lf 9298239994716249522262) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7969714099905612644488) (lf 3244399) (lf 8781325796003048243212) (lf 7969714099905612644488)) (node (lf 16577388711) (lf 9298059816646293913624) (lf 9224263839749136498724) (lf 16577388711)) (node (lf 1761367) (lf 7896125290236420390952) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 945844441963970574) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319057) (lf 6641530507245635469328) (lf 6272631653468280750094) (lf 1319057)) (node (lf 4228341815) (lf 6862972507520915324956) (lf 135253487173706) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 8043708252224643252268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 747687708901818404) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 5033287691) (lf 3375385) (lf 945866983227408458) (lf 5033287691)) (node (lf 130304007577771) (lf 9298059812248247402512) (lf 891794097059708948) (lf 130304007577771)) (node (lf 1486237360290627659) (lf 7527046288075924013086) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925351) (lf 7822347328837284118582) (lf 1925351) (lf 1925351))) (node (node (lf 46732801122323) (lf 3162439) (lf 93467615510536) (lf 46732801122323)) (node (lf 16174686381) (lf 6862963498122637312024) (lf 1107978974740693018) (lf 16174686381)) (node (lf 5436465225) (lf 6641602578033813061672) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058031) (lf 747672307484598280) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738707979) (lf 3375481) (lf 7305676342096147333132) (lf 50031738707979)) (node (lf 12416639145) (lf 8855401009271242670104) (lf 108862791794726) (lf 12416639145)) (node (lf 135804250415303) (lf 9371909852132142661672) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371723990) (lf 765700457271476244) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1324087980348211239) (lf 7600770206279531741200) (lf 9076563774274997141518) (lf 1324087980348211239)) (node (lf 12819292319) (lf 6863008536317934354460) (lf 134156391448686) (lf 12819292319)) (node (lf 8389369947) (lf 7600878309163263246382) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 90166933094433) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 872488965) (lf 2105585) (lf 1071947981584711718) (lf 872488965)) (node (lf 89462576903014139050622984) (lf 6420241635954756255760) (lf 7748308132271480815636) (lf 89462576903014139050622984)) (node (lf 1564861) (lf 7896107269240841109532) (lf 9076870052035007725642) (lf 1564861)) (node (lf 6376087631) (lf 8043708253324154880046) (lf 6376087631) (lf 6376087631))) (node (node (lf 112710479126669) (lf 3309861) (lf 1126030759531855982) (lf 112710479126669)) (node (lf 26941189349391) (lf 6862891440528599253016) (lf 90170020102166) (lf 26941189349391)) (node (lf 12249124504285802504204) (lf 7822239229252087496734) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66528037642313) (lf 9150566947541339553850) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237015) (lf 3457359) (lf 9076707886164538376200) (lf 1237015)) (node (lf 16443187381) (lf 6715425574329711493144) (lf 7748380198661611896868) (lf 16443187381)) (node (lf 50033618231379) (lf 6715425583125804515368) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 1157515273583230988) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 990879889489035404) (lf 3539325) (lf 9076707888363561631756) (lf 990879889489035404)) (node (lf 12819325099) (lf 8855148809891132719132) (lf 7453376411968333201450) (lf 12819325099)) (node (lf 5973385241) (lf 8043591158634331406380) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936701104218) (lf 909815645481811990) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 891803995751956616) (lf 3514795) (lf 13288611910) (lf 891803995751956616)) (node (lf 32438747504683) (lf 7822203192758487072784) (lf 1125981278890573844) (lf 32438747504683)) (node (lf 47834058006599) (lf 9150539909450900865052) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 7379535397975390371892) (lf 17114587343) (lf 17114587343))) (node (node (lf 13892722831) (lf 3326251) (lf 7305577260705321746440) (lf 13892722831)) (node (lf 131403384971431) (lf 7379409281792660979736) (lf 111060741341206) (lf 131403384971431)) (node (lf 61028331806791) (lf 7822320294045380313118) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194637) (lf 8043735292514105196622) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429905047) (lf 3359067) (lf 666609712409772044) (lf 14429905047)) (node (lf 65425170161687) (lf 9371765728147973521432) (lf 129753378816036) (lf 65425170161687)) (node (lf 12544308438262509879316) (lf 8043618178033072422952) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852433461) (lf 88520215707662) (lf 7852433461) (lf 7852433461))) (node (node (lf 999887088878010510) (lf 7379382255796850196496) (lf 7748308128972945932302) (lf 999887088878010510)) (node (lf 12685107381) (lf 6420241642551826022428) (lf 111063962566726) (lf 12685107381)) (node (lf 51133398278171) (lf 7600959372857044434988) (lf 51133398278171) (lf 51133398278171)) (node (lf 1135045110511911098) (lf 108856349040666) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 13490069641) (lf 3408145) (lf 16375881844) (lf 13490069641)) (node (lf 24741897609229) (lf 7896026197850478526480) (lf 765693307493105684) (lf 24741897609229)) (node (lf 57729259986953) (lf 6715371534432717832222) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 8043708256622689763380) (lf 1827037) (lf 1827037))) (node (node (lf 114908697043081) (lf 3522871) (lf 90169080578056) (lf 114908697043081)) (node (lf 3288703017) (lf 7527028270378879615000) (lf 891802890870751258) (lf 3288703017)) (node (lf 131405532717255) (lf 9298113863140357341214) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 88520619204628) (lf 1957999) (lf 1957999))) (node (node (lf 17044376608787) (lf 3375473) (lf 891789696731136012) (lf 17044376608787)) (node (lf 1515577) (lf 9371864807339775852568) (lf 9224317882944665042980) (lf 1515577)) (node (lf 52232641470487) (lf 7896134297435675148328) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684412239320891446) (lf 1062938032275816462) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 3020234789) (lf 7822122127965194256400) (lf 8707601871202370748430) (lf 3020234789)) (node (lf 4228309039) (lf 7822203199355556839452) (lf 134154512400466) (lf 4228309039)) (node (lf 122610245066955) (lf 9371900847131911159852) (lf 122610245066955) (lf 122610245066955)) (node (lf 139104664527069) (lf 1157518573728776228) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1155085) (lf 3490073) (lf 1062960573539254346) (lf 1155085)) (node (lf 103915460059277) (lf 8043699229632225706000) (lf 9224281845351552991252) (lf 103915460059277)) (node (lf 120410416455883) (lf 6862972508620426952734) (lf 120410416455883) (lf 120410416455883)) (node (lf 860197) (lf 9298113876334496874550) (lf 860197) (lf 860197))) (node (node (lf 46732801155093) (lf 3293511) (lf 108860778528776) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 7822194189957278826520) (lf 14093533210) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 7527046293573482151976) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485263) (lf 9127862280) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85232590957989897410068490) (lf 3473785) (lf 108861046964236) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 9298239960631389061144) (lf 130853024677926) (lf 12416622745)) (node (lf 135804116164807) (lf 9372080988917983051816) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050110474928310) (lf 17248190484) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100617059377319) (lf 8855148803294062952464) (lf 9530310670) (lf 100617059377319)) (node (lf 17114325151) (lf 8043600157037493141532) (lf 137455329034356) (lf 17114325151)) (node (lf 6241820701) (lf 7822257252446690033710) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824415) (lf 1107975679092113444) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 11408850977) (lf 2483134469)) (node (lf 101716168335525) (lf 7379472327789397770256) (lf 9002686729286012026900) (lf 101716168335525)) (node (lf 2105535) (lf 9371846795140289593372) (lf 1098993765584797778) (lf 2105535)) (node (lf 8523604055) (lf 7896161322331974303790) (lf 8523604055) (lf 8523604055))) (node (node (lf 112160656195725) (lf 3260711) (lf 76974940848136) (lf 112160656195725)) (node (lf 61026049810447) (lf 7822122132363240767512) (lf 9002749780780306956310) (lf 61026049810447)) (node (lf 121509793849485) (lf 9371765731446508404766) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960235) (lf 9371864833728054919240) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650343447) (lf 3227987) (lf 1071931485487693832) (lf 30238650343447)) (node (lf 12148056213) (lf 7822230218754297856024) (lf 9076545771971115532324) (lf 12148056213)) (node (lf 1522266157846519826) (lf 7822230227550390878248) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 132507191877809) (lf 9396297740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 17044242358287) (lf 3441023) (lf 9076870017950147264524) (lf 17044242358287)) (node (lf 1126004373065261226) (lf 6346436651858344083484) (lf 7748542331546732412970) (lf 1126004373065261226)) (node (lf 14564384969) (lf 7527091331768779194412) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140459) (lf 1062938032812687382) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 40133315338245) (lf 3211529) (lf 14093533217) (lf 40133315338245)) (node (lf 1342104577880973322) (lf 9297942718657935556624) (lf 7748371182666264117268) (lf 1342104577880973322)) (node (lf 118211393167559) (lf 9298122869240100470812) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 8043618184630142189620) (lf 778329) (lf 778329))) (node (node (lf 1187857) (lf 3457325) (lf 675614712641273864) (lf 1187857)) (node (lf 131404458746023) (lf 7895918115857467949080) (lf 130851950936086) (lf 131404458746023)) (node (lf 43435743043599) (lf 9298059819944828796958) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 9372081009808703979598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31337759285257) (lf 3408225) (lf 81373255860236) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 8043618169236979400728) (lf 137449960325156) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 7896107275837910876200) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 765700456868823054) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1318945) (lf 7895891089861657165840) (lf 738668406630465550) (lf 1318945)) (node (lf 12685058221) (lf 7527046286976412385308) (lf 130855172161606) (lf 12685058221)) (node (lf 52232909840411) (lf 7600977387255553949740) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084797) (lf 141301337702426) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110511187435657) (lf 3522833) (lf 16510099574) (lf 110511187435657)) (node (lf 33538124849165) (lf 7600896307069098344464) (lf 9932963860) (lf 33538124849165)) (node (lf 118761216090310) (lf 7600815249972386922526) (lf 118761216090310) (lf 118761216090310)) (node (lf 1810649) (lf 9371927873127721943092) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252833928) (lf 3350935) (lf 8781388844198808289288) (lf 7674638256168252833928)) (node (lf 7583703081) (lf 8043537104443686584344) (lf 1071946878649925658) (lf 7583703081)) (node (lf 131405532717199) (lf 8855419026968287068190) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 137449759055994) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 32437539397651) (lf 3482023) (lf 1125976880844062732) (lf 32437539397651)) (node (lf 8120639543) (lf 8855364980474223640600) (lf 9076861023945032040484) (lf 8120639543)) (node (lf 65427317907479) (lf 9371873823335123632168) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672183) (lf 1125988427059118094) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413531813) (lf 9371648630159615164432) (lf 6272640660667535507470) (lf 99517413531813)) (node (lf 8523341871) (lf 9371729701549977747484) (lf 15972810856) (lf 8523341871)) (node (lf 999920078253867210) (lf 7379508373079091216430) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445872513899808129212) (lf 17248321572) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 15944059559941) (lf 3277083) (lf 115459526295634) (lf 15944059559941)) (node (lf 130304007577765) (lf 8043708236831480463376) (lf 1071938082557460500) (lf 130304007577765)) (node (lf 1053962173398221003) (lf 7895990176750040891422) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577847527) (lf 9372080996614564446262) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980732527781374738436) (lf 3457353) (lf 129751499767816) (lf 83418980732527781374738436)) (node (lf 1523892) (lf 6715398552731947221016) (lf 16375513114) (lf 1523892)) (node (lf 14027448525) (lf 8043555127638289121320) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452463) (lf 74773770280968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237069845) (lf 3195259) (lf 129751768203276) (lf 51129237069845)) (node (lf 16711622809) (lf 6198817663272125448220) (lf 8781596026274342125606) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 7379481350381815316524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 945844442366623764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005875314855) (lf 6346436645261274316816) (lf 137448483930126) (lf 127005875314855)) (node (lf 516145) (lf 7527109337371195686940) (lf 9002920943954426413126) (lf 516145)) (node (lf 14832853205) (lf 9371783754641110941742) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099734106302) (lf 1157518573862993958) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1368201) (lf 3285391) (lf 945849391041364010) (lf 1368201)) (node (lf 101716168319113) (lf 7895981161854204739600) (lf 765693303332225044) (lf 101716168319113)) (node (lf 2105533) (lf 9371864809538799108124) (lf 1108019656671527016) (lf 2105533)) (node (lf 8523603999) (lf 9371909855430677545006) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171471) (lf 3424553) (lf 6051171642093026263048) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9297861658262689251352) (lf 91269531746326) (lf 91277957943850287122169870)) (node (lf 1062970472298815690) (lf 7896044219945569435678) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846282987) (lf 8855392028460266979400) (lf 16846282987) (lf 16846282987))) (node (node (lf 47832447049751) (lf 3375445) (lf 9076897037348888281096) (lf 47832447049751)) (node (lf 103915996881045) (lf 7379517368183718068248) (lf 765702103586127908) (lf 103915996881045)) (node (lf 14631469267) (lf 7527091329569755938856) (lf 14631469267) (lf 14631469267)) (node (lf 1153054011597390000) (lf 1157540562351046668) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 52228882915343) (lf 5756068777307456864272) (lf 6272559595874242691086) (lf 52228882915343)) (node (lf 4094124061) (lf 7379454319987958022172) (lf 9076707904856236048426) (lf 4094124061)) (node (lf 16711885013) (lf 9297978762848117375020) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 1125988427595989014) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 1056872) (lf 40134926016521)) (node (lf 102266259734699) (lf 7527082309176361648144) (lf 6272640663966070390804) (lf 102266259734699)) (node (lf 127008023109831) (lf 9298140883638609985564) (lf 127008023109831) (lf 127008023109831)) (node (lf 761945) (lf 7822320306140008218676) (lf 761945) (lf 761945))) (node (node (lf 44531361882121) (lf 3522863) (lf 82472499068936) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 9297870665461944008728) (lf 7748542320551616135190) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 7896134291938117009438) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 8855419056655101018196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84122774184073) (lf 3514795) (lf 9002677717688710758412) (lf 84122774184073)) (node (lf 12819292327) (lf 7896107267041817853976) (lf 8707755005684329529380) (lf 12819292327)) (node (lf 990910679573217428) (lf 9298059825442386935848) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 138554908508340) (lf 17248141326) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 78072305106958) (lf 270353)) (node (lf 16980091053) (lf 9297933718055750565916) (lf 13556842570) (lf 16980091053)) (node (lf 67626072694811) (lf 8855355984270085161004) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 135250735710234) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2885787659) (lf 3227927) (lf 108862456528966) (lf 2885787659)) (node (lf 90673421238059478307651596) (lf 7600959357463881646096) (lf 135249863294996) (lf 90673421238059478307651596)) (node (lf 972891882211819656) (lf 9150341752166807830558) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105561) (lf 9298059833138968330294) (lf 2105561) (lf 2105561))) (node (node (lf 1812127763) (lf 3473729) (lf 7748380183268449107976) (lf 1812127763)) (node (lf 11879702673) (lf 9371702677753190219800) (lf 11140382746) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 9298239963929923944478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 725162012505718792) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50029859659795) (lf 3252619) (lf 7453223273088327909388) (lf 50029859659795)) (node (lf 3825541145) (lf 7896161310237346398232) (lf 93469628776486) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 9371900844932887904296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323415) (lf 738678859507204116) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12080971941) (lf 6641539514444890226704) (lf 7748380186566983991310) (lf 12080971941)) (node (lf 12819325103) (lf 7600869292068403839004) (lf 130857722298476) (lf 12819325103)) (node (lf 1126021967331868874) (lf 8043591159733843034158) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 69827243663423) (lf 909817295487451172) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 42333143932933) (lf 3473693) (lf 1126015363751493665) (lf 42333143932933)) (node (lf 130303739076749) (lf 8043744265628499492880) (lf 10066542614) (lf 130303739076749)) (node (lf 128657491869899) (lf 6862999530218191224862) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577781927) (lf 7822338323837052616762) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 3260747) (lf 137448081276936) (lf 117108525703317)) (node (lf 64325255864357) (lf 7600842268271616311320) (lf 1098987168514752538) (lf 64325255864357)) (node (lf 14027432137) (lf 7379481348182792060968) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 639588115115261964) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 33537050976269) (lf 3309947) (lf 137448349712396) (lf 33537050976269)) (node (lf 67624193450011) (lf 6715326497336932417564) (lf 111062083518506) (lf 67624193450011)) (node (lf 9076798001593970114710) (lf 7895990184446622285868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 88520752578582) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1384489) (lf 7379454313390888255504) (lf 1062927584633618446) (lf 1384489)) (node (lf 499745) (lf 8043618171436002656284) (lf 1071965570348154950) (lf 499745)) (node (lf 14832804045) (lf 7896107279136445759534) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 891803990382395425) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 2105599) (lf 91270270484518) (lf 155653)) (node (lf 31338833174537) (lf 8043537100045640073232) (lf 82473304375316) (lf 31338833174537)) (node (lf 401441) (lf 7527172387765978988572) (lf 1071967769371410506) (lf 401441)) (node (lf 16980353181) (lf 7822338317239982850094) (lf 16980353181) (lf 16980353181))) (node (node (lf 81000834017446539126980612) (lf 3490079) (lf 1126029657402867745) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 6346382606463792283672) (lf 1098960780235325462) (lf 8707709976289488437388)) (node (lf 12249124504285802504266) (lf 6863008537417445982238) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584161833) (lf 9371900854828492554298) (lf 7584161833) (lf 7584161833))) (node (node (lf 116560313385109) (lf 3457357) (lf 9002902895471056437256) (lf 116560313385109)) (node (lf 93091568025198314593222676) (lf 9150368770466037219352) (lf 91270471270436) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 8043564134837543878696) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 88520081489932) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736230924) (lf 3441021) (lf 8707773006888699510796) (lf 85837127663781805736230924)) (node (lf 12685107371) (lf 7822131141761518780444) (lf 134151828045866) (lf 12685107371)) (node (lf 5973401625) (lf 7527082324569524437036) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 10805755926) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1368215) (lf 3416479) (lf 1125993376136511530) (lf 1368215)) (node (lf 828759099802173576) (lf 7379481334988652527632) (lf 1071938082556821524) (lf 828759099802173576)) (node (lf 2105521) (lf 9371873816738053865500) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 7822239241346715402292) (lf 14967038159) (lf 14967038159))) (node (node (lf 9961448981879765196810) (lf 3244331) (lf 6051198663690790535176) (lf 9961448981879765196810)) (node (lf 131403519221927) (lf 6641539518842936737816) (lf 765694407004733462) (lf 131403519221927)) (node (lf 1062970472298815628) (lf 9371783745845017919518) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15772246187) (lf 8043735291414593568844) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985504407) (lf 3359063) (lf 7453124193896525578252) (lf 100615985504407)) (node (lf 65424767508503) (lf 8043600154838469885976) (lf 111061680865316) (lf 65424767508503)) (node (lf 64327135158293) (lf 7527109343968265453608) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 1125988426924900364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550798350) (lf 6641512492847125954576) (lf 82472901722126) (lf 86441664369572614550798350)) (node (lf 4094009373) (lf 8043537106642709839900) (lf 9076870034442821681194) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 7896044227642150830124) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052860663447770) (lf 93469293232154) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 15973228654) (lf 9740205152083657170948)) (node (lf 1417261) (lf 7379517363785671557136) (lf 93468420816916) (lf 1417261)) (node (lf 44535120453641) (lf 6346436652957855711262) (lf 44535120453641) (lf 44535120453641)) (node (lf 729121) (lf 8043699249423435006004) (lf 729121) (lf 729121))) (node (node (lf 79724190736521) (lf 3359031) (lf 9127018504) (lf 79724190736521)) (node (lf 3288719401) (lf 6715371531134182948888) (lf 1071939182069088278) (lf 3288719401)) (node (lf 131405666967755) (lf 7896161313535881281566) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399415980) (lf 9372081014206750490710) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 738667307118837772) (lf 7969822190145161576596)) (node (lf 16577388695) (lf 9371846792941266337816) (lf 7748542328248197529636) (lf 16577388695)) (node (lf 48934106587207) (lf 8043699242826365239336) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440148023) (lf 78072305164302) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351717) (lf 6862891436130552741904) (lf 90169483231246) (lf 1351717)) (node (lf 4228341807) (lf 7379481341585722294300) (lf 137452510462026) (lf 4228341807)) (node (lf 121510733439179) (lf 9371873825534146887724) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 747687706754334756) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2885902347) (lf 3408153) (lf 945866981079924810) (lf 2885902347)) (node (lf 103915460059301) (lf 9371846788543219826704) (lf 7748542319452104507412) (lf 103915460059301)) (node (lf 1486230763086635018) (lf 7822194193255813709854) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1917158) (lf 9298086854736732602422) (lf 1917158) (lf 1917158))) (node (node (lf 15944596496389) (lf 3211591) (lf 765686710423339016) (lf 15944596496389)) (node (lf 11879653521) (lf 7379472332187444281368) (lf 1125993373518610458) (lf 11879653521)) (node (lf 7583965263) (lf 6715389554328785485864) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 747686057956655112) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85231410240267290920763402) (lf 3408249) (lf 7453250294686092181516) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 9150548914451132366872) (lf 111061815083046) (lf 12416639129)) (node (lf 122609976631495) (lf 9371927866530652176424) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371723958) (lf 1157518572655034388) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 161631296618535) (lf 7822131135164449013776) (lf 108861181181966) (lf 161631296618535)) (node (lf 17114325175) (lf 7379517370382741323804) (lf 135255903092846) (lf 17114325175)) (node (lf 6241869853) (lf 7822239238048180518958) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889967) (lf 90170758856740) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1409359877) (lf 3162371) (lf 1098969576328445985) (lf 1409359877)) (node (lf 89464347826477860678582280) (lf 6641602564839673528336) (lf 675621314945531924) (lf 89464347826477860678582280)) (node (lf 1564857) (lf 8043681221830785957916) (lf 9224480033421971603530) (lf 1564857)) (node (lf 8523604059) (lf 9150512897748741242926) (lf 8523604059) (lf 8523604059))) (node (node (lf 112711552868493) (lf 3162407) (lf 1108019659557224564) (lf 112711552868493)) (node (lf 25841409253391) (lf 7379400274593406222360) (lf 7305649325995941199894) (lf 25841409253391)) (node (lf 130306155323595) (lf 7896026205547059920926) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642281) (lf 9298140900131284402234) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 17044108140563) (lf 3490127) (lf 945830695518486536) (lf 17044108140563)) (node (lf 12685058213) (lf 7379508360984463310872) (lf 747687705076613156) (lf 12685058213)) (node (lf 1522266157846528083) (lf 7379508369780556333096) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279994892218925104) (lf 747686058225090572) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 990895282853224596) (lf 3359103) (lf 9224281840953506480140) (lf 990895282853224596)) (node (lf 16845889723) (lf 9150296715071022415900) (lf 891806191687614506) (lf 16845889723)) (node (lf 5973286937) (lf 9371756731943835041836) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104186) (lf 945844442500841494) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 1122313) (lf 3547567) (lf 13556596769) (lf 1122313)) (node (lf 10994520702001000833034) (lf 7895990169053459496976) (lf 6125057704176870785044) (lf 10994520702001000833034)) (node (lf 179225630408775) (lf 9371900838335818137628) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 7527109350565335220276) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198713999) (lf 3375405) (lf 7748299118475156291592) (lf 113811198713999)) (node (lf 105015105904783) (lf 7526983234382605828120) (lf 115458787917846) (lf 105015105904783)) (node (lf 44535523106831) (lf 7896107270340352737310) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930637) (lf 9371900865823608832078) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419859607) (lf 3391835) (lf 6051198665889813790732) (lf 963870386419859607)) (node (lf 65424633159703) (lf 7379535382582227583000) (lf 130852890460196) (lf 65424633159703)) (node (lf 12544308438262711230484) (lf 7527172394363048755240) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104933028053) (lf 738668406630522894) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 999903581619609750) (lf 7526956208386795044880) (lf 675618016410648590) (lf 999903581619609750)) (node (lf 12685107373) (lf 6641602571436743295004) (lf 115462009143366) (lf 12685107373)) (node (lf 51133398212635) (lf 7822320301741961707564) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052309766652090) (lf 108862456250394) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 11342651529) (lf 3440913) (lf 16375619700) (lf 11342651529)) (node (lf 59926403964965) (lf 9297978747454954586128) (lf 108861583835156) (lf 59926403964965)) (node (lf 12101460473106039095304) (lf 6862945487022662680606) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827033) (lf 9371873829932193398836) (lf 1827033) (lf 1827033))) (node (node (lf 7674566190327676371080) (lf 3359035) (lf 7305649318299359805448) (lf 7674566190327676371080)) (node (lf 3288702993) (lf 7600815246673852039192) (lf 909817289648668698) (lf 3288702993)) (node (lf 113813078204559) (lf 8043744273325080887326) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 90170759061540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17044376608779) (lf 3408241) (lf 909804095509053452) (lf 17044376608779)) (node (lf 3825655861) (lf 7822347312344609701912) (lf 1062939679261524004) (lf 3825655861)) (node (lf 65426781003847) (lf 8043708250025619996712) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537855774774) (lf 1071945231530573838) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 2751766533) (lf 7895909104260166680592) (lf 9002749776382260445198) (lf 2751766533)) (node (lf 4228309023) (lf 7895990175650529263644) (lf 135254024044626) (lf 4228309023)) (node (lf 138003676356819) (lf 9298122878036193493036) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664527037) (lf 11006148641) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 15944059559947) (lf 3522841) (lf 1071967772794011722) (lf 15944059559947)) (node (lf 130304812884139) (lf 9371864802941729341456) (lf 945837292588253204) (lf 130304812884139)) (node (lf 129206509478091) (lf 7379481342685233922078) (lf 129206509478091) (lf 129206509478091)) (node (lf 958573) (lf 9371900852629469298742) (lf 958573) (lf 958573))) (node (node (lf 46732801187861) (lf 3342663) (lf 111059801817096) (lf 46732801187861)) (node (lf 12550856885) (lf 7895981166252251250712) (lf 851994) (lf 12550856885)) (node (lf 7583965257) (lf 7600833269868454576168) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485231) (lf 891801246032773128) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 3506553) (lf 111060070252556) (lf 1286173)) (node (lf 16711622837) (lf 9372026936926361485336) (lf 134151559610406) (lf 16711622837)) (node (lf 118211661586583) (lf 6641611587432091074604) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393833) (lf 891801246838079508) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745435815) (lf 9150296708473952649232) (lf 130851414065166) (lf 11745435815)) (node (lf 9371806279240076607646) (lf 9297978754052024352796) (lf 137455463252086) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 7896044228741662457902) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 1125990077601628196) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 2483200005) (lf 3227907) (lf 11409825834) (lf 2483200005)) (node (lf 92919941079177) (lf 7527046280379342618640) (lf 9224047658170929299476) (lf 92919941079177)) (node (lf 1548473) (lf 7600977378459460927516) (lf 9003083080138081812562) (lf 1548473)) (node (lf 6376054815) (lf 9298113871936450363438) (lf 6376054815) (lf 6376054815))) (node (node (lf 112161729937549) (lf 3309863) (lf 7305541231908302716936) (lf 112161729937549)) (node (lf 34637770711055) (lf 7895909108658213191704) (lf 9076536757075279380502) (lf 34637770711055)) (node (lf 130305886871693) (lf 7527109338470707314718) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 8855365006862502707272) (lf 16846266603) (lf 16846266603))) (node (node (lf 47830836387863) (lf 3277139) (lf 1107960283043528712) (lf 47830836387863)) (node (lf 16443154597) (lf 7896017195049270280216) (lf 93469494558756) (lf 16443154597)) (node (lf 120410953392339) (lf 7896017203845363302440) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837136) (lf 891801246301208588) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 34636696870935) (lf 3473791) (lf 9224443970540092112908) (lf 34636696870935)) (node (lf 1548349) (lf 6641584557038233780252) (lf 909820590197129258) (lf 1548349)) (node (lf 16711885015) (lf 7600878308063751618604) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140443) (lf 1071945232067444758) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 40134925950981) (lf 3293449) (lf 14094180434) (lf 40134925950981)) (node (lf 102816082665643) (lf 9371729694952907980816) (lf 738671709728833556) (lf 102816082665643)) (node (lf 127007486189767) (lf 9371909845535072895004) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 9371783757939645825076) (lf 778321) (lf 778321))) (node (node (lf 9346855575561) (lf 3506477) (lf 6051207670890045292552) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 8043492068447412797464) (lf 134150485868566) (lf 7010555477762724118670)) (node (lf 61028197556239) (lf 7600977379558972555294) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314162220) (lf 8855401042256591503444) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 84628054252200188107210772) (lf 3440993) (lf 7305577262904345001996) (lf 84628054252200188107210772)) (node (lf 12416639143) (lf 7527172385566955733016) (lf 7453376408669798318116) (lf 12416639143)) (node (lf 134704470319253) (lf 8043681228427855724584) (lf 134704470319253) (lf 134704470319253)) (node (lf 138555110105300) (lf 9529729038) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 270367) (lf 8043465042451602014224) (lf 765690004797341710) (lf 270367)) (node (lf 12685058205) (lf 7822194192156302082076) (lf 134153707094086) (lf 12685058205)) (node (lf 67626341195803) (lf 7822338316140471222316) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732019261) (lf 6979592218) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 900812294652559497) (lf 3277077) (lf 16778535034) (lf 900812294652559497)) (node (lf 59926403915789) (lf 7896044212248988041232) (lf 129752305074196) (lf 59926403915789)) (node (lf 972891882211819656) (lf 7822176178857304195102) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810641) (lf 8043618185729653817398) (lf 1810641) (lf 1810641))) (node (node (lf 1543675923) (lf 3375425) (lf 9076536749378697986056) (lf 1543675923)) (node (lf 7583703057) (lf 8855193843688383250456) (lf 1107975676205760538) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 9150566932148176764958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740367253550) (lf 725156514947497992) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 50029725442059) (lf 3506545) (lf 6125057699778824273932) (lf 50029725442059)) (node (lf 3825639465) (lf 9150512885654113337368) (lf 9224434976534976888868) (lf 3825639465)) (node (lf 65426780905495) (lf 7896161319033439420456) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440087) (lf 725162013311025172) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 98967590600869) (lf 6198817656675055681552) (lf 91268994875406) (lf 98967590600869)) (node (lf 8523341855) (lf 6862999529118679597084) (lf 16375513192) (lf 8523341855)) (node (lf 1126021967399051474) (lf 7527082325669036064814) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872510601273245884) (lf 891802890870751265) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 24740957921293) (lf 3375389) (lf 1098993765584617505) (lf 24740957921293)) (node (lf 130304007577741) (lf 7896161305839299887120) (lf 1107966880113295380) (lf 130304007577741)) (node (lf 119860593524939) (lf 8043564129339985739806) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040911047) (lf 8043681238323460374586) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840614172431630340) (lf 3490121) (lf 130851011411976) (lf 83418980840614172431630340)) (node (lf 1523894) (lf 6862972505321892069400) (lf 16509747226) (lf 1523894)) (node (lf 14027448521) (lf 9371720700947792756776) (lf 14027448521) (lf 14027448521)) (node (lf 131407143362735) (lf 1071945231127920648) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 33537051025421) (lf 3219847) (lf 130851279847436) (lf 33537051025421)) (node (lf 1531963) (lf 6346391615862070296604) (lf 1071947978162110502) (lf 1531963)) (node (lf 8191327264458147414166) (lf 7527055302971760164908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 1157540562887917588) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282355879) (lf 6420223621556246741008) (lf 7748542316153569624078) (lf 12282355879)) (node (lf 516129) (lf 7600896313666168111132) (lf 9224281872839343685702) (lf 516129)) (node (lf 14832853197) (lf 7527172397661583638574) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 11140382753) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1630345) (lf 3293443) (lf 93469293740074) (lf 1630345)) (node (lf 6789194545579406164104) (lf 8043555114444149587984) (lf 9932324884) (lf 6789194545579406164104)) (node (lf 1515697) (lf 7896134290838605381660) (lf 9224480053213180903534) (lf 1515697)) (node (lf 14967070935) (lf 9372026949020989390894) (lf 14967070935) (lf 14967070935))) (node (node (lf 25840603766799) (lf 3457321) (lf 6124958618387998687240) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 9371648634557661675544) (lf 8781397859094644441110) (lf 91277957943850287122137102)) (node (lf 990906280989769868) (lf 8043618172535514284062) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 9298113886230101524552) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256632915856673923090) (lf 3391829) (lf 6051171644292049518604) (lf 10256632915856673923090)) (node (lf 134702322458773) (lf 7527091320773662916632) (lf 8781415881189735350308) (lf 134702322458773)) (node (lf 14631485651) (lf 7822239234749645635624) (lf 14631485651) (lf 14631485651)) (node (lf 2007157) (lf 88520082128908) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431771) (lf 5829855753602429288464) (lf 81373390077966) (lf 52231030431771)) (node (lf 8389107771) (lf 7527028272577902870556) (lf 9224281857446180896810) (lf 8389107771)) (node (lf 14564368537) (lf 9371765739143089799212) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791643) (lf 90162369667098) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 2105448) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 7822230214356251344912) (lf 91269397528596) (lf 1053944579064430763)) (node (lf 15503843527) (lf 9371927859933582409756) (lf 15503843527) (lf 15503843527)) (node (lf 1056861) (lf 7896107282434980642868) (lf 1056861) (lf 1056861))) (node (node (lf 44533509398537) (lf 3391797) (lf 7453160220494521352200) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 9371657641756916432920) (lf 909809595080851478) (lf 8781505959783715618958)) (node (lf 61029271330831) (lf 8043708244528061857822) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091565) (lf 9371927890719907987540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462601) (lf 3539297) (lf 9224038646573628030988) (lf 101715094462601)) (node (lf 12819292311) (lf 8043681219631762702360) (lf 8781541981979301953572) (lf 12819292311)) (node (lf 1098997070630109332) (lf 9371846801737359360040) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135043461982617780) (lf 891790796242821134) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1319071) (lf 6198808649475800924176) (lf 1071934784021938190) (lf 1319071)) (node (lf 16980091037) (lf 9371720694350722990108) (lf 129755928952906) (lf 16980091037)) (node (lf 67626072629275) (lf 9371864818334892130348) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 141303753916442) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 5033271307) (lf 3277079) (lf 1062958374515998790) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 7822320286348798918672) (lf 137448886583316) (lf 90673421238059478307602444)) (node (lf 118761216090248) (lf 9297915704756752678942) (lf 118761216090248) (lf 118761216090248)) (node (lf 1777825) (lf 9371846809433940754486) (lf 1777825) (lf 1777825))) (node (node (lf 5570224147) (lf 3506497) (lf 747672311913824264) (lf 5570224147)) (node (lf 16174686383) (lf 6420241640352802766872) (lf 1125991174495322138) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 9372026940224896368670) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 88519813054472) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50029859659787) (lf 3277175) (lf 9224110704167666089996) (lf 50029859659787)) (node (lf 8120639529) (lf 8855392002071987912728) (lf 7748398214159633039398) (lf 8120639529)) (node (lf 119311441748167) (lf 8043744278822639026216) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 1157515274120101908) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12081004709) (lf 6862900443329807499280) (lf 8781397854696597929998) (lf 12081004709)) (node (lf 12819325087) (lf 7822230220953321111580) (lf 134156257230956) (lf 12819325087)) (node (lf 1810525) (lf 9371756733043346669614) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 909817293339967524) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 42334217674757) (lf 3490077) (lf 130852689133672) (lf 42334217674757)) (node (lf 130304812884109) (lf 9298122862643030704144) (lf 891795194289274902) (lf 130304812884109)) (node (lf 1679437) (lf 7379508364282998194206) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 8043699252721969889338) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3293515) (lf 7453376393276635529224) (lf 117110136316053)) (node (lf 33538661720085) (lf 7822203197156533583896) (lf 111057654333466) (lf 33538661720085)) (node (lf 16174948557) (lf 7527055300772736909352) (lf 16174948557) (lf 16174948557)) (node (lf 8855513644349823500462) (lf 725157614727577612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85835946946058649289785356) (lf 3342715) (lf 7453376395475658784780) (lf 85835946946058649289785356)) (node (lf 67623924883483) (lf 6862900449926877265948) (lf 115460130095146) (lf 67623924883483)) (node (lf 1777753) (lf 9371729710346070769708) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 738672804677034006) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31338833174565) (lf 7527028265980833103888) (lf 1098956382189453326) (lf 31338833174565)) (node (lf 1056829) (lf 8855274910680699322396) (lf 9003083073541012045894) (lf 1056829)) (node (lf 16980353237) (lf 8043681231726390607918) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 891803996489564198) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 155659) (lf 2105597) (lf 1062940778772611105) (lf 155659)) (node (lf 57727112241161) (lf 9297915697060171284496) (lf 7305586274501646270484) (lf 57727112241161)) (node (lf 1056817) (lf 7600959364060951412764) (lf 1098989367538286666) (lf 1056817)) (node (lf 1826911) (lf 9371864819434403758126) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017453136196747268) (lf 3522847) (lf 1126029660020228204) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 6420169582758764707864) (lf 6125057705276382412822) (lf 1433647)) (node (lf 12249052440094493458444) (lf 7379517371482252951582) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8121032777) (lf 8043744288718243676218) (lf 8121032777) (lf 8121032777))) (node (node (lf 116560313417877) (lf 3490125) (lf 909801898499457032) (lf 116560313417877)) (node (lf 12416622757) (lf 9297942723055982067736) (lf 7305658340891777351716) (lf 12416622757)) (node (lf 8855378520966094717072) (lf 9297942731852075089960) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 738667307118895116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572181645) (lf 3473789) (lf 8781559983183671934988) (lf 121506572181645)) (node (lf 16845873339) (lf 7895918118056491204636) (lf 135251339690026) (lf 16845873339)) (node (lf 5973385289) (lf 7600869300864496861228) (lf 5973385289) (lf 5973385289)) (node (lf 68727731871803) (lf 891795194289332246) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1630359) (lf 3449251) (lf 13288128545) (lf 1630359)) (node (lf 828759099802157192) (lf 7527055287578597376016) (lf 1098959680723697684) (lf 828759099802157192)) (node (lf 9445588753034933305504) (lf 7896161312436369653788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 7896026217641687826484) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961593105863934074890) (lf 3260715) (lf 6124985639985762959368) (lf 9961593105863934074890)) (node (lf 105015105904807) (lf 6715326495137909162008) (lf 8781415873493153955862) (lf 105015105904807)) (node (lf 1695823) (lf 7527172388865490616350) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 9371900864724097204300) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 3424599) (lf 8781289767206029213708) (lf 118209782161559)) (node (lf 34638307581975) (lf 9150404799263056248856) (lf 115459727441956) (lf 34638307581975)) (node (lf 12544200349672429731860) (lf 7600896320263237877800) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8389566549) (lf 725160913396727822) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550765582) (lf 6715299469142098378768) (lf 7305586271203111387150) (lf 86441664369572614550765582)) (node (lf 8389107757) (lf 9297915703657241051164) (lf 9224443987032766529578) (lf 8389107757)) (node (lf 1794139) (lf 8043618180232095678508) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 1318938) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 10268844169) (lf 3326223) (lf 15972966510) (lf 10268844169)) (node (lf 26941055131661) (lf 7527091316375616405520) (lf 7453250299084138692628) (lf 26941055131661)) (node (lf 57730333745223) (lf 6420223629252828135454) (lf 57730333745223) (lf 57730333745223)) (node (lf 663585) (lf 9371864822732938641460) (lf 663585) (lf 663585))) (node (node (lf 97316511015053) (lf 3424567) (lf 74773770223624) (lf 97316511015053)) (node (lf 3288719377) (lf 6862945483724127797272) (lf 9224443976037650251798) (lf 3288719377)) (node (lf 114912858300559) (lf 8043735266125826129950) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218401956012) (lf 9372081028500401651824) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 765688905285713932) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 7600977376260437671960) (lf 8781559996377811468324) (lf 135801968320663)) (node (lf 48934106587159) (lf 9371864816135868874792) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975031351) (lf 88520216346638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078370853) (lf 7379400270195359711248) (lf 7453223274187839537166) (lf 29140078370853)) (node (lf 4228341791) (lf 7527055294175667142684) (lf 14093713490) (lf 4228341791)) (node (lf 138003542139091) (lf 7896161321232462676012) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 765702099425329185) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 5033385995) (lf 3424537) (lf 111057654333473) (lf 5033385995)) (node (lf 95119232770189) (lf 7600977371862391160848) (lf 909808495569223700) (lf 95119232770189)) (node (lf 1486237360156401674) (lf 8043555122140730982430) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 893033) (lf 9371873831031705026614) (lf 893033) (lf 893033))) (node (node (lf 29139004497941) (lf 3227975) (lf 8781415865796572561416) (lf 29139004497941)) (node (lf 16174686377) (lf 7527046284777389129752) (lf 13288128538) (lf 16174686377)) (node (lf 5436465169) (lf 6862963506918730334248) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735727) (lf 765700456466169864) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85232590831888008332066826) (lf 3424633) (lf 7748398199865981878284) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 9298122867041077215256) (lf 115459861659686) (lf 16711622839)) (node (lf 135804653068499) (lf 9298239969427482083368) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371592886) (lf 9932382228) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 161631833489447) (lf 7895918111459421437968) (lf 111060204470286) (lf 161631833489447)) (node (lf 12819226783) (lf 7822239228152575868956) (lf 137454926381166) (lf 12819226783)) (node (lf 6241820749) (lf 9297978763947629002798) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889951) (lf 1062939679260966945) (lf 140204578889951) (lf 140204578889951))))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 1107976778603741222) (lf 2483101701)) (node (lf 89464347826477860678565896) (lf 6715389541134645952528) (lf 8707538824106122330132) (lf 89464347826477860678565896)) (node (lf 1564849) (lf 8855337961075482624028) (lf 1062964968028962898) (lf 1564849)) (node (lf 6376087583) (lf 9298086850338686091310) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552966797) (lf 3211559) (lf 1126034055449444385) (lf 112711552966797)) (node (lf 61026049810471) (lf 7526974227183351070744) (lf 7748371183765775745046) (lf 61026049810471)) (node (lf 114912724082829) (lf 8043600158137004769310) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 9371927876426256826426) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 30238247673875) (lf 3539279) (lf 9002956938666584981512) (lf 30238247673875)) (node (lf 12685058197) (lf 7527082313574408159256) (lf 8781397866791225835556) (lf 12685058197)) (node (lf 1522263958689046546) (lf 7527082322370501181480) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 132507192107217) (lf 765700456734605324) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282853224588) (lf 3383707) (lf 8781596011980690964492) (lf 990895282853224588)) (node (lf 138001528610987) (lf 9297870667660967264284) (lf 8707755008982864412714) (lf 138001528610987)) (node (lf 8120901657) (lf 6863008545114027376684) (lf 8120901657) (lf 8120901657)) (node (lf 1702428837122097210) (lf 88520753217558) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13557309514) (lf 13745036271621)) (node (lf 1342097980676988938) (lf 8043564121643404345360) (lf 6272631656766815633428) (lf 1342097980676988938)) (node (lf 179226167279687) (lf 8043744272225569259548) (lf 179226167279687) (lf 179226167279687)) (node (lf 9371950412022486253726) (lf 7600896326860307644468) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 13892968591) (lf 3391789) (lf 666607518621007880) (lf 13892968591)) (node (lf 131404458746027) (lf 7600770210677578252312) (lf 10067181590) (lf 131404458746027)) (node (lf 52232104534087) (lf 8043681222930297585694) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930605) (lf 9298122896727891165262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13745439023113) (lf 3318163) (lf 6124985642184786214924) (lf 13745439023113)) (node (lf 11437512784544570728486) (lf 7600896311467144855576) (lf 134151425392676) (lf 11437512784544570728486)) (node (lf 134704738771155) (lf 7600959370658021179432) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028021) (lf 738678859104550926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 999903581619609742) (lf 7600743184681767469072) (lf 8781325797102559870990) (lf 999903581619609742)) (node (lf 12685107357) (lf 6862963500321660567580) (lf 13288407110) (lf 12685107357)) (node (lf 67626206978075) (lf 7896107278036934131756) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 111061479538714) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13490135177) (lf 3457297) (lf 17248977012) (lf 13490135177)) (node (lf 33538124898317) (lf 9371765723749927010320) (lf 111060607123476) (lf 33538124898317)) (node (lf 99135754527527676485877768) (lf 7379454321087469649950) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827025) (lf 9371900851529957670964) (lf 1827025) (lf 1827025))) (node (node (lf 7674638256168252850316) (lf 3391803) (lf 7748371176069194350600) (lf 7674638256168252850316)) (node (lf 7583703085) (lf 7822176175558769311768) (lf 945846087204503578) (lf 7583703085)) (node (lf 131406606491851) (lf 9298122870339612098590) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 91270270689318) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 3441009) (lf 76972793479180) (lf 32437673631771)) (node (lf 3825655849) (lf 7896134288639582126104) (lf 1071946878650482724) (lf 3825655849)) (node (lf 47834326425623) (lf 8855364989270316662824) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672231) (lf 1098966829294845966) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3020201989) (lf 8043483056850111528976) (lf 9076536752677232869390) (lf 3020201989)) (node (lf 8523341879) (lf 8043564128240474112028) (lf 137453047332946) (lf 8523341879)) (node (lf 138003676356811) (lf 9371909854331165917228) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345131196) (lf 11007172644) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 42332338626571) (lf 3195163) (lf 1107996569813041226) (lf 42332338626571)) (node (lf 130303739125901) (lf 7822347307946563190800) (lf 8781596016378737475604) (lf 130303739125901)) (node (lf 129207314784459) (lf 7600842271570151194654) (lf 129207314784459) (lf 129207314784459)) (node (lf 892965) (lf 9298122883533751631926) (lf 892965) (lf 892965))) (node (node (lf 46732801122309) (lf 3375433) (lf 115457848393736) (lf 46732801122309)) (node (lf 12483739828) (lf 9371720692151699734552) (lf 15838576666) (lf 12483739828)) (node (lf 5436416017) (lf 7822194198753371848744) (lf 5436416017) (lf 5436416017)) (node (lf 131407411798191) (lf 909815644542287880) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 15944730714125) (lf 3539321) (lf 115458116829196) (lf 15944730714125)) (node (lf 12416524441) (lf 9372062965723380514840) (lf 137450094542886) (lf 12416524441)) (node (lf 135804116164759) (lf 6715398563727063498796) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950812216) (lf 909815645347594260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 127005338443943) (lf 9297870661063897497616) (lf 134149948997646) (lf 127005338443943)) (node (lf 516157) (lf 9371765730346996776988) (lf 909835983359918150) (lf 516157)) (node (lf 6241755165) (lf 8043618181331607306286) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 1157562554194542628) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1171593) (lf 3252619) (lf 891806195512819754) (lf 1171593)) (node (lf 97318121824393) (lf 7600833256674315042832) (lf 738671705165348884) (lf 97318121824393)) (node (lf 1548465) (lf 7822338307344378200092) (lf 1071986461069115496) (lf 1548465)) (node (lf 8523604047) (lf 9371900848231422787630) (lf 8523604047) (lf 8523604047))) (node (node (lf 112161730035853) (lf 3326247) (lf 630578721601978376) (lf 112161730035853)) (node (lf 61026049777679) (lf 8043483061248158040088) (lf 9224110709665224228886) (lf 61026049777679)) (node (lf 130306155323533) (lf 7600896314765679738910) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 9371873840927309676616) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 3293523) (lf 9003074032256896827400) (lf 47832447000599)) (node (lf 16443154581) (lf 9371756720948718764056) (lf 7305676355290286866468) (lf 16443154581)) (node (lf 119861130461395) (lf 9371756729744811786280) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107209818288) (lf 909815644810723340) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 52228882915351) (lf 3506559) (lf 9224479999337111142412) (lf 52228882915351)) (node (lf 4094124085) (lf 6715371533333206204444) (lf 8707773023381373927466) (lf 4094124085)) (node (lf 14564384921) (lf 7822239236948668891180) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 1098966829831716886) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 852001) (lf 22541666230281)) (node (lf 129204361732267) (lf 6715425569931664982032) (lf 8781388850795878055956) (lf 129204361732267)) (node (lf 13893181639) (lf 8855419025868775440412) (lf 13893181639) (lf 13893181639)) (node (lf 1056863) (lf 7527172400960118521908) (lf 1056863) (lf 1056863))) (node (node (lf 26939175854089) (lf 3359023) (lf 6124994647185017716744) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 8855148807692109463576) (lf 135249997512726) (lf 8781505959783715651750)) (node (lf 61029271330887) (lf 8043699237328807100446) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104396091627) (lf 9298122900026426048596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84628054252200188107210760) (lf 3473761) (lf 7453151215494289850380) (lf 84628054252200188107210760)) (node (lf 12416639127) (lf 7600959361861928157208) (lf 7748524313849688014884) (lf 12416639127)) (node (lf 134704738771093) (lf 8855337967672552390696) (lf 134704738771093) (lf 134704738771093)) (node (lf 138555110105268) (lf 10805690382) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 270365) (lf 9297843639466133225488) (lf 891790796242763790) (lf 270365)) (node (lf 16980091061) (lf 7895981168451274506268) (lf 135253218738246) (lf 16980091061)) (node (lf 67626072694859) (lf 7896125292435443646508) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 10805379098) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1006739467) (lf 3293461) (lf 909835987185123398) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 8043618164838932889616) (lf 130851816718356) (lf 90671650296583557193433100)) (node (lf 114362699792520) (lf 7895963155152276619294) (lf 114362699792520) (lf 114362699792520)) (node (lf 1810593) (lf 7822320307239519846454) (lf 1810593) (lf 1810593))) (node (node (lf 1812111379) (lf 3408193) (lf 9224110701968642834440) (lf 1812111379)) (node (lf 11879702701) (lf 9150341748868272947224) (lf 1125990074983677978) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 9298140884738121613342) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648379043718479918) (lf 725157614459142152) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 50031738724379) (lf 3539313) (lf 6272631652368769122316) (lf 50031738724379)) (node (lf 3825639449) (lf 9298086838244058185752) (lf 9224443983734231646244) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 8043735271623384268840) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775440055) (lf 88520618360852) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 98967590600869) (lf 6346391609265000529936) (lf 7305658328797149446158) (lf 98967590600869)) (node (lf 96114251522628260181950494) (lf 7379508363183486566428) (lf 16509747304) (lf 96114251522628260181950494)) (node (lf 1126021967399051466) (lf 7600869301964008489006) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2089087) (lf 891802896977936420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42333143965709) (lf 3391773) (lf 1098993768604794962) (lf 42333143965709)) (node (lf 103915460010125) (lf 9298113855443775946768) (lf 747680004065935382) (lf 103915460010125)) (node (lf 128656686547147) (lf 8855220868584682405918) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040911015) (lf 8855337977568157040698) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840616371454885892) (lf 3195211) (lf 134149546344456) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 7379481339386699038744) (lf 16778215450) (lf 1482805)) (node (lf 16174948559) (lf 6641611585233067819048) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 1107974028146950152) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237069837) (lf 3244411) (lf 134149814779916) (lf 51129237069837)) (node (lf 33539064422427) (lf 6420178592157042720796) (lf 9224443984833743274022) (lf 33539064422427)) (node (lf 9076770979996205891734) (lf 7600842279266732589100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315284696) (lf 1071945231933227028) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 127005875364007) (lf 6641584550441164013584) (lf 909805197034340366) (lf 127005875364007)) (node (lf 1056831) (lf 7822257242551085383708) (lf 945864780378947654) (lf 1056831)) (node (lf 16980353243) (lf 7600959373956556062766) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 11141390374) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1237135) (lf 3318163) (lf 1062942981353209898) (lf 1237135)) (node (lf 828759099802173604) (lf 9371720687753653223440) (lf 891794094777647124) (lf 828759099802173604)) (node (lf 1515681) (lf 8043708243428550230044) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 9372080992216517935150) (lf 14967070927) (lf 14967070927))) (node (node (lf 43432789811215) (lf 3506473) (lf 78074452492296) (lf 43432789811215)) (node (lf 97318524510375) (lf 6198817661073102192664) (lf 9224119716864478986262) (lf 97318524510375)) (node (lf 1062963875027697804) (lf 8855274911780210950174) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943787) (lf 9371900862525073948744) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777031044749778962) (lf 3424597) (lf 6272532573176966791180) (lf 10256777031044749778962)) (node (lf 9002857885867424645268) (lf 7600878297068635340824) (lf 9076563786369625047076) (lf 9002857885867424645268)) (node (lf 1744981) (lf 7896026211044618059816) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1062926485121409036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 34636696838159) (lf 6198790635077291409424) (lf 7453151216593801478158) (lf 34636696838159)) (node (lf 4094074925) (lf 7600815248872875294748) (lf 945849387216158762) (lf 4094074925)) (node (lf 16711885001) (lf 7527109346167288709164) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 90170758299674) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 9740061028098951421956) (lf 3211535) (lf 15838576673) (lf 9740061028098951421956)) (node (lf 128654538801323) (lf 7896017190651223769104) (lf 7748380189865518874644) (lf 128654538801323)) (node (lf 1035945575865450695) (lf 9298239962830412316700) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 761889) (lf 9371846808334429126708) (lf 761889) (lf 761889))) (node (node (lf 82209907429036952849072140) (lf 3424565) (lf 675614717875765256) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 6346436649659320827928) (lf 9002920917566147346454) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 9150512888952648220702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 9372026969911710318676) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715094446217) (lf 3178861) (lf 82472767504396) (lf 101715094446217)) (node (lf 16577454263) (lf 8855337958876459368472) (lf 9002902910864219226148) (lf 16577454263)) (node (lf 1098999269653364884) (lf 7600977385056530694184) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 891801246435426318) (lf 2023543) (lf 2023543))) (node (node (lf 1319069) (lf 6346382602065745772560) (lf 1098956382188814350) (lf 1319069)) (node (lf 9298010295745849426076) (lf 6641611578635998052380) (lf 130855440597066) (lf 9298010295745849426076)) (node (lf 104576584825608357357961290) (lf 7822347323339725979692) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 137449758998554) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1812062219) (lf 3293463) (lf 1071965573770756166) (lf 1812062219)) (node (lf 97318390292645) (lf 7896107262643771342864) (lf 7453376399873705295892) (lf 97318390292645)) (node (lf 1663051) (lf 6862963501421172195358) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 7822338321638029361206) (lf 1712289) (lf 1712289))) (node (node (lf 5570256915) (lf 3522881) (lf 8781397851398063046664) (lf 5570256915)) (node (lf 11879686313) (lf 6641602569237720039448) (lf 11408850970) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 9372080983420424912926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 738665108095639560) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 3309943) (lf 91268860657676) (lf 50031738740763)) (node (lf 8120639513) (lf 9371900836136794882072) (lf 8781415882289246978086) (lf 8120639513)) (node (lf 135804250415315) (lf 8855401018067335692328) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 747686058761961492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 7379409277394614468624) (lf 93468018163726) (lf 1368103)) (node (lf 17114325179) (lf 8043591149838238384156) (lf 135255768875116) (lf 17114325179)) (node (lf 6241869909) (lf 7379517380278345973806) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 945846087204503585) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42334217805837) (lf 3522845) (lf 135250735710312) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 9372080975723843518480) (lf 82470351618070) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 7527082316872943042590) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 7822347331036307374138) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 117110136348821) (lf 3342667) (lf 891787499989942280) (lf 117110136348821)) (node (lf 64325524299813) (lf 7895990173451506008088) (lf 1098989367538040858) (lf 64325524299813)) (node (lf 14027432081) (lf 7600842277067709333544) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762365821102) (lf 725160913262510092) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85837127537679366701088780) (lf 3375485) (lf 891789699013197836) (lf 85837127537679366701088780)) (node (lf 11585104751533025091626) (lf 7379409283991684235292) (lf 11409358890) (lf 11585104751533025091626)) (node (lf 5973401685) (lf 6715425585324827770924) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410180837560) (lf 738678859641421846) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 22542605918217) (lf 7600815242275805528080) (lf 6051207677487115059220) (lf 22542605918217)) (node (lf 466993) (lf 9150422815860589019164) (lf 945866979402203210) (lf 466993)) (node (lf 14832803997) (lf 8855337970971087274030) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 909818394999078950) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 141838208024580) (lf 2105593) (lf 1062940782329954342) (lf 141838208024580)) (node (lf 57727112224777) (lf 9371702673355143708688) (lf 7453160227091591118868) (lf 57727112224777)) (node (lf 96718788214909369626001440) (lf 7822320292945868685340) (lf 1107996566927245386) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 7822347324439237607470) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293082253) (lf 3178789) (lf 1126030756914511905) (lf 95118293082253)) (node (lf 26941189349415) (lf 6715317487938654404632) (lf 6272631657866327261206) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 7600878300367170224158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047028777) (lf 8855419042361449857082) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087519273109) (lf 3359055) (lf 9002920909869565952008) (lf 954862087519273109)) (node (lf 12416622741) (lf 9371729699350954491928) (lf 7453232293481722200100) (lf 12416622741)) (node (lf 1728595) (lf 9371729708147047514152) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 738678858970333196) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 846764701413179532) (lf 3506557) (lf 9002920912068589207564) (lf 846764701413179532)) (node (lf 138001394393259) (lf 8043492070646436053020) (lf 137450362978346) (lf 138001394393259)) (node (lf 8120901717) (lf 7822230229749414133804) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 891801246972297238) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1630375) (lf 3482023) (lf 13288874054) (lf 1630375)) (node (lf 1400875) (lf 7600842263873569800208) (lf 1107966880112656404) (lf 1400875)) (node (lf 1630279) (lf 8043735265026314502172) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 9371765743541136310324) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593105864873598986) (lf 3309867) (lf 81372987424776) (lf 9961593105864873598986)) (node (lf 96218744414351) (lf 6862900447727854010392) (lf 108861718052886) (lf 96218744414351)) (node (lf 44535523139655) (lf 7600959365160463040542) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 7896161339924160348238) (lf 8389533805) (lf 8389533805))) (node (node (lf 118209782210711) (lf 3539287) (lf 9076437672385918910476) (lf 118209782210711)) (node (lf 65425170161703) (lf 9297978751853001097240) (lf 11006705700) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 7822257249148155150376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 725162012908371982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 855771900802154638) (lf 6862873421732043227152) (lf 7453160223793056235534) (lf 855771900802154638)) (node (lf 8389107741) (lf 9371702679952213475356) (lf 9224480015829785559082) (lf 8389107741)) (node (lf 67626206978131) (lf 7527172396562072010796) (lf 67626206978131) (lf 67626206978131)) (node (lf 1144052860663316666) (lf 2105370) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11342585993) (lf 3375377) (lf 16375513121) (lf 11342585993)) (node (lf 33538124898341) (lf 7822239221555506102288) (lf 7748398204264028389396) (lf 33538124898341)) (node (lf 48933166964745) (lf 6641584558137745408030) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 7822347327737772490804) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 97316510998665) (lf 3506487) (lf 1098953083653931016) (lf 97316510998665)) (node (lf 7583703087) (lf 7379454317788934766616) (lf 11006148634) (lf 7583703087)) (node (lf 122609439695047) (lf 8855392005370522796062) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135037413930401964) (lf 88520216551438) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 9395453964) (lf 7969822190145161560200)) (node (lf 9076653869361651826838) (lf 7896125281440327368728) (lf 9224281854147646013476) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 7822347321140702724136) (lf 48934106488855) (lf 48934106488855)) (node (lf 1684415537923154006) (lf 1062927584633036814) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 24741763391493) (lf 7600761199080276983824) (lf 738668411193950222) (lf 24741763391493)) (node (lf 8523341883) (lf 7600842270470639566876) (lf 130855977467986) (lf 8523341883)) (node (lf 138003542139083) (lf 8043735273822407524396) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 765702107411333156) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 5033517067) (lf 3473689) (lf 111061479784522) (lf 5033517067)) (node (lf 130303739125925) (lf 7896125277042280857616) (lf 9002920916466635718676) (lf 130303739125925)) (node (lf 1486237360290619402) (lf 9297933719155262193694) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 958569) (lf 7896161326730020814902) (lf 958569) (lf 958569))) (node (node (lf 46731190542357) (lf 3260743) (lf 9076563770976462258184) (lf 46731190542357)) (node (lf 16174686353) (lf 7600833261072361553944) (lf 13556596762) (lf 16174686353)) (node (lf 5436448841) (lf 7379472340983537303592) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 10805641224) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 85232590957988797898440714) (lf 3449251) (lf 9076563773175485513740) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 9371909843336049639448) (lf 11140923430) (lf 12416622761)) (node (lf 122609976631447) (lf 9372026945722454507560) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028512710705334) (lf 10805739540) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 161631833538599) (lf 8043492064049366286352) (lf 115458251046926) (lf 161631833538599)) (node (lf 17114325167) (lf 7896026204447548293148) (lf 135256305746036) (lf 17114325167)) (node (lf 8389369941) (lf 9371765740242601426990) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 1098968476816801825) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1409392645) (lf 3195139) (lf 1125991177113255974) (lf 1409392645)) (node (lf 97318121824421) (lf 6862963493724590800912) (lf 8781325800401094754324) (lf 97318121824421)) (node (lf 1564833) (lf 9298059818845317169180) (lf 1071972167417921618) (lf 1564833)) (node (lf 6376054863) (lf 9371873826633658515502) (lf 6376054863) (lf 6376054863))) (node (node (lf 94568470151309) (lf 3227943) (lf 5534653800828964536328) (lf 94568470151309)) (node (lf 34637770743823) (lf 7600761203478323494936) (lf 738672809240461334) (lf 34637770743823)) (node (lf 130306960629963) (lf 9297978755151535980574) (lf 130306960629963) (lf 130306960629963)) (node (lf 66527500509225) (lf 7822338331533634011208) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47830433718291) (lf 3195219) (lf 1062924286098735112) (lf 47830433718291)) (node (lf 16443220149) (lf 7600869289869380583448) (lf 9002758795676143108132) (lf 16443220149)) (node (lf 1522266157712302098) (lf 7600869298665473605672) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 132507192107185) (lf 10805673996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8117414157133615890572) (lf 3408255) (lf 9224317869750525509644) (lf 8117414157133615890572)) (node (lf 16845856939) (lf 9371657643955939688476) (lf 9002902914162754109482) (lf 16845856939)) (node (lf 14564384981) (lf 7379517379178834346028) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936633724986) (lf 141297311350806) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 22541129293829) (lf 3178761) (lf 13557047370) (lf 22541129293829)) (node (lf 1342104577746755594) (lf 8855220860888101011472) (lf 90169885884436) (lf 1342104577746755594)) (node (lf 179226167328839) (lf 8855401011470265925660) (lf 179226167328839) (lf 179226167328839)) (node (lf 778333) (lf 7822257255745224917044) (lf 778333) (lf 778333))) (node (node (lf 927837191354318991) (lf 3440941) (lf 9002677715489687502856) (lf 927837191354318991)) (node (lf 131403384971407) (lf 7822131139562495524888) (lf 129752439291926) (lf 131403384971407)) (node (lf 61028197556295) (lf 9150485867354883948574) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 9371909873022863589454) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 31337759301641) (lf 3375457) (lf 6272559594774731063308) (lf 31337759301641)) (node (lf 11437512784544570728470) (lf 7896044216647034552344) (lf 135250937036836) (lf 11437512784544570728470)) (node (lf 119311307530389) (lf 7822320299542938452008) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641074869) (lf 747686058359308302) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191210140627843072142) (lf 7822104113566684741648) (lf 9002686725987477143566) (lf 8191210140627843072142)) (node (lf 16980091067) (lf 7379472334386467536924) (lf 129755660517446) (lf 16980091067)) (node (lf 52232909905947) (lf 9371846803936382615596) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084845) (lf 115459526115354) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 92919001391241) (lf 3490065) (lf 16509747233) (lf 92919001391241)) (node (lf 59926403964941) (lf 7527109330774125920272) (lf 115458653700116) (lf 59926403964941)) (node (lf 12101532535098593320968) (lf 7527028273677414498334) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1826977) (lf 9371909858729212428340) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252850312) (lf 3211583) (lf 738665112659066888) (lf 7674638256168252850312)) (node (lf 3288670225) (lf 7895963151853741735960) (lf 90166933094426) (lf 3288670225)) (node (lf 122609439694991) (lf 9371909846634584522782) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 1319041) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50029859676187) (lf 3457393) (lf 1098955282677186572) (lf 50029859676187)) (node (lf 3825655833) (lf 8043708241229526974488) (lf 8781713118765142343716) (lf 3825655833)) (node (lf 65426781003799) (lf 9298086847040151207976) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 1107974028549603342) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10773132750418941878276) (lf 9150287701274697891856) (lf 9224110705267177717774) (lf 10773132750418941878276)) (node (lf 4228243487) (lf 9297942725255005323292) (lf 15838576744) (lf 4228243487)) (node (lf 138003407855819) (lf 9371927868729675431980) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 11006910500) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 42333143932939) (lf 3244315) (lf 115455700910113) (lf 42333143932939)) (node (lf 97318390243469) (lf 7896134284241535614992) (lf 9224317874148572020756) (lf 97318390243469)) (node (lf 129207314800843) (lf 7822203200455068467230) (lf 129207314800843) (lf 129207314800843)) (node (lf 958501) (lf 9372026953419035902006) (lf 958501) (lf 958501))) (node (node (lf 83417800140907063963435012) (lf 3424585) (lf 9127657480) (lf 83417800140907063963435012)) (node (lf 1491124) (lf 6641611576436974796824) (lf 15972810778) (lf 1491124)) (node (lf 7583965201) (lf 7895981175048344272936) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452495) (lf 945844441561317384) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 33537051025429) (lf 3187075) (lf 9396092940) (lf 33537051025429)) (node (lf 16711622825) (lf 9372080980121890029592) (lf 891803992664358950) (lf 16711622825)) (node (lf 135804116066455) (lf 6862972516317008347180) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445145505848) (lf 1157536164841340948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282306727) (lf 9371657637358869921808) (lf 135249460641806) (lf 12282306727)) (node (lf 516153) (lf 7379535384781250838556) (lf 8781560015069509140550) (lf 516153)) (node (lf 8389369885) (lf 9297996778346138517550) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 765703206922960934) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1237129) (lf 3260675) (lf 909820594022334506) (lf 1237129)) (node (lf 97318121808009) (lf 7822194185559232315408) (lf 747678904554307604) (lf 97318121808009)) (node (lf 1548449) (lf 8043699236229295472668) (lf 1099009158747635816) (lf 1548449)) (node (lf 6375989279) (lf 9298122879135705120814) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453732493) (lf 3408169) (lf 9002641686692668473352) (lf 918828892453732493)) (node (lf 91276186993368266130636814) (lf 8855139800492854706200) (lf 6272640665065582018582) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 7822257243650597011486) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 7896161336625625464904) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 3342675) (lf 9003083039456151584776) (lf 30238650327059)) (node (lf 101716973625493) (lf 6863008534118911098904) (lf 7453250307880231714852) (lf 101716973625493)) (node (lf 14363033811) (lf 7379517376979811090472) (lf 14363033811) (lf 14363033811)) (node (lf 1153054011731607728) (lf 945844441829752844) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 34636696870927) (lf 3539327) (lf 6051198666989325418510) (lf 34636696870927)) (node (lf 4094124077) (lf 6862945485923151052828) (lf 8781559999676346351658) (lf 4094124077)) (node (lf 14564368585) (lf 7896026213243641315372) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163835) (lf 1107974029086474262) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 40133852274697) (lf 3178765) (lf 1319016) (lf 40133852274697)) (node (lf 129205167038635) (lf 7379508356586416799760) (lf 9224110708565712601108) (lf 129205167038635)) (node (lf 127008023060679) (lf 9150566931048665137180) (lf 127008023060679) (lf 127008023060679)) (node (lf 778273) (lf 7600959377255090946100) (lf 778273) (lf 778273))) (node (node (lf 44531361898505) (lf 3506479) (lf 6272568599774962565128) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 9150296712871999160344) (lf 137449020801046) (lf 8781442908838841073806)) (node (lf 52232104501263) (lf 7822347315643144585246) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639757) (lf 9371909876321398472788) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84628054252200188107194376) (lf 3490145) (lf 666609717644263436) (lf 84628054252200188107194376)) (node (lf 16577405111) (lf 7822320290746845429784) (lf 891802893152731172) (lf 16577405111)) (node (lf 1098999269854716114) (lf 9150485872852442087464) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136355885252788) (lf 9530515470) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 270361) (lf 9371630615761105649680) (lf 909805195020681230) (lf 270361)) (node (lf 12684992669) (lf 8043555121041219354652) (lf 115462277578826) (lf 12684992669)) (node (lf 50033349713947) (lf 8043699245025388494892) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 130852689133594) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1812045835) (lf 3211543) (lf 945864784204152902) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 7527172381168909221904) (lf 134150351650836) (lf 90673421238059478307651620)) (node (lf 118760746303624) (lf 8043537107742221467678) (lf 118760746303624) (lf 118760746303624)) (node (lf 1777873) (lf 7896107283534492270646) (lf 1777873) (lf 1777873))) (node (node (lf 5570207763) (lf 3440961) (lf 91268592222216) (lf 5570207763)) (node (lf 11879702697) (lf 9297915701458217795608) (lf 765703198936973338) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 9371927861033094037534) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740299874350) (lf 725160912994074632) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 32437673615379) (lf 3211639) (lf 90169349013516) (lf 32437673615379)) (node (lf 8120639541) (lf 9371873814539030609944) (lf 9224480012531250675748) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 9298113868637915480104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 141297176494100) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11544101029) (lf 6420178585559972954128) (lf 7453232281387094294542) (lf 11544101029)) (node (lf 12819325111) (lf 7527082315773431414812) (lf 16778215528) (lf 12819325111)) (node (lf 1126020867820241098) (lf 7822230230848925761582) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 69827243729007) (lf 909817289648668705) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 42334217707533) (lf 3440925) (lf 1108000967859552338) (lf 42334217707533)) (node (lf 130304812884133) (lf 9371900831738748370960) (lf 765694402843852822) (lf 130304812884133)) (node (lf 128657491853515) (lf 9371729702649489375262) (lf 128657491853515) (lf 128657491853515)) (node (lf 16577781959) (lf 7600977394952135344186) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 3244363) (lf 135249057988616) (lf 99516339658901)) (node (lf 31339638464533) (lf 7527055291976643887128) (lf 108858631045146) (lf 31339638464533)) (node (lf 14027448465) (lf 6715398561528040243240) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762366017742) (lf 1125988426656464904) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51131384569883) (lf 3277179) (lf 135249326424076) (lf 51131384569883)) (node (lf 67624059232283) (lf 6641539521041959993372) (lf 108863060230186) (lf 67624059232283)) (node (lf 9076798002144061472918) (lf 7822203208151649861676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284664) (lf 1125988427461771284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1035927981531660455) (lf 6862945479326081286160) (lf 945833994053369870) (lf 1035927981531660455)) (node (lf 499761) (lf 7896044218846057807900) (lf 9002956972751445442630) (lf 499761)) (node (lf 14832853149) (lf 7822320302841473335342) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 11141128230) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1368207) (lf 3326211) (lf 1071950180607967274) (lf 1368207)) (node (lf 792726454291169416) (lf 6641611572038928285712) (lf 81370839990292) (lf 792726454291169416)) (node (lf 2105529) (lf 8855364982673246896156) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 7379517383576880857140) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863553039) (lf 3522857) (lf 639585920856735752) (lf 43433863553039)) (node (lf 97318524510351) (lf 6346391613663047041048) (lf 93468555034646) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 9150422816960100646942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250187) (lf 9298122893429356281928) (lf 16846250187) (lf 16846250187))) (node (node (lf 10256777044238889312274) (lf 3490133) (lf 78074720927756) (lf 10256777044238889312274)) (node (lf 1499191) (lf 7822239225953552613400) (lf 9224137738959569895460) (lf 1499191)) (node (lf 48933972369429) (lf 9297978760649094119464) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 1071945231396356108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 52228882882575) (lf 6346364587667236257808) (lf 6124994650483552600078) (lf 52228882882575)) (node (lf 4094074909) (lf 7822176177757792567324) (lf 1071950177185366058) (lf 4094074909)) (node (lf 14564270233) (lf 7600896322462261133356) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 141298250317850) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 9740205143287027277828) (lf 3244303) (lf 15839010924) (lf 9740205143287027277828)) (node (lf 128655344107691) (lf 8043591143241168617488) (lf 747678908983590932) (lf 128655344107691)) (node (lf 1646665) (lf 9298275991627431346204) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 7600977391653600460852) (lf 729169) (lf 729169))) (node (node (lf 82209907429036952849072136) (lf 3473717) (lf 8781325793804024987656) (lf 82209907429036952849072136)) (node (lf 1450033) (lf 6420223625954293252120) (lf 945838392099880982) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 9298086841542593069086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 9372081013107238862932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6789122479188201341064) (lf 3211631) (lf 675616916899020812) (lf 6789122479188201341064)) (node (lf 12282290327) (lf 9150485864056349065240) (lf 9076689887159191650340) (lf 12282290327)) (node (lf 1098999269854716052) (lf 7822338313941447966760) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 69827109511255) (lf 909815644944941070) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319065) (lf 6420169578360718196752) (lf 1107963581577773070) (lf 1319065)) (node (lf 1564735) (lf 6715398554930970476572) (lf 134153975529546) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 7896134299634698403884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 747687700647411745) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2885804043) (lf 3326231) (lf 1107994370789785670) (lf 2885804043)) (node (lf 97318390292621) (lf 8855337954478412857360) (lf 7748524305053594992660) (lf 97318390292621)) (node (lf 50033081294923) (lf 7379472335485979164702) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 9371864823832450269238) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1220629) (lf 3547567) (lf 9224119709167897591816) (lf 1220629)) (node (lf 11879686289) (lf 6715389545532692463640) (lf 93465468026906) (lf 11879686289)) (node (lf 5436465229) (lf 6420241649148895789096) (lf 5436465229) (lf 5436465229)) (node (lf 132507192058063) (lf 738665114336788488) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 50031738707987) (lf 3342711) (lf 93467883945996) (lf 50031738707987)) (node (lf 12416639157) (lf 8043744270026546003992) (lf 9224137740059081523238) (lf 12416639157)) (node (lf 119311441748119) (lf 9298122875837170237480) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1157516373631746068) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 7526983229984559317008) (lf 765690008958222350) (lf 30239724216359)) (node (lf 12819292335) (lf 9371756723147742019612) (lf 137454792163436) (lf 12819292335)) (node (lf 6241869901) (lf 7527091332868290822190) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 945846092506480676) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 80999653353768227677749252) (lf 3359007) (lf 137449758998632) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 5829873772398985314328) (lf 1062931982679490582) (lf 8707709976289488486564)) (node (lf 51132458688525) (lf 7600869293167915466782) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121098345) (lf 8043708259921224646714) (lf 8121098345) (lf 8121098345))) (node (node (lf 98966516727957) (lf 3375437) (lf 8707754990291166740488) (lf 98966516727957)) (node (lf 11363464596172608667668) (lf 8043564126041450856472) (lf 1126035154961088538) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 7822203205952626606120) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762097385646) (lf 1157506477490077708) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 9002902897670079692812) (lf 85837127663781805736280084)) (node (lf 11585104751533025091610) (lf 7526983236581629083676) (lf 129753781469226) (lf 11585104751533025091610)) (node (lf 5973401673) (lf 6862999537914772619308) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 747686058896179222) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 7822176171160722800656) (lf 6124994653782087483412) (lf 57727112241189)) (node (lf 466977) (lf 9297996768450533867548) (lf 8781596046065551425610) (lf 466977)) (node (lf 16980353229) (lf 9150485876150976970798) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 945847192018108454) (lf 1056889) (lf 1056889)))))))
set_option maxRecDepth 524288 in
private def p36056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206442b8871273516f62d285b70b7616f2483d38511ff1a643c5c6710cc516f6017802d26a207740848031016200340158001011e024423d878b0b7a216e21588e3102223d4231480d8fc619c43b4478b84ca18d49a493570d6712ec01446358d4223fa2ded38526ee4dec25dc5690a3511b6142816b00160034a48934509761dfc0478091048611ec2de842b0c6a11b4132932f26424cac99186770aab1a6c331446d8aaa4ddc2368469120e4e049c2931324861c0413a83110fda0e4417845bd80160024001800111c2238c473880d1022206449e886d10b605a408d8399064216f4a5c88010d6518d6047878b26ee18d42aad399262e491413a831105e20bbc19e8390897705ac006944f085612ec047809112e2099499c846d0aaa09024b8d377120e25c42368469270e4e049c287e30e01513e00580090006000447188e710222064436885b273705a408d839906fa522c9c6c98d11954d46001832b29494d162d281dd02d60424006802b268a109c0145345811e4d143c5c26526424c8c351878aa68b4ddc9bc8635a70218d499fc69b08f112ee04784bb04ca4ce435193210f171e2c23c5339a68a4d1c34e88ff871e090225dd377120e25c425d88fe92e34e5c9cd89238d32198a3c5c4c9265518d69bc84bb89924e0211bc02f03220004a5484bb005e00b40c8948906560c7ca4e816b016200340018237292212cc25885bb03c6224440c885b023a1504047863504ca09b499c9351269e4d4c33b878a8c6b18d4483938727021e2c9c24635a62a09e49c64237805e08dc49e880d297d15561c79330846f12942aa83a707f612ec0aa800d0012002c0dc80b5293a00bc0168191291252c4195831f03ba05ac08480b1013200ac31a84b308be12c42dd86b30e06199411b478b8fc61da211bc08f0f16099411b8923267619c499f49238ce64d3211bc2f3071e08cc11b86fb26a91e2e3c58029120f19cc33b93a28f174e1c9c0944f270918d62f1800d0012002c0dc80b5005e00b4a4494b1064a0cac18f816b03c612942d2802d016a02dc0dc80b100120034001888d1122204440c897110b60474a558635011e024423d86b30e0a1b2c3c5890704ca0bcc1c7823708f24d1a483d39311ff11e434f93868c6b182425e8907105a23fc4a494af0d66199438445558976178c0068009001606e405a949d005e00b40c8948929620c94190816b2972522c0c1882d10ea21e44918823104e235448194a3005e064400094a91002190431a802f005a0644a44832b016e02c4004800d000652bca5f880d127a1acca488555291e04722aac4b10b6e1552a5fc88b03c552be22f8484897700bc0c88001097652a6053883f102a223c0f15491811e0244a57826504da4ca225dc02f0322000c00084bb073252a2a27c7e30d321bda25dd49d005e064400180012952002400581b9016a00bc0169489291620b44c5892311960c8419294b90656000c1be944f097612e40f1888d1122204440c890f12e2216c3c4811d0ff6101c46a882310ea060c31c85e92921513ea448325065652f43c4944f12e152f63fd86150fc152a6a548168a9771fec3f0548b90e6234ca4554b98ffa17bc203818311aa52de4c08874a96b200438494b3880e253c4a888d8a9630e8c12a88ad1162208c41388d510f2522ea4594a2a95f4dfc13c8493262d52b613c81da8c5f000c000816910e2206447c84668b7b002c004832b2946234c46a882d1046232c491898b10ea060c31786390bc617a42f787e1000600042de842b295a0df40b4886d10de204440a88571222524408e54ad800652b42aa811d10ae20444b88788a95b000c287878912eb2444494c95912e916f6001800111c62044436897102d21e241be45478a9a151c2de86471252263449754ab8c1e12e42a684b10a8e191c497882d1252262c2de87e10f1552a6a27886ca94f099404754a58236216c40c889103c9528e1908325080d52864c68922a93f511ca26549d805e00b40c8828b29120c7c145802f05e60dcca4dd4812933513c45054978636076aa4ac1e3111a2044436816929270dcc17954918a1e1552a47c85b103222440f1548d917622f4411882511aa21dc203948b8c76060aa44c00303c2046ca43c891290b250c42d546fa8de10aa474c92d11d1520e23394470461520602f828b046151fe06a800f28fb22a40039461a8a221ba454c0d528c1208641088a8a8f7229c40ec0071037207440d543588ce511ca1a543da87a10aaa3cc821112951de44a842f28eb2084475547381b206440b480a710da51c64b9883ca8df23a44968892a8db238c40888f508cd51ae2889469a8ca10baa33c54b085e5084a32c8e328c725cc48748f792b223daa30c16d02cd24564968914a8bf250c489545d851a08b2a2dc29503cd516606a816d001e03d2443c96f110d20de4b78836a8af09b424d545588ca514e00388f728a32564409544fa84e078aa26c06708c9512e403880506261cd2a24c8fb08cd511e45388fb925a23eaa22c06508cd510e257944188ce50fe217943da86223d2a1dc243045950e60f39437a85208c2a1ac063046150ce4538230a86325cc47148a392b2228aa17c1e7102a223aa16d4232857079ca14c8a1284f25cc4465425895e10baa11c063051a08c2a10c0dd0a21507e33c8762a83b13ac168868d0e11) (ReplayFast.packedGroup 6 0x2a74a47802b005a04248ca8191001a002400581b9016e00bc0188145046e3bfc2a4816b01fe44ee89d912d292b0e2ca48c33905e51526207816b021204fc41e857b0b36167c2d08595020a31346558ca9195e17a43ff948f18be0e8c2a4548f83a2455a77fc1911dfd3f6e0ed82249e0f2ae438f8ab69dff05ac43b8a9d1e0e3c24a458eff22563bf4896830b1fb5522e1889156a62f1a4c3624f0981fe076c8954f0785ba4c5c78380ff1dfe44ac77e826308493c1e16e83b103a23c247838424a62f0b7498b948985ba0ec40e8827ca62f03fc77f8efd084a0eac178487782d6042441e93170af6166c2cf85a10b2a317c6558ca9195e0e8c2f487ff0a93060c43a887710462094498891d0a9214929a8c39f26a13fb67f58fed084951960df883d0cb21092a31c1d10449513e0c1830310ee511e4b388bca73710d422953398d42198a98bc1bf267204fa8cac0990376069c8ca8155262d49169228096a7330e641a4836906da0d8c6238c4926a30f049a2d48d05fd19ee33d8662a67306fc41e86590b36167c0828c4d266b0ec416e8424a66706fc09f5317881e02640d483e50c961884315883d15fe027c5a753078376069a980c597248b13e422d522d8d26198a8cac40f013206a41ed83e50c9618ac41e8b2d013e2bca8b3cc4b06da2a9a7f8c87b080e20a446d4f5f9eba3d7c2124fc98bfe1f4a7e3cad71ee634e2628cfef1fe21092452c00b24990c5e18b821103b1151e07f85470209206634c918c88db31ac7b98aa0828b08dc0b580b1028a023c12f826904ca002c006846d26624c0c0f9863488db0bcc1778389071e48dc7f58fed260d08ae438894311490516236823702d60644016809900060004628814522ce0424016802f01620034001800104560c7c08d8857102221b445088f502d20dcc178924506be000412183b1045a4c047e38fc90672069c8ca8424845700bc058800300020bcc1778373232205a44388819114a23e492283a906e6002c006800104864654115931f245a3f1c7e4838b260f0c1c2125167813e459a922c09708f611928cac2d505ba3112628c14508da08dc0b58191021200b401780b101320034000808f0122090c98993231f9a4c0c8ca822d013e491419c81ef034e315c2348c50a32b000c00088a1114a204440c885710e2046c0b49193863e524a0a2c46d046e05ac0c88099021200c4016802f0162002c01580030002023c13a826f028a0c7c08d8857102221b40b4837305e20d7c1888f6924763d9c8c945478b3620f2236d1950a8e027c0aa823702d611b2937c31101fd3d8e7b08f63084911b608480b100160034015808f0122090c23d846d000249a62319447045d46562a38155046e05ac0c8802d016200340018001011e02441219195248a0c7c08d8857102222841179312a48b0a1417983ab26264c8c981829109264cac13f867505ba07da8cac16b0162023c1218155046e06440848031005a00bc04c800b001a00ac0018001028a0c7c08d885710222284117846ca3270ce4212414585e60bbc8c8831103a20c146268a9d1ece05127edc20f08493dce0df81458b3e051241ec1bf0289151e2f18155046e05ac0c88109005a02dc0dc80b1001600340018001011e090c8c9822b1142204441e8857014e047408d831f0a8d3dbe25893aa8a8f150430484a50b4a3dbc2a385b70962146c17982ef1ee64c2401393349ee70eac1378311060a49bc7b88f7323293dbe23c869f05de496c18893308a8f151c1798f6f05dd151e9838fdb004e151c9994f6f875609bc188830524d23dbc7b69195871610928c9c00b001a00ac236519183760f6c0d3518f907a25cc47a446da0264d64989924306220bbc08280ff066611b28c4c6790cee00a28c2d4631119459647b8910a26b1e2447246b3a84e23d2190d4650a2108de015800d0012002c084816b293a00bc016819126a208dc359832103ba026489a8295013e4614014916523124644351918d8ce6198a8b2c0090cee45948c5c6a30cc54616001800122cf119c31788f506e620441798857063e046a8b2d18522ab1a74331513580060004a44831f292944be1d394b88d6744bc78691670d6645523c5c69d0f151ace18882ef020a03fc19b846d8b360512190c237005e00b40c89351293a042400485a5064216e42dd915f03ba0264004802b000211b414984a5005213243598295295125c6053893d911e1e264ac883e8d674644359918c88db462435991808643169411b802f005a06449a8949d03ba042404c800900560c842db846d001200bc016935103ba04240158789071e18d41798285063e52223c4d1950d66463a236d1670d664592190c009005e00b40c8935108da1e248af83210fc30a1431a4789a326462c8ca85bd8d361e2a190c191064200bc00094a8864300b4017800b00120034252809f29120c7c190446d805e00b40058009001a000414a81e32912223c18f8815107e029c252832186420a4c8af4321a26a456418882ee85271a8c23c4237805e00b40c89351293a05ac01880b5037202c404c8237050a0a54149809f08da16f449e800b0012000c000862f08ce0e6447a88f91022206442b8977023a046c190948b297220b43c4898b0ff618443f0493d805a06e4000893d08cd15262a485450c8d24f600580090006000447a88f91022)) (q (ReplayFast.packedGroup 6 0x2abca65818d0bb617dc300860315660fee5558ab907f61ff439394c90f0a1eec4c18985104a209c48e89030a5216dc24254cb832200b40d3802b001a002400581b9016e02d40178031028a08dca578aaf1552042491c94c708da027c55684f3082229fc0de8003000206140468aab0bca0feca64837329962aec1f587fb063e046c42b881110da0594305852515621644311865e8a4b15f428486470a4a5336498891b9302246aa65c4f308220efc1f18629154a197c2a8859d0ffe2adaa64c3bf00060004553816307ae0f744368aa5157620441a587fb10ae101c08e88db0afa184449bc829126e191aa63c3d9298e2a9a1fdc5e524720efc0d3802b001a002400581b9016e02d4017802d006206440a282370212000c00083fb072a2a9c0b183d707ba0f644368aa5157611b4408809f10ae04742be86110e8a191c4978931105a208c4c589010fba12142dd862ea95f48e42088191005a00ac0068009001606e405b80b5005e00c40a28237034e29fc0de8aa9153a042404c85fd0b2e52bc1b994c708da027c55684f32962197c0f7862907d5531e1df83df07ce2a9455d94c58ff61542a57c02b001a002400581b9016e02d4017802d006206440a28237034e2aa42cb923902122a9c1ec846d294b027ca4ecaad273713cc9cd5239832200b4015800d0012002c0dc80b7016a00bc0188145046e069c53f81bd153a48e41d994af03161804301949d15562ae454f83a5294952be0c8802d00560034004800b037202dc05a802f0062051411b81a714fe48e41d981bd15522a7408480fd155e527454f94af084a0b5c236809f29822ab2a61c5e50d5e528aa60c4f3086a1152a5fc64b09a952c621a8028a95f2014403880915722adc55a85e7074a1c742c386ad0a56096c48e8967115d52761d982dd03a23f4291cc02b001a002400581b9016e02d4017802d006206440a28237034e2a7453f8aa324725274a5781bd03161094300860305ba2aac55c8a9f07425292a4ec191005a00ac0068009001606e405b80b5005e00c40a28237034e2a7453f949d295f1054a55c3b71fb552a62bd85910b3a165c5588ab7155e0d5c39185e7051d52962f586b12947096c24488b3120b24e4482549d837202d40168191028a00ac0068009001602dc0178031046e069c551923914fe06f45548a9d0212109416e82e505ae2a7c55a846d073a200404f8aad293a4d440c685db0bfa18043018aaf15562ae439386b104b61efc458895113094d460de818526a15276400839d0012003400180010c0a1874314862315662aec55883d10d9a523c08d8857102221b40b182290f0e09543ef93991155523e1a58745291b101ca5d948b91a64e664c6898aa6a313cc32f859702054d2623485d0a473002c006800300021fe44018805100e2aec55c8ab707421c7c1ab83031176208c46a8407078e0f340b1811b10da46564b98856a2b71fe44018805100e2aec55c8ab707a244ee1d0835719531c7c43b41a780560034004800b037202dc05a802f005a00c40c88145046e042404c81bb034e06a41f2864b0c9a18ac654912d95ea027c59a4f638e821d145b14cafa69216dc9a34ca98056116a2a8c3950696101c2a882fe994b260445d4c7b960e027c5ab4c4b95e2027c58e4237821202640df813f107a15ec32586510cb2166c2cf85a10b2a06a46268cab195232bc5be87ff01ee31ec3918357046e0a3c2f285e7194a32c41dd8425031a0efc0468c5f073a21de18184070aa322ec4c088d4851f1ffc295891b104624c44b186470aa21db211bc2dd05ae317c236839d060622ec45e8823104a23544578407051e09520a2c191021200b401780b5037202640058009001a05143bf82370692102c209930710ee2a741b3836115462a941cf935122ce0e4411382ff117a523441283c9115e2a8412a8233153d21de209840b06920da41b683632732312c6248c4707220e7c11382ff117a523441283c9115e311412a8233188508de0c88109006200b401780b70372002c004802b232a21dc11b8f63226144ae2ce877a9ec70024006948b1ec53c260b4886f922215264ac886e846f00ac0168109232a06440188009001606e405b802f028a21dc54e82371e1210342a48225016206e40c88109232a21dc54e816b03a2023a2a4c02b005a00bc54e8549081a08940168aa3073e0efc0b580b5037202c40058009001a529c921837b154e0f5c552834b2689152620685491ec705ac07f4f09805600b48ca802f153a05ac058800b001a3c247b1922f061a05ac7e882dd011d3f467e88fcd08493d8e54e816b294e0c441858f629e1300b40178a9d0162002c0068f0901fe48ba784d4a703b60b7413a80ff1e113d8e3bf83911e122a9c107837b24713c263bf8f6307220dec553487782d604240df813f107a166c2cf8877020a31342068549862208920a2c23703220424016802f016a06e404c800b001200340a2854908164c1c0b58f09153a0d9c07f912b042244b2784c41b08260da41b6939918963c240e991569e1307648ad838f04f93bfe15282408a9300ac0068009001606e405b802f005a00c411b81450212465477f816b03221524a47913b1e11454e34986c6a277454c188913aa2a7456ca4a9152a91f00b40158109232a0644017800d0012002c0dc80b70062051411b8eff0a92) (ReplayFast.packedGroup 6 0x456c1b68ab70ffe0d5c2798ab10b0215445578723051e069c2ed8f9f1565154655b8aa515621d0c27981bd0bfa197c314918886db13cc2ce845a82fb06f408481b9027e20f47b980f701f215ec32586510b4216540be809b06da0b5c17883ad07b251921b6c1b90b3e37dc6fc8dd11bfe1c8c1ab87ff051e069c2f28dfb1be60c9623482378a2e17420bec16b046d05ee0d48145006200b401780b50372002c004817b069205f41928ac7189a2e641b48371033a342c8948d36864b0d241b3836d06de2c2c5548a8b24722cfa0bec17b0836102c1a481a9028a0424016802f016a06e404c800b00120034015817d064a2a74540809b033a027455f8acb248a15441cc839f07462b145608abd06be0dac1198ac30572046437a8acf0b22188c21891670aed4916279841f08361fec4008ad915a61bd438b432586d20764963417d82f606a40a2802d016a002c004800d02fa0c9291cc19d22530e7c3ff85509fe3027c04e8aa0864b0db41b083670836102c1a481b90162026490a91290422529c90b921905660a2c6538a8515de0c941cf934482fb05ec1b6836701fd05ee0d48145021200c4016802f016e06e40058009005605ec7f88ac7189a2e6441e819f0af6166c2d08d2f1a6e17a43ff817c9fe30514005800d00563fc490d514f87b210928a6c2d5050144b621884529fe304247b980ff06224b1a7d3c8e308593e7e30e865e98f731ec4564f5b8516526a67bc61b0cbd0ac630e84f308d20ac238cc8090e3131ee04f809d08d9312e7ad8f590849310e23484d491970f9c1ec83df188522b6556809b15f10c8e46a840682f722b40d48145006200b405a81b900160024006817b077e102420883231552026c57a83e707b20f7c4658c4286470514005921b115a0c8c0a28009001a00ac6258cf698d7453c333914c989704042cb80b1258e07449224323915a051400580ff24350ac611182b109b1095608c8b1c82f722b40d48145006200b405a81b90132002c004800d18962aa4545809b033a067c04e8af5166a0b5c63d817b15c607447cf8c6a82f70b5c1d1817b10e621d443c882d1046209c4c588d51162095411382b3057207a436486f516322d0c3fd94bb0646101a63dc0ff1eaa48547ab9129084a09d40ed4c4b915a05140058009001a00ac6258c7b2435348614581e298f702c40808c7b19ef0c448a14ca7954a026c5784c7b9f4e31ac980809698d707447ce9334989703fc7aa92151eae44a40ed82dd04ea1092456c1450212003401581bf027e20f42cd92c7062204122cfc59f013e0274635459f994e026c6fa41a98212026445681a887d31f741f2d48b080d06a60dd810901323fc469083e907ca0f84208859f028a00c4016802b189644b463d81a90c9619343138cf71ec646263b292f2835306ec08480990351459e8c487629fe318ac0d448cb95162d0c5958b190ff60e640bd887310ea20b441188cb11aa101c1a88b3f06fe1dfc3c3878316762d0439685f50f9d310e6218b429fb706ec0d44d21821202649834cf788b21dec62cc6770ed12db63fd87ff16d9311e415893a98871fec58c8b0b0a522caa2cfc109013200ac2cf88ad88164c1a436c82512c905f60be88578c8e21d44c08930902334841e88cf68b3f06ec084883d0c9606a20d3c5dd034d15467f8817a8a4b23541fdc981115907ae2ed85f70bfa2acc55781a78c0e14920a2c1b9016e02d4017802d006206440a281a701320424205930707f62a741b78ab700060004006800b06ce2a8c1b08aa50ffe14a40b1886d1022215c08e85810a82459c5548a7f083e104c1a481eb06521c6c391871f155e2ae42fe85970f9e1e6428d85368a530f042a841eb837202dc05a802f005a00c40c88145034e0264084840b260e0fec54e836f156e0d9c5518aa914fe104c1a4800b0056000c000839d072a2a7c8b38163090a21b4555881110ae04742c081eb155e1c8c2f2828e83d7106c20580990b2e07aca528aa083d708cc0f582b287f7107420983490212002c006802b000600041b4836d06c60dc45b88c4d1892311c62c859f028203e462987230b0e0ca41ce83951886058c242886d189e20442f28857051e0472194c7ff060622ec41188d512c6101c194876c834f05140c88031005a00bc05a80b70372002c004800d005608dc0d38a7f153a2aa40de92390812103420883fb0a52062c2fe86010c062abc5558ab9245e074454f83a5294514a61fd9239082210342048191005a00ac0068009001606e405b80b5005e00c40a28237034e29fc0de8aa9153a03f45579463153e14a455594a3074a3f6c55c86030319528e2f294c3156a13fc38c86a529453f6e058852900560034004802d0062002c0dc80b7016a00bc0c88145046e069c54e9239081a0feca3180928a530644016802b001a002400581b9016e02d40178031028a08dc0d38a9d24722aa40848529155a10d401584f908a914a6206809f08da07ac1114485837a1804046818c87f748e42048191005a00ac0068009001606e405b80b5005e00c40a28237034e29fc0de8aa3090a062c2ed85f70bfa18043018ab307f62aba242c02b001a002400581b9016e02d4017802d006206440a28237034e48e4551840d153a3f6c91c8409032200b4015800d0012002c0dc80b7016a00bc0188145046e069c53f81bd295e))) (q (q (ReplayFast.packedGroup 6 0x197c3118acf02320c9456141d38bfa0db20cfc361033b0d9c177417d86c604fe1b482ee81fb05ec0d48145021200c4016802f016a02dc0dc80b10132002c006802b02fa04fc54e8ac7013606740cf809d157e2b2c0e981eb0ff220144038fc715aa03f44118acc81fb03f47b441eb876606f40f58329159a07bc32586510b222b3c08c81a715862b441ef842505aa0ac2192c1f329610ac60de8237031a11a404941d382122b040e987f9100a201c7e3913b15a9074e5608ac709e607ac0e98acd03de15ec32585910b3a2b3c56a81a706ae1c8c568828f0bca2b2423484d509b210cc376866283df2b3427982b11bf22b440d38ace83a72b1c2cb81d283d713cc3fd880115b22b4c37a82db0e2d074e56384f3037a17f432f8623159e046456183df03a6109416a818a83a70edc0c5c1d3258d04fe0de8109037204fc41e8f7301ee03e42bd864b0ca216842ca8c4d1a1634bc69b8d31013a1c8c3ff8357034e34b41478d330bca0c94695417d82f606a40a28031005a00bc05a80b70372002c004800d005605f40f58aa9013606740cf809d15ea2cd40f7839306a219441d981bd258e0c440c543938ff220144038b41167e3d5c07e8823166d0d461d982d7037a10941f383d907be2d0c5958b1906a22cfc3a08329166e161c58b8b3b056213d42788b3d16660e4c57181d1258d0e4e1cb94c286a34b1c90d831b0ef907be16b81bd1616232c0f784250ff220144038b4122762cfa0f7c3ad05e107ae015800d0012002c05b80b5005e00b401881a902f605f40de8145021207ac1d9839306a219642c8859d03de0b5c21283e707be1d941f48b2116ce3d8c97943e987ce0f7c3b2846c83df026c084809918f62bf408c81ef194d0d4604e819f033a06e440a83510ff2201440383e90b0237e45a98b551696208e2c38aa48b03456c40388030eca16045908b671ec63eea2c0c807100611b608c8b29164a1cfc97943e981fa3d5a1a8c2d7076606f421283e707b20f7c1f48b6d08da37e45ab8b2d163a2d4c3a0835106522d2c2c38b17169e17dc30d865f09f213fc5a28b510bca191c4978931126620b44118825131624044b294bb0b021222236c3b3037a0b5c21283e707b20f7c1f48b6d08da13cc158832911aa2c845b18b67165e2d645af85871ec62c5a46ac119163e069c59143e98efa1cbc1f4877b0e361cb46fc873d16aa2d5c5968b4b0ffa235240ac19f013604240dc8c7b1bf22bf41948afb0afa20543fc8805100e2c145818aa58e3a179c45dc647299a14aa40ac4f305622bfc0d387fd0ffe2c14581872d0ef90e4e1d981bd03720e4c16b915b154a205432c85910b3a10945588ab707ce1d0c8c44815a93a456c55282d7102a1fe44018805100e202455d8ab9156e2ad430a83cd06a21d0436594bb131620b44698407074a518c54f4815a2b62a9416b83b3037a10941df83e707b22aec553861511762c4c55b874106522abc2c38815162e2acc2fb8cf6962f1fec2ee8787086b191c21a87dc96271fec3be872f0ef61c6c3968aaf0e7a2ae446ac39b0f06179c6fd48bb876606f416b842507ce2aec8ad8aa515621d141f49188902b18543fd84f909fe2aac55a85e50d9614a632394bb086b4e6449743e985ae1dec11181ed0ed10e4ea608c7a86530ecc0de832883df10d40f78028865317f407e818a856306f445d41eb80560034004800b016e02d4017802d006206a40bd817d028a06e404c81eb033a067c04e8ca907d215ec32c85910b3a165c589846d22b60b5c0de82b116422d8c5ac834b0ffe1c8c2948329165e0e4c8a742b185ae06f408c8b25163e1ffc1ab88150e46069c212828f164617941588b1a88db2d348ad825487d30b5c896846d09e631646fc915b037a0fa45908b630ffe14a459783ad07b21094401876516ce1d047dd43e982322c9440a83e910062ca43b2873f1f750fa60de842507ce0f645948b170e7e0fa459188bb8bee3e7a40ac3570ffe0e4c1dd8407164e235438f882311760c0a236c2d7037a456c58e834b22ce11b45a987ff0a522cb41d68425100a20545aa516787ce0f645ab94c5165944b65878df916272c4c08c915b1611316627982d7100e11b46fc877b08b20f9c1ef8c589953026c08481b918f62bbc279939b0af619442c8859d0b2e2bf45818afb0ffe0d5c39181a7051e2bfc2f28af708d2126c04681db258d20561d08ca88b031c143b743e986ae1ffc1f441eb80560034004800b016e02d4017802d006206a40bd817d028a06e455181eb050a0b5ca63915b154a16042368ab68b0305ec0de81a9005a02d40dc800b001a000c00087ff06ae14a48968aa7014e0eb441f8425102a201442c8ab9023a0e8438f85810651456e16b81e9044544b61ab87ff037a14a455383ad084a200c402880915762ae455a83cd0e820e84365912987ca52f2236c1bd100e52ac21241eb954606f408481b918f611b40f5939b0ca252a455c83bb031537ee3ee87bb131626344be4551875a0db60de818a83d72a8c8ad81bd03d6192c32894a915720eec9a8818c83d706f4551915b06da2adc3ff84f31bf22ac42a88dfb03d6197a6fdc3570ffe181430e862915662aec39f83d11bf637fc55383e9872a1e1c1f44dff837a0eb41eb84249bf70f441ab87ff05ba0b9454f8ab5073a1b34a464df989e644b22a8caa3037a) (ReplayFast.packedGroup 6 0x52e249cc589129d05fe0da817e915b3fc44564935836a44ba499c5891659112e273844a926306dc4c5492d8bca2a92485c7fd15a91bd63ff86f4913f200444f48df86ce4cd23b8c7ff0ee11dbe3ff876e830306d40c047dd8ff61f723efc7fb0fbd1f6e3fd87da8edb1ffc3b647b98ffa1ee2060c1b9018102f60dc80bc8e1720043854137836e04da099c1b7026504d60db81348f771ff43dd47bf8ffa1efa3dbc7fd0f6d1ef63fe87bc8e0f200438348b991be22e243ec8df10f923ce49c890a91a324e447948839272220a40fc8d1103d217e468885e906b234441a485d925a217242ac92d10a920ee496883a906724b4419490992a22422481c951120522c64a888b0924b259c492491d92ce2472477c96711dd23164b388c492572604495490193022402466c981119921c64a1887090a7250c429483992b220e21eac97307a920c64b988308c8f24ec323492f926a191a46dc9330c8d23664988646919f24bc323440791b6101a405c8d9080d0f5646783d4800f202c003481f903e001a407c80f000d06860d981a0817f06e405f41a58366069243fc4eb16450fde30e83f69007200c43f4805900a2c12403c807225521ce4028872962f070458b450183821402581c3ab160522560dc88948dfb200437e417d837a05f20bdc1bb02f520264028fc881a3070406840cb8382032a067c1c1019d03360e080cc831306f40c44187837a061a0c6c1bd031906be0dd81ae835706ec0d5471790121c5a38ac8090e291c4e4048712988f2004a0e4147837e051a0a0c1bf0281050e0df81428fa720143e9477d900e1df23fbc8030fed1dee403877a8ef3201c3bc4777900e1dda3bac8070ee906b60dd81ac8feb200c3fa47f390061fca3f8c8030fe11fbe40187ee8fa320143e847cf900a1f3a3e6c8050f99115e0e0845692cb06fc4b24485876e121246bc20b080e235c44cc967113123762038647188e2372980c6690cda5002469c8d3080d49a620388df11b949160618092a473119c597d1650a21135e2a585b509ae0014a3544dd8cd2199499444d78a9616d4a2042bd89ba193426b42b7856e103415e498d80ba2cba45ac98d1169462634b826d047d459e25c946a902f205c003514f8b72143a8a6c5b90a2121164688844908724b4421513b8aa610ba645c5b928412926645809d1491204e4098006a25b1dac3a44fc7840a07924adc94312b525de4a189769f77027c05089e49f4f081467c4f9f885e50c44504f7385d6076a7b4c42f0daa25044724df99bf210ba4a0c95912813d8ea2984669eaf16dca334e8d8fae1e3a454c057115137ee03285bb08cd206e003881b112525fe0b6897e9bf323943eb895912821b5a69bc249045d33de03394349953153463a4ca7a85e250263dc31f05e531d621788e3800e238c4b9880e98b325cc7d34c438fae1b5a49fc973127d3006a3b81e6977315042174b6d824e15da5b1c06724d128be3658a2f013a31d2446c97305e622345afc31f03cd2d4e10981d6969f527c1174a65944a299405089de945b2cfc4f380a114592cfe04e809f18e52cee2cf8a58965f03640c8883f814e001ca28883e965b06d40738359026d2c9601b82cb00e6232a591c80105a21a343854b1785be033243fc61f0fed115e28182e7019d115622a865708ad21ce1dd87d087ef13c462141a3834621fc4c6884710e602f41fb8180962713e42f9865e8e13200438445018a020332582c7310bf61f3a0c7c1bd031d2c0e119914c95ff04ac00b8369028d2b561d387bc92cb04941b18964954b139c244488b8c8e222c0d2444b8b0a112a4c5c583022604ca0c1c1b5074601cc0c1497f800e51840b1496f8a661462426c647109a04ca4b2c5950285069e0d381e486b70d6c106494f81ce17a440a484f9272213a44ac2d309de02f243dc5ef112a21ec3df417f8bde0e9c3df817f10f7261c49c887a910b221461d8c0102ba2e3a442c94f1946053c746482b905622124abd4b30e15253e0aa814d19ad247e1bd822e922719cc37b48f191e2274403e8a1c91e301d403b8bba904b209448e852a9137254444d4815836e2052432c96710c9235646b84068a4b149420348cb836e04dc06088c990ca259c42548299052247a461c82b119122f64c688c290d324e4434489f858e1c2a44ac3a703051bd638f86f4911721d4497484d90ca259c4994827904e213243ac98d10fd11b6236891c902b04dc40a818290d725cc4ab485784260762279c4f30601214618a8104905f20ac428482d836a513a411c303194a218a40ac8751302218a3fcc827129d1c8e4a888f08dff20ac44f46fd85a613bc38546f587421efa376c3a70bde1dc43df865992c616064c0897e89e722f4236c967130510ce415886a87d3074410e439387220bb21a8c6ff0cc21bf2194c06108c50c9628882b1800e244c4a18816851f19c437b41ef914624420f5c041111606a64b7882e834f2254a3a842c831716d4287417d8bee06320bdc3db035905160a2839b072e2ee20a2cbad074a2ffa07ec857030500be018802d005e02dc0dc8099001600340158145035205ec07e8349083e05f40cf8a9d158e026c04e8abf1596491427981eb159a07bc2bd86510b2216745678ad50232069c5618ad106be2b04391828f0bca2b24234849b011a062a0f5c4f3083e06f408485fd0b2e)) (q (ReplayFast.packedGroup 6 0x2ac06655d18c3e1e7c3f955cf8d460f7c1eb8240ab9b0f743f946f78dee1c04ae2c2db0e3156fe13386c6a077099481d95bf2b8a076aa5cc5b52971572ea8f87baab8b0ea4ae255c98d3a08f2ae3c6a32b3e08f41ec95c585ae1092ae1c601031d0d9e0ed836703ad570610c81d8ab7f099481d836703b556f62c78576ab770f3446e55b983ae0ec40ec558d8d2e098c20a81db076a5632adbc3a903b512862da8510893b1284329849cab6b1d8c3b495b38b261df2314c6290fe956c60968042a47316d491c55af8b9e146aad6c241075608f2ad5d59f047e1a7415e55a98966119a1c3c387047d569e1368092ab4b0d84ace55a38482567411e412787c2049c31381aeab4312cc8c7c467231e029aacfc6a3047d567616e83ab08493b6600c8ed8a4df06f40df926eab37245c286559980be207a524c1bb037e50c4a13842f03ca045408c8a9c83e7070453781bb13ca0284515959502222924084841d081e07cc1a35597837a06fc0805595838206ec0df8b4d1362027455855938d861b141da85ff0f9d564627a86e705b61c5aac7c6612b1b1b1c361958b89f61c5aac4c2a90481561e3138fdaab0b0484217958390be23aaac0c58f2aff188c32f557d8ce21f8c3b0557b8f3e0bcaabcc5cf08ed55de1ed8621035555d6a139431085a1d0c0f2557386260bb2ab8c81b03c955be068956d85b208f2ab5c69f08ed534e3ab94d2859b1ab416655698b261deaa83c6390c82190c3c183c72a0d559e2b68516aacb0dbc3be55638246050a1abc3570e3e1db2166c2cd0e0d55861f1875d0fe5557e1dc86bf0fa155762d08371028d556e17380d0aab316840a155578dc21c5aaaac5a10ef92e4e5608d1101ce2e4aaa9c2a92a41554611e83d9047d553e2f985f90a31553604a80911e330b7c067441188223c623e1c4110f85532e20894ca9627104458948df8822237a6ffc4111bfd197e208865e884b1044212554b8e2e1c4c16d954984c208f2aa3c5a5094a11e2aa2c883118d550e2d28292aa8354ac66a4df1829e2ffa6f7cdef1be21e046f644358c320f4c21a553f87a61f7aa9ec61907a62372a9dcb8502222a4a543cb7902262a1a632d3990fbd31765b98c6502aa3172a9cc09d0136106243cc82710f154de3fc8968aa6b24a4451822f0d621e32a99c37b046151b62dd946caa630e6c46e552f8aa60cac0d3552d887e10aaa95ce8b029a30e22b5c56b0a3533de2dd837b19ed54a643688daa963017c052547380ba51caa52d4b1014d520e64c8c83022a2a9a651c7811945512e01b88caa87b34d469d86cd19f14136258943d06513a4e38284af1d2540ee13281d69fa3074413f446383fe078a208c4112075108e03394828833019c20c441f8d22198a20cd4a508c510463338423083e10642088669209a512c7e855278322029aa92c29503c5548e34b8662aa431a5c136823caa3f160446c5449a892229aa8ec06708c55346a68891081070154041551ba73252eaa8cc08b093520d641a88eaaa2f1fe44c955158d2a124c23a49099212264aa89c059045921264808848aa230d943bd43fd837224bc46d882710ca02fc1fe8136aa1f17f41d6818caa1b17c42ea550b85b61c52a84c5970b1e10f279ccf351e72197a471c8e3085550b617882ef06e60c7ca164f8f9f1e3e3421255078f7654162c083228d5f250447b88a300ce12cc14886af0459540ea3d822e9f633ec49f05501813e02faa7fc31105e151461219450960b2c141174fb186260bc20b2c81710e2059278cc3b105aa109278bcf191e2e10927d7cfb11f5e1092a7ed47b045953ee335866527a553e627d8718a9ef0c2c9a854e18aa65382a7ac24328a20792a79c95b112153c618981d8a9df21b43b8546581aa5192a76c31f03c953ae1828346a9d3152c21654e781ae4e6aa72c3d107cb0f943ef54e386ce088aa70c32b2869537e18982eea9bb0a341489303003e470aa52d4a511f91abe23186af0da9536e864800b245d536606c881ea86b034ca1a54d78f521e941f18802a9ab1eac3d183af0fa5534e1b28778a9a3228c117512f81a644baa67c5a5299b150428d54cb8b8a172c32f54c9802648eaa63c7a90fa610243fb54c58cd64cb2a61c00b102d530627a8714a973119c8b2850ea967148c28654b19086229aa57c2b10a1952ae3329326a9530cac0f354a5904208b2a51c35d11b9527e332934ca93b0a44116549b801a2072a47c883080d523614581e6a85750ac116548b8b261de2a3ac00d21ad5196007881c8e930a2c11647478e921d1c3fd83cd154a1f7a285c51d0a1551861da8808a8a71124216545183f2075aa27c21303a950fe258943f08c550d6096800b023e50bea428816a83b23f4231539b8016207a9a8c38505e11f0e34c87ab0f521fac3e18424a68b168408143198632076a99ac6030776063a945c9630b021eea897c00b103931663328c58a257152c2a7928a9fe31f543804fc99f96237262cc66d264d2cb62db898b22ca5132592c2c711a9020e0598009102620e40414b23867e0bca582c24303b52b564358748954b24dc4ca4a2f98b2203a4c5c5b728412606258842e92e71c1c4b3c7f9125d25663a585110faa16943d541a3836a068a4a8c3cd291d03f60da80fc929f13b459249438da228ba43dc1b510f520b61cf882c8ddb1ff4376493b836a) (q (ReplayFast.packedGroup 6 0x2cc40e08a550cb6107427788dd0b1a1dec74444cb8376326c30c83d3037e2cc40e08a550ff6196c20e81b1069e0d741aa8e531d1238c41538e8709de1decb17873d0eae3a04a5d8e850afa2a92153c65d08421c62097c655082e1dfc3e881bb037a2214b22964317f23a2c2f783a7193618641e981bf1662070452a87fb0c9e06c432e84210d921c5474386cd05a613bc3658def1cfe132c15384d309b2026446b892f119e23744138875017e04bc0d248d78b06162c74284311ce5132e0df8b31038229540dd8c9b0362108420782b5057202642658e5303d234a401a8359068b02fc413880a854f195420b877f0fa25914b21865d08421b2438a8e870d96070452a82d30d9a1f5c0dd8c9b037a2fe474585ef074e18641e981bf16621fec0d8840f068a1c6c15382bb03ba235c69481e91ca604441a788d3117a0cc246bc2d3006a0d6493488d713121c143df42a78d92070452a865d08421c5474382d3037a2fe41d381bf166206ec64d81b10132008415343458caa105c3bf87d12c8a590c73f81c114aa197421087151d0e0b4c0dd8c9b037a2fe474583a70c320f4c0df8b310ff6193c0d8834509b60264153c2a70996394c353905b2102401c600811306863e42265c111069e523c0d243458376108420781bf09960aec7ca87af21023d240c883451f213e560dd81bf21163d340c88f95068b15bc1a2812aac8b06ec0de87870f065502b21c1bb037a1e046f8cdf11941590634c86750cc558fe3f187632b662032b1ec54b296558ee2d28478ac73035406e9230ac6f0f9c37882bb0cf21fdab1ac5f706d9465e8cb91fca5bf492406a92de8e93017c3a45001836a06e40d989b900a22df2778c36901f6166c0a34ee1a0023bc40ff8ee0a00307f41039000ac671a7437d563185221b522c3c5870e3a1db2ae1c6a308e9023604695c2ac5f0dac397877cac5b0b7c068562b8d3a0abc120562980c6207a8c7c4b3052a463aa52c0030322046a8a6d4a504613c268a685b91e11589e23b84f108f1589634987c10f51588e3e783af06160bc2b10c6df09ea1c5ab0fc4b31ec5587647e8466ac370c4c39c561985560a7c212561385e20d7c179560d8d3e5352ad2c3d703b656940ec546d80ca12bca369424ab0313c4aa7851b2b0214624bac38b067a0bca056c50f12ea1e32036c6550c9e01b428380ad0ba150f632e865509323f62056c0ad08d23f6478780571f4902b60569036851f1f8c14740ad8cb601b428380ad0042193c00e85730842005420e801f0446197422c90271fea3b9c7c1854d0892081469840ada06e02b4834ca4900aa3c3a056c0ad038206f4a8a94a709b902b6056951520d2017cb0950699e8a19947a44fb5838206ec210840f015e007c15a40ad815a3c3402f8efa9da704ac01285709807152c2a68f9694af19ac81f4461a09219bc7e640ad80b20154798406dac1a1184834865b0c9e10740dd865d084206fc0568f0300aa3ca4010801f2c323b4c11184591f56295c0368469003a300c7ff8eef20e215cc7c582051a623c6e56381131899300e210841d0446197438b864f081e173c3fa8fb51f423edc76d82052c35295e7da84491db501b60e081bd00da295c0358c029da702b4b068f0300aa005479440adac1a41a4230864f083a105c32e8421081e017402b8efb1e2e008400f85cf2c323c7c3fa87172c3a3c2c7898f1b0cb6107432e8421002a02b4769822308b20814224943cac3b3c2c7898f1b0cb6107432e8421002a3b4c1118459040a1124b0dcd3b1a5a1b2c69a5619838206ec15784d1015d583623090692c1a07040de9617a94e3f34b0ac66d207d41a680980631f493eb60e081bd011d3ce679c806700c23cc279cd01700be3cfa230d02d08c20184524c65b0c9e197432a8f3888c311840e081bd01223eb45244fd9838206f40484fad80ca016c7814a499e2a015c7d6446188f6193c0e081bd0caa169400f8015004200742ea8fa320d21a8411f8241055e11847d680571fb23c52230c41d038206f4210805b00ca3de47818fa11db63eac7db94a7095e086c7ce846103fa292447a50699f4610740e081bb037a1084834805b00ca3de47818fa11db63eac04794a70466086c7ce80af03fa129452488f508c141a67d181c1037a3eb402b8f15011e3f66a53826d1fb219b48344fa39f46405c0318fac9f4701940338fa2ac274074332901aac2307040dd81bd015e11a4048560f90ca2352b06c1c10926569ab05c3a70f7558260c088790179581e1028fe2ac0b026c7965603838206fc0fc803500a63b4a037c1c1037e345c58c8035148501b60e081bd00da01bc4e25601870a1e92ae9c4f72ba556de18881d8a42b198410c842504c656dc11f5197a32e064490a55ff93ca04444d855fd9ffa0cac7c455fb896231d2afcc35f03b157de16984ef0e1157d61ae858d026a15e646480be8aeb15e43258574abe7026c1e781a4abe313a42f288daa2b70d848ad55ef86ba1db22b3d5f105e646441ed81ad0ace57baaf8c3e1024e06b4af7c6210a35453e06e914e84eb09dc138842484df09bc13a8424abdb0ed440255eb899611d2af4c6790cc5579e34d84d108e957962c98774abc7153428655e189ee577e30e84daabbb180c1b655db892609e404955d98bea1f42aebc3e30fe95756132823d047e554481d55d385b2) (ReplayFast.packedGroup 6 0x18cc27787df19a21b2438a437d837604bc0a681c113ce235c05d81b1037a105c32a87db06fa0fbc1a7835d06aa32346698c81054e33442778751110a2f3439e8757199618443ee8995126e37bc61bc72d0fa52f3632d841d0ef51d4632d841d0ea21dea1bec12f029a06ec05d81bd06fa0f0c1e083c718e6323444281e90f6633445448cd50f6a1bac5e68be98c9e103c3d487f2979b1f8c353c6a721091ed63278421081e1ed2544c64f082e195420787d10f221b9c3fb896d8eb6198a3dac7f5056a1a843d447b38cba1084372871486fb04bc0a681c10376279c1be871f85a61ed21bec12f029a1f6c0dd83990176196c0d8926913121c7c640837d19a6559438d872d1bde0fd63dd8cd486fb04bc0a681bb03621f6c1cc82a719a2234c9c69269131225b420b865506fa1f4c38d83f48e3f06c4097814d0fb60e6446a886511ae03943d9813686fb04bc1cc814d017606ec0de8417084237bc66a890b0f761c7c3568c8118ba074413f822706f9249e0b680c08fb706ec40087b5854e33423d9c12f0376053446b81c113ce00dc656802b0cb6197422d47b180d2128a2abc54d284104be46b841d038206ec0d881bd082e195421081bf170e27341e2812f18721f4c38d85570e5a1cac5ee8107184e0e541aa80e90b123b242c38ba3054e30d416988d510ca511c09b83030056070c1124587806a0b3cb0781368aaf195420b81bd025e30e43e887d30e3606ec5c383c50382273446b865d084230dc1ae858d0e3230d416984ef0b0e1e442ab8397072a2edc5ee86630f622e8c01a868b0ee225a41898827050601a406047b1883a105c21081d104fe08740f682408aaf06f40e089cd05a616341ae87ff0e3606c42ab476f821207741a346e78de2198a2c3c1bd03822734210865d025e30e446b8c3706ba163438c8c3505a61ffc32a84170fa21f4c38d81bb170e0f140d887ab0d421a641bc83750aaf49a44b683f58cfe1dc21bcd01f20361c1480e412f837606f45c383c511ae0e6c0978c370f5a0d742c683790f4e1ff40de81c1139a193c0d8865d0842103c38c8c3505a613bc934896d07ea1dbca5a873d0d921fda1fac1bd0842197438c867f18690de63fe81bd038227340dd8b870176193c0d8865d0842103c84283790fe6221430c83f50e3230d4169870507c90fd60dd81bd170e18643fe81c1139a06c41fa8c3505a613bc93488dd12da1ed43b843f5837606f45c386190ffa07044e681b10cba108438a86c90fbe26444ca899710da49a43b882c50f6a2f3449b86e709ca30721bcc73d017642143fe81bd0382273432d81bb0362197432a84210e3241fc61a870505a649a44cb896d0fb61db42c388850e36309c29b82f30eba146a097c39b0ffa1eb40dd81bd170e0f140e089cd11ae02ec32d841d03621974210812f0f4e221484287190ef61df483f8c350e7a1c6c38282d30fb6263c4cb858124d21eec1aa85e717ba1cbc613412f8f5a193c207812f0fee1fcc34c87a8825f0e6c3fe81bb037a2e1c1e281c1139a235c05d81b10cba10840df873d0ea21d3c5f4812b02220d3c7cc87e30e2a30d416988d3117a0cba05dc64f037606f420781bf0efe04bc3f987f50ce20de43a8874f025602ec1fa837b11ae1ec40a68c2d17d204642ab47b1837606fc0958c8d199604542abd1551f010fd60dd81bf0caa105c3bf87d1038206c40de865d0842326c52a8e8b17f22cc47428e530ffa17bc1d385830c260d3c1e587191d0e0b4c27788dc81771dfc327840f0fe61cf43fa8655082e1f440dd81b1037e16b42dc85b307ea1ebc6f887fd0176053c54494831932160c46d89250aad02ee3fe81bb037e04ac0e081b1037a2dec4e18be117ee04441a783cb0b06155c7c8892729421ecc21988d3119e02ec09a43f5837606f43d84379825e195420b877f0fa206ec0de837907ea1ec60ae81550f0a2e321fac77f0c9e103c3f9873d0fea07040de8bfd07ea1ec4544814f138613bc2728bfb0dc62fca3d8c7af0b1a0d7432a84170efe1f446f887fd0b6616b40e081b1037a1974210893712d61c643b687b111ba327c0a789c305a62fea64fc1c10376276c1698c9c87eb195420b877f0fa237c43d7864f081e1fd436487f30e7a401c1fa4bfd837606f464f814f17f937c60dd81bd1be1401e0e081bd1512053c1e789c3178213bc3728bfa951307040dd89db09de139464e86e319291ebe0dd81bd037e2a240a78aa687eb0fc41f783f50b6616b40dd81b1037a1974210858d126e25ac4a987190eda1ebc3838c9d029e2fea1bcc77f0c9e103c09787f50d921fcc39e8655082e1f440e081bb0362197421081bf0e3242041bc8c9b14aa3a2c5988e891d0e1ff41d3835d0b1a0b4c2779007105e10cc93481970326416e44a816d02650de60e081bb03620ddc1bc88d7029a334c66a89e720b63342840c1c1036206f40df8bf9187230dc4e68a95186a0ddc1bc905b8ffa0d742c682d309de49a4803c96d12aa1db43d787069f2b30dc0a68cd29bdf05342f78cd491af06ec0de81bf1566053454a44cb8ffe0d742c695290edd04be32a84170efe1f440e081bb037a197421088852c8a590c52a812f09960b4c55244cb837a2fe432a84170efe1f4474585ef074e06ec64d861907a61fec0d8865d0842132c934899729761cf446b8aa58e323a1a46bc1b1037e))))) (q (q (q (ReplayFast.packedGroup 6 0xd740e089db193a1bac3b8866b0df91bae0dd8173025e065c5fe867f193918e609787af032e2ff40dd81bd02e62dec2f1864f03621974210840f0c721bac38a87f7193a1cf433f84ca8dd719742108719037605cc364837d025e1ebc0cb8bfd0b1a06f45bd85e3036218e449b8953193a327c33f87088c7304bc0dd81730c0e16c42d786091932325431c86e98dd21b9e37786628c73193c20786318fee1fd43ac86310c671a7c33146318c9e1974269856920c116ae32e84210dc61c520cbc37d037605cc09781bd0b5618c40cb86070c1632641a2888486fb06ec0b9865d084220041be4631837605cc0de8b7b025e1ebc32d841d0b12160c64b8c99068a22141538c9f0c621dec3be962f0eae1cac63c8c831be20e840728355079a24ea318c1bb0382276c0de8b7b0cba195403480750946324a2d5c1bb0382276c32e842107df13bc1be4197825e06ec0de817316f6178c0d8893711b2261c48d819686fb1c6464e4197825e06ec0de817316f6178c3d780bb0cb610740cb871b0ef9065e0dd81bd16f6105c32a960b19421f4c3958c9701ce14aa0b9c12f0f5e07040dd81b1037a105c32a81bf029e18344e18197110a1fec1538bfb09de05cc3e887d30f561c6c34f837d17fa1cac3968bf517a6041c2ee858901d223647b6891b0b6e149a1bec1bd025e053c1538bfb0c1a06ec0cb88850ff607044e184ef0caa105c0b987d30e361f443d5869f0f5e0d742c6867f0362419c3b885ab2a5105ce0b981bd025e053c1538bfb032e02ec3d381e1a10a4224382907e82e707040de812f029e270c1538bfb09de06ec0cb88850ff605cc30687af0176196c20e81b1082e195436487df132a0b3c3e88df10bc224dc2c68bfd03c21df2167c6990f55078638d898f0b0226540d881bd0bc21eec49b83a10b122f4c3978bf4832f06f4097814f0cba10840cb871917f5065e0b981bd025e053c3d780bb0cb610740dd81bf032e07841678bfd0ea20d145f0812b02223e643f1877a859f1b240e081bd029e270c5e0809b09de0b4c400815902b618343d781b10b1a0b3c49b88cf0c8e22dc4a98875105e0a6c38495f3017e1a2c08881e5005a206a167c1bd0cb607040dd84170cba19542f08bff0fa21e4433186730dde02bc7a2868908a22fba0f0c12f029e06f40cb8bc10382270c30687af0c9e105c32a840f0fee1fd40f0873d17fa163416785e117fe1f4c3c8871b0cc657bc3ac875b12c22fdc5f08875023257ca0cbc173025e18340a787af0c9e06f420b86550842103c0cb87f70fea1cf40f08bfd0b1a0b3c2f08bff0fa61e4438d86632bde1d64b1b875b12c22fdc04c8be110ea04640d242cf825e1ebc2c6835d038206f40a789c309de0b4c40081730c1a06c420b86550842132c46e89370d1625ac5cb876d0e361f4c6f887a9028a0e843508fd117a5078620781bd029e1ebc20e81bb082e10840df8751068a2f8409581111f223e4c3828f8e832f1bac3734173838206f4097814f138605640ad87af017606ec1f883d3032e064c1e783cb110a2f045f087b30ea22fec5fe84ef2bea00d4016881d172e224c54481e903c21ed480786eb0fc62fa2097c12f0cba10840b98aa483371864a9f4199a5161dc20b9c1bf025e2cc41678e890b1a0d741be81bd17f2070452a81bb193610740d8842105a613bc0cc8175073e0e8c0b781731c623694465802b006a518c6944199837e2cc40e08a550376326c0cb8193079e0f2cafa8ded1ca600ac01a915b1a5105d60cc84ef05a62374203817102ea213c4348895032204ca0ccc2d3033606640ca8407109e21a482d42cf86fa04bc0df8b31037a070452a81bb193602ec32d83ef059e0d641a783551a52394c71882a70ea23a1c44284ef0c3255940df8b31037a2fe40dd8c9b03621c6c397872d1d0254ac2f485892b950df609781bb193602ec0de865d084220043fd87fd1da23a1c442952b0f221c541adc6dd0cc50b3e09783f507de0b3c0df8b31037a2fe40e08a550376326c05d865b083a06c4203832310d216041be8d29006a24cc740835b0ef90df609783f507de0b3c0e08a5501760a9c1be84ef1d0d0fd60dd8c9b037a0f4c1e588850ea2394a1f7c1bd025e2fe40dd8c9b082e19541cf83a71c6230dca95437d837e2cc40de8bf90376326c32d81b1080e0c8c43485812aca0d6c74085e90b12039c46e819502650d6e38d872b2a5617bc3dd42cf8382295416982a71d0d04be05d81c1037606c40de88d7025e05341cc89e7059e18c432086390b12160c2c68cc51996334c18e8345110a0d6c1be871f24d10df632d81bb06b20d5462b8c810e5e55921adc65b083a06ec4cb89890fba1cf43bc871b0e560fd21a2c65b083a1d3c3bd431d837606f41e083c7191a1d4444242cf837604bc0a681c113ce0e6446b80bb083a06c40de841706fa315c01a82cf06b20fbc442834519a220042778633078232343a88cd30d161f6c46580c101be03944258c8110da22643b8835b0e36070c18e47db86b20b3c01a81bb037a105c210806900e605b462e81370506219c0e1889b06b518ce1ac82cf006a101c2c3884f124d0d160e081bb13ce06c432e84210e2a1b8c3d98cbb015e31cc2728b3f07863b1c1a243ef91ae0d640e081bb029a279c1678035073206c432e84210ff60f1c2c39269080e05b44cb884f0182) (ReplayFast.packedGroup 6 0x10743bd8fa507ea10c4340880111ae02ec35396250e3607040dd81b1037a1bac0a6839913ce0c7416987b5110a1eccb22872b0e5a331464080e706aa1a0a3d9c1bb037a3e9405d9625029a1ed4442831d07321cf446b871b0d4a06c43d987911bde1efc4be8989273249a43ee834f0c2232343ab8cca8f6706ec0de81bf0e561cb40838cc501ce3dda375c6a70e7a3e941fa84310d02200446b80bb2c4a1a9420e81c1037606f420b8421081e27345c387b505a60f1444286190dd641fc3ee8669131e265c7f685810f660e5c1ba8bb704ce408a3d9c71b036206f43dc926918720d543968bdc8dd706ec0de8fa5017658943da8885170e0f1446b871b03620ddcb22872b0e5a309c5ee835501d21a0e1918ca5060110c621880ba8d0306ec0de8c35029a33421fac0bb07ea3a1c218c7b317990fd632d841d0ef6070452a84ef0dd606ec64d81bd1f4a02ec35396250f6a221430c83f50d4a1cf431887db0d061a046948e73100a198434a8697086252eca8b849e886306ec0de8fa5110a193c32e8421081e1b343658ded1cfe0ad426981e908621da2402ce730cb61974331867708a11f6e7d280bb0842103c83d86cd1bda201433186790e9e0ad2375c1bb037a3e9405d86a72c4a1ed444286eb0cd22f343ed87b30c62198c74388058d2a1a5c40247b38cba108431887168dd706ec0de8fa501761a9cb1287b5110a1ecc3754805a0fe41ec833901b0d9a1b2c67b47db8842197405d86310e2e3a1c0df8b310376326c20e86790ea61d5410e8e85025634a408986831f191ed6327840f0fea1fcc3a6841e8f6706f45fc841d082e108420781bf0e561cb40838e811c6203ac62546eb883a196c3c8877b0d4e1c6c0de8bf90bde02ec35283a70f7e25f49cc89890376326c30c8ecb1f4a0fd40e08a55037e2cc420e81b10cba108439e94bb1fc61b2438b8e8705a61a0c36692691a5237b41a7821d03d21baa378cfa50de23a223c8cfa5037606f4aa0474f84ce08fa38fc26704751bc60dd81bd1f291bae7d281bb037a394c641814f17c11a9e8248667206d1a260e081bd143601d45db4639838206ec65d8a7101363822318c671083d16c6268933e8b0f19742109556893f0b4c383446b8d6a198a1f7c2d309de25ca1e0c58d29450df63eb874a859f1a54153c49308ed09fe17888050a31078643c80c0832f0d642c34173965e11920b0c4b3052210620afc15f0f0a1e0c66b415f9946326a05dc0bb1f4904be38c8b888177196c20e81c1037606c40de84170caa06fc05d812f02e605740aa8a7f13720a9c5c4880109de065c0f086c902be221416783c70fa21f7c5c6898f273217841cd8581119e1eec2c6871b0efa2e2a0afc1e10d92065c0de812f02e605740e081bb02aa26e41538b8909de20040af81610362105c32a85af04fe0f04afb8953126e17841be8b8c878304bc0b9815d02aa16bc0f08197037a07040dd89b9054e2e2427782d3100206fc53f80bb0cb610740d884170caa10841f7873d0fc61f448428b8d0bc20e6c35688d911b624dc62e858110da1eec38d877d17160d743458357080e2dc45bb83c103a22de41a0821c87df06f40dd865b083a1dec33f8b8a86f3198c13fc1bd038206ec4dc84ef05a606fc53f865b083a19cc33a86710de21bbc3bd8b75015e2e045c5809f1e9e3cf47a28f2f0d121a2caba952f101e00b4afa41e1837606f4097817302ba05541538b89037e29fc327840f04fe07843fb87590eb604ac5c28b79022a3e4c7c887051f19078613f8661037a04bc0b9815d037605541538b8901761eac0f0427f837a04bc0b9815d037605541538b890176105c32e865506f21f4c5c6827f110a1e9c84290890d561b2c5bf8b81093211ac331427f837a04bc0b9815d037605541f78b770caa105c3e98b8d073617840cb81c113720a9c5c484ef05a620040df8a7f0176193c0d8865d0842103c3fa85af0f522364497869f0d42160441387bd0d561ab45bf8c5d093e09fc03481d1018200d45b843ef82e606ec097815d02aa06f432a84170fa62e341cd85e1032e07044dc82a7171213bc1698801037e29fc32781b1081e0d541f787f70e7a16bc46d88dd10da0f041ab8b790ea22e2a2d7c1bd037606fc53f85830b1a2e141a28b8a87df04bc0b9815d037606f40aa8655082e1f4c5c682a7171202ec3d386a686f3065c0de812f02e605740e081bb02aa26e41538b8909de0b4c40081bf14fe02ec0d8871b06f22e342f0839b0f76261c49b85890b0616345c18b8517161cbc1a28b77110a0d54a834379832e06f4097817302ba07040dd815513720a9c5c484ef05a620040df8a7f0362105c32a87d107de1cb43988b8b1706198c99c835d0b1a17743c88937110a0f1c203837506f10fbe32a84170fa2065c0de812f02e605740e081bb02aa26e41538b8905a620040df8a7f017606c432e8421081e2ddc1ca835507de22143d583c70d3e1a842039269109e265c3ef86cd16ea0ae404c889500d2127c1408b7f00ee31721f7c655082e0df63e887910cc5065e097817302ba06f40dd81550c9e103c303860b0b6216bc3048b85110a2e043188173025e05740aa81bb037a182c44286090dd22e020b9c1c103761974210817313b60fbc153812f0f5e065c5fe858d036206ec0de817316f6178c1be8639110a182c49b895312d6)) (q (ReplayFast.packedGroup 6 0x15404f880f07aa2dd446e8b03074a2dca13fc1bd038206ec4dc81bf14fe00ac01a803716e22df432d841d0cba108413f4377883a10840f88222868b06f40dd8b85037e29fc5c5835d038226e420e842116f204ac08a8743026a3e5c01580350ece2dc433c8222854f16bc0dd81bf037a29fc0e089b90cb6107432e84210ea20d145bc8b85069e045409a802b006a00dc5b88b7d04ff1164013822282bf1ba40af4175882e19543ca87d082bf06f40e081bb137202e45c381450b562e2427781bf14fe193c0d8840f0fea1fdc3ce87950e7a2e342f086630e9a1d643ad8b8b170a2de40958607022a3e4c26587051f2105160dd81bd038226e40af84ef09ca2e240a28b8082bf057c34886e702be1b240dd81bd04fe2e342f087fd0d4a16bc0e089b903622e04304817507de2e2213fc795054d05d6348835a82bf1a942d781bb037a193c0d8840f0fea1dfc3ca8b8d0ffa178413f8b810c1224bc49b87f9130e1ef40af83a507421c6c5b98b77037606f4327840f0fea1fdc34986a50cba108438b8b8902ea1d64331427f837606f4327840f0fea1e545c685e10ffa1a4c2d781b106ee254c49b860704fe2e121bbc1bb037a193c20787f50f2a2e342f087fd0efe1fdc35285af03620ddc5c28607126e261c3de815f074a0e8438d8b7316ee05d40a28b8882eb06f40e081bb1372196c20e84210efa2e2c0ba8b7103a20bac10e86790ecd0dde349827f8cc6193c20786ef0eb21fda0bbc1370a56246c43141758d161bf20a2c65d08421b8c38b40bb8bde1efa05ccfa5017607040dd81b1037a06fc353871b2c4a02e40a286f10ffe09fc1bb8c9b16622954153858d110a18640ba83a3073e05dc0b783a71b4a38c474587310d7e3a0473d88252be105d60a281bb06ee326c0de8fa501761a9cb1282a7110a0f4c05c86f1037e2cc41ae858d0382295413f87ff0e361a940d881751b4a0b2c03988d5101621b445887710cd2096a0bac14506ee06c47d281bb1936070452a827f037e2cc405c86f10ffe0d740de80bb0d4e5894153888507a616340ba8e870c321c6c35286bb0d7a1e4473d85ef0f7e13a4a8f437784fe02e40a286f10ffe02ec35396250e363e9435281c1037606c40de865d0842235c0a6839906ba279c1538885078e0ddc34083c50f2259146f7960b12fa262438b939924d21b2416287df18e61854ac88cba878b3e940a281b101761a9405c86f104fe0e6446b835d038206ec0a689e7037a1a9cb1282a7110a0f1c1bb86810ffe1ae435d8cb518ba025c03a82cb1e46202c1bd88b104b10dde3ff867f063b0b4c277895684ff02e40a286f10ffe02ec35396250e363e940e081bb036206f40df8bf9139a2a545c3858d06ba0a9c442861904fe0e5c1cd8395176e30e45ee86bf0d761cc460b8681184e57c433f94ee84ff09fc0dd81bd028a2e1c7d280bb0d4e589415388850c322fe41e280b90de206fc54a835d0b1a07044e687ff0e361a940d8837705960b4c18e8bb70d021e4435e87b9182e160427485eb11b10dde3ff81b10cba108446a88d310da4e643b887df0cfe1b241fa427f837606f47d280bb0d4e58940a282a7110a2fe45c383c501721bc40df8a9506ba16343ff871b0362197421083772c8a09fc18e88d510da1dc433f83f58e2e1a0218ec1bd038227345fc8fa501760b2c1698bb70d761a0213fc0bb0d2205140de80b90de2196c32e86630c6219cc13f868508a2302a13fcfa5028a06f45fc81bb01761a9cb1282a7110a591405c86f10cb6193c20b907d04fe1cfc2b88c2c854f193c207831c828b02ec35396251f4a193c0dd81bd081e05141538787110a0c763fa86310fe5051605d86a72c4a0514829415f8bc21eda0a2c1bb037a057c5bd860d0382270c7d287af01722ff42c687ff01761a940d885bb0b5a05145f884e911b2240424141459f4a16b40dd81bd02be2dec30681c113861ebc05c8bfd0b1a1ffc353871b01761a940d8831d12c625ac2c0893709de2fec35c86bd1be205143df431d82be3e943d780b917fa0d742c680bb0d4e589438d864f037606f4207876d0ee21cf433f87f317f6221435c964282bf3e943d780b917fa16343ff80bb0d4a07040dd81b1029e178c4ed815f1be20a9c2dd85b3063a324c35c8c9d0cfe13bc4b386fc863b13a403a88d91202121a153c0bb0d4e5894829415f837607047d2814f13b6178c3d780b917fa0d742c687ff01761a9cb12871b0d4a193c0d881bd0cba108420783a70f7e1bb44be8983130e19fc9cc886d193a1db438b873d0d921fcc442815f0c161f7c49b83d109ca31a4ac88c94817302ec35396251f4a06ec0de831d07ea1ed444280b92c86414a05cc1bb037a3e9405d962507ea0a9c0a787b5110a182c3fd81c113b6178c3d7871b036206fc395872d020e325c63c858901ce0d5405c42a79f4a0fd43d780bb2c4a1c6c35281c1037606c40de81bf13862dec3da860d110a1fec218872b0e5a041c5fa8bd30bba16241aa80e901733ddc2dd85b91eda149c34a82a71242246c77e843311b202e409b4431837606f45bd83d30c1a196c20e8df12c86178421887b687eb02ecb12871b1f4a1a9432d841d037606f40aa815d0f6a22143c3860b078e0fd45c6839b0f7210c64be93990fba1cf43bd43f5837606fc0de8a7f0e561cb40838b8316ee03a47bb431d8cb6) (q (ReplayFast.packedGroup 6 0x322aa94c8932a49530e34b94c2aa2f0cf4ab954458b6e5112a83c31303b553f60c8873e819f0b8c06754ef8c4a1fbaa6cc7c12c4a1e94ac7840d1005534e1369189059e124c3cc86c6a98709b424986c4a96b0174a51c81b28b521be43788a89f2b1f047ca9624a91f509ca2d54838f821ce2a34c26703ad47ce032805d23e5518e0c88168a8ab0a4411852fda5fa01848de543f8a92059aa16c27924894bee0338466a5170184b0f51bb80ce4bea8dbd5110e6d46d644981e4a363018ca99514d86f652028a5c6250fe9420602e81912102205a845c31f02552f8602f8be0a1131eb43c64e5380ba064472988168c5318a43b050858866265a840d485024141fe4ad837ca0c31a7c23c505ba9760694415c82b132d40ee0319007851a207444988a7200d408e1b985d69f330994a4b4f699ed23e6280ec28d200f08b4a2881e29fdb09940ed4fdb8d4209022c6c7370b1a1cd27e8c32b03c93e6634e95d49f2b1e8c7c6c3dd0fed3ddeaea8f6984ca3eb2784c36b2ad12f4e34f8bd29da3018ca3d94229d9707fc73f4ec9852a029a5fdc3ad030d125624a8bfa9d8f092c1164e8b85222632744c65f299614c428a4e878186023a742c24300e608f414280a29cff206ca924e7b8516118a739c0572245323602c914a97c320746464bd397a617342e38be09ca721c40b44bd388f22f4c23b4e0987be0aca314c76707c618a26f8c449025a08140214def840a078a4b0c06512c1143e291850e9a5301942588c732c3933de1b2877c99af0f6c0d54cd589625102669c541130133462a6898a99970abca904cc5923a149a65acca522ad32560c88c94977312945dc4cad80aa46c2652c011001e48ba651c00f2485328689e800f2405327e8bc800f24b5327610586ff12a9326e02a881c992f12e414a898c992b154c090475989720a440c88758992714b428a4c8d914e1d22641c29109723da2640c05d103931e6a34850c98e7017440f492791d6245c49343218a9a0c846054c69871e08fa3d7c5b700ca1eba404c8090f5131760068013214d315e1a087669897430c03190e09873004c22482072b6130de2a6842e986b0a34a7e4c0b8a9a10b25ffc54b085d023e04780930c020db25fec25f047d2fee24b865e97d31874a864be18922197c260847497a7131c2484bcd86d61df24b1c49312c654525e0c3a905e52e5e2c7853e9717036c5c3c54d28d52df623a861d0ba507de1a081f696f70ec41d4959e8f2306cc3c84b7987be10425bbc035146d2d3e1eb8424892312342484b318f322cc259fc3af2bb92cc61d787ce965f11e4b13957e960b1924325853e954b1f8c3d14a958c423f6a544d1b7237612bc8da4a1b86c6050a4b5c51712d6146a4e6c1bf037a03fa4b9c2d9019d25ae2f8853e92cf135430e86230a3509ee13d82730849258e30e95532b4e13dc26d49618b6e11924abc0db2bc525461a082ee929f0cfc177493b851a118a493d4212a8e10ba485c37b2845235e1b982f0919f575c3b348b7871e4622292c52504b122562f885f908ed22160ff887290f716643ba487980ca5362439c32b03ca53cc896484b8986123423a4825885e551c2884805871e0bc23ffc5cf0d7a560423c453d8b6e0194a2a453b8a7a194429d47db820a0bbc17883371bfd1f0e2529542870f09a41c347bf850a1c02248c4910cbd1ef62e786bd059e1244b0647b581b61534b14959a8f67097c150823c8f5f0ac4287479d851a50b21e0c1b707811e463fd953c8edb1fec4a8431d83720c721f7c1b907dd065e0dc81968eb70184afd475980be453221ac1b3086905d61a681748ea3035cb1e4743837257c239fc0dd1e111c7e1ec903a8e3b034ca6146f180c250fa376c0b90f851bae2c5894e858f0e9c43d42a7858e0a9a374c3612bf11b9e0338b4e8dc758b4ab7417f8ffa05fa24fc6970e3d0f1639683c4844313bc24f421f8442106c10f428f8d320a3a367c3632ac51af634f95788d4f1a74ac446858bde242a341c6a308ed05161ee8144811b0edc04646818b3258ba33fc3712aa918362c994d28c13140caad45eb86e255622f0c3dd2ba117662ff955e8baf1a8c12045b38c0621ca2d7c3132ae60dcc58245ad84ce076a2d5c4f7019916361dc84cb8bf61f421c3c6a1070d10c61c1961887eb176432485d687ab0d0c17743c5876a0dac1d0c7cf0ca21df21bcc5f50f9d0dde16a82b286bb06dc1aa8322868b09e40eb42a78d9e1c2213fc2d707be07a4159417587a2160c08a874502bf077c09a8331117a21820a2c79f0c3e1fd2097c0b9037606f45c3815f037606f40a28175171a17845c086090cba108413f812f037606fc0de8a7f0b5e05d45c687fd038226e45c084e50362191c21982a717160d7409b8135105e24dc4c382d3068a0ddc5bc80c1017e0434034800f00aa027c40b8b7510a62c0c5b983a50d5a1efc37a871d01e90dde0de81c1037626e41698703037e29fc2d78175171a1ff45c084e50362191c21982a717160d74417893712a6193c20795610eba1e743fb86c90e121a2c5b8837900560ddc8ad86fa86f306f40e081bb13720b4c2d781bf14fe04d406080bf026e01540698378868b06ec0df81bd14fe16bc0ba8b8d0ffa07044dc8b8109ca06c43238433054e2e2c1ae882f0faa0dcc5c28345063e09fc09a80c1017e04dc0878069001e) (ReplayFast.packedGroup 6 0x54846ff8b4f15562a7c1428361154652b412c8a9d116622bc0e2890511323cac243820900c2079c49e80a2833306dc17f81b5036629fc02483ad0372266c80881b10332180c2d987d30f322acc0c6836d018e02240438f9912de37fc5a78683153e0d845518a9d038a3e6c7eb85b71fb906660db82ff036a06cc53f8049075a2ae40cc82352bea2aaa11ac2ff009206cc0db81b514fe0eb40dc899b036208d454f82df2c1a37fc5a795c0846b0bfc0d981b7117e2ae20ccc1b7036a06cc53f83ad0372266c0d880c70112021c6ff8b4f15562a7c1b08aa303aa1ac454e81c51fc9012680882ff070e06e40d981b7133606d453f81b1154e08e438a8049033216cc55c83010d3a08d43fa8a9f0c9a187ca858ab3156a1e14356908286030bfc0d981b7009206d453f9011070e06e44cd81b113dd0666024901105fe0e1c0dc81b3036e266c0da8a7f03621a844f740498e2a06e417f81b3036e266c0d89011036a29fc1c382390c8618f41ff83f90d4a1a5c8c4823f06020d941af8361156e2a741ab877f1fb62ae478381990d1e01245544357836606dc5518ab7036a29fc321863d07fe1e9c55c8f070dea260c436877106ae1a2c39e8ab50dca1fc23d3c3b72bed1c560dc82ff036606dc4cd81b1202206d453f8387154e1914321840307fe2aec38a86a50d2e462411f8301076e0d941b08ab7153a1e9c84386030d761f3c55a871b0d161c2ca9b8770a10f06cc0db836506be2ae478387830e6a42323d3c1b7036a06cc53f83b71fb605f43d34fdb836e06d40d98a7f076e57ea38ac1b703660bfc55d81b1202206d453f81b913360e1c11c8aa70e2a27be11f8301076e27bcb064715837206cc0db899b05b206d453f86a10d3a08d42d98a9f15721e0c84186b10d5a2aac55a84fd0e2908e612082390d2e0b7c1db960d084a27be1af95c0870f06dc0da81b314fe10341ef83d707c62a841208fdb154e2aec34b869d0b662ae43c190870da21b3455694c115690bfe80881b5037206cc1c391b505fe0f7c1eb83e304823f6c34b80451372276c4f780f701f216cc4ec89e313da1ce43938783211950be295846d0f75230606c942e917f1ac481e47db85be55b2180c241047e0b641db842485ff00648088387236a04e406f83630c8618f41ff83f9036a06e40d9802b068e0134025804513a626e44ee80f701f20bc44ec87db13c60eb41c782ff2bf227b43938301118220a429542ff88060ffc1fc81b9036608cc16d89d513d2071434682ff041a226c45f51b582720f8400a93068d9f0c341784387870e0f8436781230c9606aa1c3c363070e166c818c017028525a628195dc870f06e40d98387008a278a1c3c38712d2259428b4f6592ca06242fb851492d340c47b28523208d0e1e0da81b9036646d41c383b307761ce21c3c387030e54fa1c3c1b5037206cc8da836312d2593c6ff8386ac9f097c0638092870f0bc40d8836305d654fc0c39189070e16cc39995ab802e17aaa9fc1b5037206cc8dac0451371097612e89eb842e075a4b4c71b009a2594322864308060ffc0da81b9036600ac00d8017002a012c02285eb13a627944dc89dd13d6023434789d50ee225a444d8723041a11340e2842913b2278417595aa9937326c8da450d8a9e1432a17d42f2a7d3c1e0db81b31e0e2a8a298c5310a31592e02c800f101d54be10284492a5d2d3e1af8b4eaac7037440e4bfd851a078a5bcc35f18d22de431a43878d420e3c1c38bfd2c9618d22f8c7c10d2658943d2861f0be21742a31c337060e0bba07fc0ff020617f40c640fb81f6050a9a1c05d01b2518a966c2ad2ac54b2e96592cd0b6e16e49e152cda79a16ec9db52cba5ea4ba42da92e6995f32bc96a92cd0b6a4b2a657ccaf0b7616e49a14eff8d460e2477f564d972e1462b25c3df084956c644a95b0ab7f1a5cadf56498d4608f2b23c305066e0bbab22c31303a9590e1a18768ac7b559c2b6834307aa005c778cef1025558ce3389632ac1f583c1fa5637868219e43b4562f91ea587e49f8c42ac3b4d949b585232475583e2e985f32b85583616f80870505575610795d4abe30e54af8560b8a061c5aafdc6030319230e4618996abf316cc3019521031957de2d9860323120632afac601031957c61a988d2abdf03dc1b655e39172265aaeec2e70199575e1c4838f0fe5575612e81d6aba30c4c17795a505e1572e39c87330b3a0dac3bd55b18b1e2cba552c69915494d169a28736ab3713fc360558986be0d9439a55818b420dc43bd5165931645944b0557fa7020a549ac537185160a449b8557980aa528aabac1f903a955ce47589171049485610b92148edb18443b64df1801637c266ac06119a90fbe40083ee863b200418e518f80c2463a21ac7fb0869534e34a94d28fff1a7c3ff42c78ffa0b1a634c6a118d10a9e27182a690971a6c4254f5d837e06f40808f5c8da720043fd86d2aadf213c05e556580c601748ef556385421092ab0c6930cf50ee616e83b90501557e32585d0aab71f043d14473894611caaacc85301e1555e41e86510319454e3e09152aaab01942db854b19a93dde3508f76aaa71f043615547895e3d5aaa1c32b291955064118136a2c3016c8b0553f836606dc08d553d8b6a12bc5c3553380ca0ac466847c38f8614427f8cff10f1d258e4b182ce923f018c48f552b8a96)))) (q (q (ReplayFast.packedGroup 6 0x196c32e8569087a006c22d468fa25e3b9a345d22d0501191632e86c90842009438b86448cb3193c32a85d08c8b103c32786c90fee18e432e809909b2108415a859f0cb610740dd81bf068e191457c8c6d1c1e37840888f970e82382ca6f87788c73107420b8421081e18e2322c41d081e0d1c0e081bb0966250c83695fd1bcd190e32d865d08b118e6148829518a118de0e081bb145a18e2300c4af09663cf22fed4490459171633790488b57193c32a85d507fd167e7e68669206d100e2018f5301b23d522cdc4b9085d14c606c8e528a03197432a9457093113ce10382051f8112fe327865d087619c426d449d807626ba1dbc1c103760eda226c6770cc5100e06980d51ef10ffe05c8417081e0e421fcd47b123d0fce1fc83f31ea50fe61f980d71f150fce06d80d31ee10ede2cf83b7144602844ee43b7838206ec59d43b38b4a0dcc05c43ad875a417479e816120290eb620e81bb082e108420781bf070e407c6288f311f0212cc14a86f115f2044c6364387870e3d2c797828d095e10621c3c4b102c21064145900886af0004a15430185ba088a17fc3dd07210b36108830503b107c60f882ee854f0d045e0895084ff187c28d41f78cf207da12cc7cd0fa617142fd8518847315dc4b54235846a254434083132b66145a11ac77b2ad2166428b4215875e082e3e695d90a621f420d7c7f71006189428d41ad8b2a166c28b40fb8b3603ea0d5d41f2c6e06662c98bcc830b475c8ed84af23a904e60e88738824f1c5c31887188247163c2fd865e82370f7c1ec82f281130ed43e7404f835600740d6404b89e2126c24e85ff0d85011600a8044809310a425f40458112012c0248645080606d40dc81b30056011409c89b92002013c4b48b7117121a3408d8b810b56574c16f8b7516e6048c44c894d188e1c2c148824f1df1048e20183ff0416083414582491df1046e34681b9036606d44dc82270c8a190c20183ff02362e3c1f18123054e311c5ba86c905b20ae2091c3e306c6254c4aa88d10dfe1134105842903ba2e14092875d068d046e34686450c86100c36587090236254a022c089008a049c1f081230c5606ba093c0450112012c0da81b9036626e4800804f0192031c5b881270d1a2e2438b86df0db6198a093c1b5009606cc04481b91372013c06390010092089c015812703ba38245ba828b1e85049e0da81b316e21914321840307fe082c44e811b91a2113a022c089009606d40dc81b3023601144dc81271395046e00d80890096012411381b5037206cc09c89b920022e0406384291e7606145ba8e09009206e40d9818500be0c7c0518841290a0cfc0db81b31f0a046c06c8fa8830b0a2c00c8ff8827302241f08123260d022602581b7036a06cc0448a7e81f319843604087810e3f941248f1c8097022402540f785be09f2025c0150095021e125824f1e09012e0cc8045010e06641b18049044e06e40d989d5009603dc4b28187031227942048415075a0eec1d985fd0bee276c4f689d913c63d944f382290e4e14243c289d720f241cc37682b881ef06e40d9808713aa06641b18049044e0c7c09c80f701f209fc4eb822913b606146ff40f9836606e44ec89d5036e06d44e981d5038a3e6c7958f7b00c6230406c94a510b21e242a480a30452058a025c1b90366021c4ea8199009206dc18f80f9027203dc4ec80190096274c0ea81c51f363cac7bd8fbf00c6230414581e7290e529207cc1b9036603e44ef8601010e27540248227011e1544204841513b608a44eb80190565061610a8f3305163fca07cc08708f6024a043c19906c601241db808701f208d411c8651030a40c211cd5ef05e108d60248199076e021c0dc81b3090a277c07c8363044e06c41eb83911bfe567413d801905aa0b844e9804d13ae27a44ee868d046a1aac4f686030fa61e643cb836d12de279c23b906f20ca16dc7d94235a00a0a2c7a340f9844e18f41ff83f9037206cc0c3817d031a037c07b80f913ce180c4ec89e313da1c9c11a89db07ae0e443bf84f30f7508d639386430c7a0fe43c2942e833306dc0dc81b313360664043c3b7010e08d4329818c833306e40d981b713360124113864508060ffc1f98637036200ac54f8199154e08a4550827f07be0b6415c82b3153a1b240ee8333084a0eec1d98ab9154607141048899289e3e6c4c8894d06f61f7c1668abb0dca2ad20ccc1b3036e2a7c0dc899b0092089c1eb83ad05d62a8c0cc80c70032011c1598a9d03aa2a840e28f2b05163efa11ac087162d06660c3950f020501260248089802a0f8400b930680930bfc80881b7037206cc4cd804903321a5c3ed80890d4a06dc17f81b5036629fc1d681b9133640440d88dff169e0d941b08aa3156e2a7411a8a9f0466099c550823904b21a3c34581ff15522ad428086bb003e3c1ca87873b201509660db81b3156e2a8c35286430c7a0ffc12c8ab91e0e1bd432c877084b306dc0da81b32bf629fa11cc1b703662adc55186a50c8a18f420183ff005608e41068897113216044a686f5113e2ae435d8ab4847306dc0d98ab7036a29fc3458ab50d763c1ca87873b1fcd08d60db81b5036629fc1d6863d08060fe40e282571162261437a95fb1571022635281b705fe06d40d98a7f075a06e44cd90110c8a18f420183ff07f206c418f802b00d2030c0638089010e) (ReplayFast.packedGroup 6 0xacc03685a5082e1ac413e926f05023d0477d8f2501ae003c19242818216105c210828104fa49bc32c86ca8ddb035c06e8f548d971a54121801708ea11ec8198f0f1ece3b9c06b80828cb306fc32d864f03763b4c01185a5094a005c01281290d961964600828b0dda406232cc1c10cb24052376cc0128d60a2c06b8f608d97107420b8421081e3ffc7af8ffb01ae51aa358c1bf0cb6193c0dd8ed30842103c01182b3021607040de86b11e5e3c2c3658469002e04a477180b31396286403e8a668d97008c0e081bb002e04a477186cb01663eec53746b1837e196c32781bb0d623b4a038c1c1037606f40388a650dca35cc0398bc48dcb026c04f8cb28d63108420780230566042c0e081bb037a009400b81290d623cc47868ee50d9602cc7dd89cb143229bc03e846914cd1ac60e086b11e7a3bec76a86cb0dca2864114824914a63dcc79646e5837e1b945758037006a069a372c1bd045209240398f2d1ee62fda365c1c1037a2f2c51580731af11ac60e081bb037a0a2c5e58c71145635e404e807318023c4a085c64f0caa17448169013003a00940dd802d004616940e081bd0cba1084207896705663cd40858ffb1f4212c400b8fad1dc63c2c0598009138e27840a48d28821700942d281c1037a0a2c08586ad289a11ec03880971e251ab647a88fd284e1aae410868fa91a464ca40410b80da16942588467021623d207cc0f9290119667898eeb051602cc515464597562a0c0748bb280df196c20e865d08421164111806e8c7307040dd89f9013a313215cc2b920e918de0fe8f9c8c0307f40f143f387e63b522c3c0572ac50a261448ed487e712e477943ada07e199481b43579f4a16dc81642b98cde3f7a0f8cef50ada3bba038c1c1037601c40f882b900fa27540508a08857307040dd81bd137e02844dc41f1837606f403b809d00ea2dca038c07100ea0d5a038c1c1037a285403e89c6805b00b403888ff0b5500b6210840f0c9e19741d684d303e20ae401680190cb611641f9841982c20eda1f9c65b0b3e00b400c865d075a116432784d303e23ce40e081bd1e7e3b547a28f4b1e7a0fcc300844904f2216c52c8c0500ea3bea1f9c65d08421c5c32d84590c9e134c79f8ed51e8a3d2c7a48f3d08923a4a1d6c02700590e1e0dd81bf03e62c645548119167107ce0f98e57022632120f9c115022232aa038c07103e3007c0164071805a009c01680230b3e49bc79c807107e607c476c8f271f123d4c7c38f8b0962002c6018c7483e3167c937802d004601c41f9865b0c9e15dc32e84d5003206f40f8838703e63bb476a8eef1dae12c4aca8c1b01ce31e20f9c38724de3ce41d68f6d1e4a12c40f943ad870e3ce4096912f0e3a229ca2f9595286a3cc47a78f41063e1d442d78f4c870f15342a9907683e33bac79e905f1ed6415c096854f2b2901c62cf926f0cb6195401680230c9e15dc28b851b0a7e00b42cf94f106260bc40f880710cc505860b0902686ef19d420f41f383e600bc63a428988923d120e8c831101d058681b84491dcd03e6a14948c80e31e842d5402d80e200747fa8637204e05840388015205a3e8c016841d081e16ac34c86630ce20d1c0e894930b56169412181c10376105c21086e7045e11ec4538fd911f60a0423384a5015e161c07c879905e507467c08ee5203654bc810416180e200547d1859f048602e41b9926f202608bc4538f670d1e3e0a085c1bb037e50c4a13842f03ce1504845407180e23cfc8098ffd05163ce4121822d00e23cfc8098ffd051618dc82a840f06ee2284a189427291a078c0fc810b0c8a3bb2085c1c1037606fc029843f002e10b47c4811502322a82038d0130c6e193c32e84d5081e0ddc79c859f1e6a01c4258902680e3090c0b0835702162d8c20c951d2a720e641e1828b051223d447b8ffb28620744038881302a23e820e8c1bb037e22b42158ecd038206ec0d881bf087e00dc2768ee30182014c42781d1080e0d5463f410b86ae06fc0dd88ad048611ec7ec80751e163c4c3a4828b114250c4a13810a86af06ec0de8bc701362e020b0c1c1144e0a2c7fa402d8c6e167c121864f083a07040de84170cba108420784d3056a3ed41c38279005a405c80f8c511e623c343008295178e289c03a8356805b167c1c382790c9e197431b84d31f6a3ce4210840f056a090c0e081bd005a05841d6905d20123d2c78f84b1051618e21d6c1610842103c15a81c1037a18041d68f2f1df60a3431ccbc700ea289a1d6c421081e0ad40e081bd037e18e41168bc715f2289c45080752862509c7858f130217078ca969602805b193c32e84d3038206ec0df8f1520aa3ff48358f3f09720a5457c8a2718da00b4059810b0cb10e1e21084170d6105861c38f3d02c241721abc421081e0ad4327865d09a610740e08417037e405c80f8c51202a3cc430083ad052a413400b8af9144e00dc772402d838206ec0df90551ffa3cfc25c829517c22be45138c6d06ae00b408886599dda005c7c44637882e1084358859f04f216ac31b824324de48b4339901f20123dd478f8fb7001e03545f080211e95191610290668c6f090c31b859f24de006c01280211daa3c9c79c8f311e5e3c94069800b186918de210840f0d920ad4327865d0132136432286ab0cb21ab431b46b1a87a0a02356cfa5205a16dc81946ab8cee)) (q (ReplayFast.packedGroup 6 0x26ec0a98a02825301040fe84210046107401581c30436052401f864f038206ec0de8655039e00dc4dd89d3103a05340a789f70252280a0e7c03f0c9e06ec0de8655037e2a0454e881d029a053c5628ad102530e3c2ea86a3025105260dd81bd037e073c01b8a8102922a720e7c1c1037606f44dd814913a504a601f8889112607940f1831f050a08f412181cf05ea0bba037c1eb03c901060208025204d010600b8ee71f4a04a402e8023037606fc037831f0256150421688eb28f223943c488e1110e20dc0d482ef05ea00fc20e84170842103c1db8c7301aa15c47af863705123d64059804103f2077c051814903ae090c03f463783fa078ca9281cf050a3dd412195c88ae301bc18f82ef0adf49bc20cc31508c10ede01f8009001a002c14482b9a4de3f32144c1c1037a3bf4a538f5880df008c7fa801d00de29220f8c7fb11b901be14081f11f4a01bc2a0828911d610ac252805d0056109c32d865d08a60edc14281e7284e0ae47b3800b01aa203a15cc02b00461074210926f0436024431c428980ba06fc0dd812b007e196c327865528f20a240f381e5050a07e40fe86350832146c2ea85d705d627347ac94f112d501be140802b084e196c32e842d11d651e40f3806f0252114c15c44199fbe49bc7b842b9838206ec52e809b195504a600e8f3480df04a4037428981aa4e6a037c2810056109c011806e8503005c77341f183e2109c011803f0cb6193c0e081bb037a06fc28385711da60c7c00e801705023e8476d8f290d963ee42a594e9034e23ac0fe94791f3a079ca53926f1f7641a437688e2850306fc0dd865b084e193c0f88507003a3b4c18f8023007e037415c84190a960a04806805d0ade203ca138fc7051115be0e081bd0012003479094a71fd1106615c80dd037e06ec32d864f03e2141c00e8ed3063e008c01f842d11ce23aca2f895b28f21ac4350838f0c6a256414281e720190ae60df81bb0cb6193c0f88507002e3b4c18f8023007e3b8c77a854b29d2239c475945f28f2322c0f387e11ded07c601f81bb037e1cf41a1812b002e0bcc2a0838f0ade239ca2f82b91db607c46458ef6857306ecb1e803f0ade23ac00e83d5083a07040de84170842103c20c8faf1e820ae4004800d1e2e529c7ef42b998e603547b8926f062a0ae220cc1bb2c7a06fc1a1812b0a8200fc179838f0ade239ca2f865911c2221c0d4943111d600741ea82f50d623ca4365841920d23c0c40780b30dda0104937863688331b2c01f81c1037a529c7d68f9d04861062365c03f038206f4004800d1e06529c7ce46b1838206f406e8c8b1ea231cc004800d1e46529c7f5465980463e847ff8c8b201d15be0dd8343037e04ac2a0842c8a17206c0f144f38966511207cc31f06e603e225fcf6b02da3c4a1f9c0d5207500fe01f801d0046009400b865b0cba116420e84210446103c159816107e640dc7fa82051dcd11be04884f320050fce0dd81bd189a2e6469983f3029e3ca21f9c1c1037633e4626809b13f10a2682c907d0a9641c20a8ccf913e600dc55f410b9a0a353c0508c5a812307f4b03403f803a042c01181bb082e103c01f963d0b9e0e441798151002e04a404841a181aa51f20a8c151007e008c08585cf081e105c1c882f308420acc7978fef1f42403c1bd8129038206ec6f58c990136294a0a8c023021600fc0dd963d0a82005c7fa8091881e105c2e7839105e2145caf6864f0fe610841599013081e105c2e7839105e60c7c79a85cf00da07040de828b291a224c44788a3012252040d082891dee3ef40598009137e054440e428983820dec76d80b314621e0c51941a18b9e3c0c8d88f22807f06fc0dd803f0a8200940958343034240ca140cf4f0a963cf20d0d0510a96409a048d43b1f5900fe210840f00460acc085806d0b4a196c32781bb037e024418f812b1da6005c2b783d5050200fc7ff8f0b1dc600240d088e711d6517c40f80d70a163d720d0cffb05ea108420782b305020a242de859b201100fe011810b037e196c32781bb01220c7c7698017025615bc1ea82f50842103c159828105120bcc1b9803f1dca3bac0d0842f0b7a0fca0d0c8e51146520201fc023021606fc32d864f0376024418f8ed3002e04ac2b783d505ea108420782b305020a240e0865d007e4054789828b0166068422c8a2283430704210840f056606fc4d0841d0076088c4f9403f8046042c0df865b0c9e06ec048831f1da6005c095856f07aa0bd4210840f05660a04144803f085e10b425c84490b7a41ea01fc31f037e196c32781bb1da60bcc1b9810b0842103c01182b3025615bc00b82810e7a01b40e088eb28f20684059803f0892406c14581e3007626820d0c8e511465204786403f91ca1e2447081a911d604240e081bd001202cc40f803f00820d640ef80a3014a26fc30b83cb02920684aa2832e851301b47a08f2f1e623bec76a8f3d00120a242168a2f11c2035c4438f2524de3cb4124841983fa073a048c023021601b40488343004a005c179837308323cbc79885bd1e960a34a1c44198cb6197422c8421081e0acc20c84bf08de198a140c65b037a1974aa6845308d2106479a40918842103c01182b30216196c32781c1037606f432e81bf1da60a04048801708d2009409490131fea3cd477384532b2a0a2c1db803714550a06210840f0046) (q (ReplayFast.packedGroup 6 0x2c122408580e2020c0428f0e81c7020c7878071039e06440718f67010b021410140e3813207040dd81bd0842103c0df800b00263b9c7e694a70032404c1598ff505162dd40718aa0810b00fc81981bf037a0404299904901063c3c038849314ad020e0b7803f2066195432e807100d2126c04290270042020c0a5c14b06e60ae42e780b88107195432e807100d2126c0e78fa500423cd40c8805709461a540d8847b101e058ca388e850106006c7734085807e40cc32a865d00e201a424d8fa500ae128c34a81b1010a08b40ca959f047a0dcc142814b0342007c7b38ff524de00542858fcd03fa3b9a116c03f2066195432e807100d2126c0d88fa500ae128c34a85cf2b5e15041408478832b404c32a865d00e201a424d82b9076e052a042c6550cba01c40348fa500ae11ec0d88007106e090c042816d1ece128c35f926f1f9a1714035c533062a1ce201fc6550cba01c40ca80690936128c34a81cf01b6141c01f865b0c9e07040dd81bf045a008481385730a9a0a2400a8ee700d611e4057806d003e0a1440f880f1fea23aca13850b085a079c01c95fe80d7073c2a680db038206f4252846918ea30b40358a7885130024122c0151dcd08b60ca816f032a3cd402a8069039e036c2838fa502c605b47b385372b2d06560388f0f032a080e7d6802d8a0200b20cacf0f032701c424983ac829b19b47e640718406073c0a68fa500e23cd40c8805d032a06c420b842100d2064c2d280b90d060dcc13e926f02de25fc7b3419380e23cd47d2805d036205bc0b1814b02da0dcc1448f6680e305340d880710326073a0cac071029a3e940d881cf0806064479a81938042579c230956b0d7a409c25285a5170e40ca0a6c3570b4a07040de80710a723cd4094802d012e3c3c0b781cf1f4a100c0c98195205a404c03280d91d9e06ec2379629103a0dcc1ba814d11fa229c17983b3289a119c089848108fa11fc252903f015e454c142822d048a01dc1e089cb0c1a273a1abc1c1037a01c429c8f35025200b404b8f0f02de40b48098fa500ca073c06c865b0caa02e41b9856f06ae40cc28c881d114e08bc124824f1f9a12fc81f43b3838206f40df83b3150601dc4cc456f81720dcc2374539839e3e940c88403005a40b403280d900e220147ec8f0f02de058c0b6856f1ecd100e0e081bd012e100c7874163839e205c43881628a6f196c20b8655037e14e429b831501fd16ae06c8ed1051a203c1b9888c8ae32d7c179453fac6e0d04abd44038a7e100a1d9c1bd037e2a340e081bf15ca01cc4d541638322058c1d981648a7f07040dd81bd0a7e2dfc03989de8a7f07040dd81bd00fa01dc4dc44bfa4de454c29f44658a9a0c92230d5c31f6907d62d2853080e301c40fa864f0caa404c25f8f0f02de119434195c30b4a174c2528fa500ae05bc0e780d9029600848138c75034215047b3851724de14cc23044659f4a015c0e780d920a6193c0e081bb0caa40b42ea85bb0172052c40f881311fa1524233846502ce129403e80af04661a2225fc071202607040de809704da585a038c203044e01c42d5446f838206ec40f838711fa0a1423384a5015d10662a78324880707040dd81bd18c22dcc03a89d480e307d41db8f35036205bc02c8387050a0a440389043094a1324201902682df003c008816e8807073c02c88132b32228c475822f2276093c8288631207d0ede0d88059038206ec00f80151fea3b9c0048387050a0a3405784d1208506c60e780d91f4901c602c806900e2089c20b8421048609f4117926f114e06c440e4387903a50ca0fac373051207d215ccfa520a60dec8094289a4de106417841f58c9e19541b980b90baa0bcc18f806d1f4a414c7b3837b2026175c0fa82851fea079c4499465040507d62eb82f303ea462a0b2c19102c90a062528c7484073f6478742018d2a1b1a0e7c03f1f0506c601f840282e3039459b414b807e3e9479a85311f0504a600a80211dce070400f803f083a06f420b865d0842103c094814b0c8605c47bf82231f1e23fc22482051f261c5c4fc8b991a6a1c147c881b11efa529c1338f0100e6339a0d8c421081e107401f841702e219a47c7417182c21a840a586431dce007c20e84170caa10841118171070e0e3c63481b1039e11bc13394f10fa625b43d241cf837606fc78d41b1838206fc52e8b39006a34c20b8c1490ebe4ce20a5c01f083a103c01f834702930e3c17941299dce00fc7c3801f1ff60e3c31a8fab01720a1406c806d0252224c0f1820520b104a601f8f87225e526c7b5926f1fa900fe01f82808083015ca32403f80460edc7fa8fa5004a010401f864f038206ec0de8655037e04a40a48039040600ec10089991336053c0a689b3134e0e3c2e9963d2bae26dc30c83d302963f54a53926f097d052e3fd80410362111c221814b02df0ae47b3414b82e205bc46e41498056008c20e8421044604a402081490296073c40e889305123f542248fe28513193c32a803f038206ec4e981bd137605344fb838f029e280c2e981bf133a49bc0f2831f0256144c4ff80e71ecd052e0208149007e07040dd81bd037e00dc5408a9d02960a24a53926f0296142c00e809b1df605b479242898a160074b02412980560104011841d037a10840df81c303fa086c094806d039e00dc540815315a1073e03681c1037a) (ReplayFast.packedGroup 6 0x1e6429b46458e6e557432241778b1205da22cc6630cee116227bc4c508e902ae27b80aa92cb0c541ea495f81b606dc0d9854d101e465408e4955862a0bba42fc31501f30bc407c82ee824344b4090885f12bd2536188894385e206f4177493d862a254248fc5a519a9238e30d85d48403124c10048e189fa1b1246fc6912a2a124c13c95db09a2115c362489f913e429c0049130913f003c0059090913b0d1c107814c8fe3103419c8222854743b4005924e83db07b446f83e7059a0a8c0a683ab0c72076a0f6c89f0fe207b40eb47f1913e0f9c166889d0fea452c3f8864b18ae541c3be489d91be0f9c44e889f1181237e1f382cd113e0bc4185814d11830b5c0eb48bf89723a2a0b2c05502c922be03380631919227e1f382cd05aa05340e08203160605cc17681e92b7122761c2838f029a0b3415a48978cae52fa446c0612b51222e2b4896a91130b241ce840682670d3c08a8132910f1a5caa4428987520a22278c61d09e2054a439c0db101d1e06338878090db017ca2a485b871e20de178883705e52166a9094c32b225452426c5190a2e170c2ae81528e7f01740c8854d0e7d04163d38104815702ac4b94841851a544a41bc35f0bae567cae78172906b0baca6b47118fc61a6414786f70e2253e2021c8350085165637d8579122504062ca81008fff3dbc8f347e18b9e14623edc0dd00ae002440b43578a360d5c28c47cf81b632a23ddc5672c791af630886bc8f4f0ebcafd47a185ca1e5e1b0814c8ebb182c3fd81b507321d720f0c18300e607823c2c2e5024d1e063f186990df10cc61a681df06611de627682c48ee31384024475f836e17a4073884c89d713b42758a1305ce36e23aec78707c91cee43f80390d1a3272393d5f907220f5c177471f8c320284368905a8e3b52ecaf1829a8e2b0e2c3d583e305e51c2e1e5861703491c2601b834f0b1604d226cc61d09b115e61f387f2880b0f5c0a6440189da162c01b835501ca232a1fec3fd080210142bc81368e0b14cc28b40bb874e02ea37fc61509c224da37ac1b50bde547c34246f18b0a22ea376c68d089d134eab584d289471ae425146cb8d962b740738d868d9703ac0728ae8858b026c16280be8bc7178c3658c150bba305a365c5df0bca309a2f1c5e90bda178c75146c782220d3c09a43f18c2e222a1b8c3710b4220f21f6c3f107da58222fcc5f909f2054a05cc4fd01711af63a287dc8d631ac435e8acf02322b0a35ec11102263472358cc55153a045462440498c1e0122344c8011649093e1aa824e831317dc0c44683879a1f7232fc4690935197607486588cb7044c09a465989da0d54a254655838a193e19183fb04b5190e8ec937126b518e61d483d90299108e257828d084518de033942a8c1b0cac2a9811e8c0f152c8b345c581ba0c922cfc057195915ce9858667261d15be9b98207261914e685e90b303fe42d229bc5130e7114069158205246512fe0ff90d6892b07fc8524491a6ce11f6334930288df0e641d1839f1afd11860e2882c88a7354c2f28d40886307f4006850a884b0924008947b2a2510869bd852324850e069df85b725e1093e0748136830306041c0824f04924d4a20ec0390181105e30385090afa331446d4411840a3b72207c0d918e5100ea54819112e1059606a800f02da05921ffc6210c4e146a1e0c1e7290e04821dbc4b32c5e119a1b6c60307760db21d9c51717d2146a1d6d47703c500b601695d086eb00b49664123805a048a1abc02d2b610ae60168b2e856700b45bc4289805a2d3a13dc02d092909d60168e8884df00b45e94245805a1ffa117c02d092108b6016827a843700b42184203805a09ba0e7c02d242907060168274837f00b4b0c41bd805a56920ddc02d2b4506c601695c6832b00b4ace4193805a1c7a0b9c02d082105be01694ca82c700b45894161805a2bfa0adc02d11bd054e016865e829b00b4212414b8b6a05ca097c34305e504a63fd83cd11a902e6045962c8123033458b956c810b0e749344083aa762f9a038c4af1bf501b62a98872807f1c7442980ee805b01c432e865500da064c016803f02de3c3a016cfa5010600b42d28071037606f420b865500ae0174031815b02a63c3c79a9013025e2e3c24981290fa2414c3c08b8c810740b40328fa4807f01c432e8655007e01b6101849a807f00fc252802d0b4a02e420b840f052641841c8403f807e06c4787881f11d6167c0369033039e020c79a8021186e409a041cfa50362020a036c59f007e06c47878fa500da3cd4041c16302da49bc7b3406d836200b42d28021204e533463a403f807e40b40d8881311463eb40388493207e00b42d280b906e607040de8243045e404ca53814c807f01c423d941d039e21e47d2402d80e2020c7878203005a3cd4042803f206606c40108fa5204e01b4048869f025211e4809851b094a018c071c54118e90246036802d1e6a00840418f0f0cb610740e081bd0cba10841ff94a7003e3f347fa80151dce114c10d81fd02c234ca036c02d1e6a00fc8198fa50362020c7878085038206f403685cf2c22203c40e801520a60a14a1388a7003e3b9c8d88ff52026078ca538090805b021401f9033013200b40a580831e1e07040de94a71f9a020c7878071005a124cb0a402d80e200b40418fad1e1d02160428f3501c63e92042c0851ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39746f18a471c461fec1ce81c500ee0f440dc83530c9d0b160ea82c51b0e375c0ef81c926050b16197834d0c0a17046e28dc91b6635dc50b857f0ff60f3427381df037200e428485e3072a0cb46d088c7109e24dc16285df002e318cabb8dc68bc70f343fd860511ba1db42ef86d11b8e18746de45c1873a071498181df1c2a28a41e687fb069a06e401c8129064622641fd820904b6077c03b8e02865f0d346d58e9d1d1e296c71c839d0ff60f3403b81b90ca907c6029832f03e211bc2848d951c4616ce0e290c88a13432425f90db03be35dc0e28dd683e307c42d9850906b206dc2df8a11144628dc5318a5d073a0f2408a8129118a0cc22dfc03b084116ce2848a0d146a290c0e2803b2191142601a842083e314245788b091636269456f8b2116322ca41e883530bca139c0dc839d0afa07c2284c509133e268c4d0856f838a077c9814509869a06e42848b0b15ea2ce45a18ae316660f242be87fb073a179428ac4e911b9142601c8421a19212fc877432f88420cbc55e8ad915862b045678ac9158e26741ce87fb079a0d2c2be85e509ce06e446e432f8b1211c41978ce31a32342468b84d380ee1972238c589036e27d44fd8a0713f203a42f284e70ff622ea197c34f0b1206dc23884ed065e04546b08cef08a6344c3fd83cd093b0e7446e4471869e16240db8ce71a1634ac69d839d0bca13a43fd95ba865f13b401b870910c2219c45e882701820cbc67980771a890cbe1a783cd065d10866768d531a3635645668d2f13fe344408a81b7069e1c241ce88650251060633887130e2e0b9417382db08361d5433c87530e9a1cf43e0867f0efa15ec2cc859d03021084325840d009d1086029877f025610842388c530d6235644ff861907a620acaf9447188de435c0ef8b1f1cce39545238c8906b2196c464877888df117c24e8a5a88bf00e401a8b368843014c6fb8cff15f6378c6378a290072044485c44179ab2077c73543a194ee278c4d78a4707a2044438f41818ce21c4c35c871708361f043be85990b3a192c33f87c505ce0b6c20687550cee19e43a983a116621454027818109a602ba0c0c717081a013c095838f06e60b9c172805305b60b84330870309b611c40c0841708be1082230c0d91da1117e0eb846108be4c4c235c1fd21c111868e181fd2139117e1469481114224fc36a84b309724ea2210d29925b24d649b0875923a5105e09586b10842105c94c442180a6054467e8d0319f6117c85d4417851a0a548d0418182560e3c17382e500a60b6c0c095b72656105c358929b254a42fc8d6828b02a1105e20b856f21b9105e0fe81ff2221060609580532c3a05548798181040a0544358828b23450e863aa82f28303505c9388523281d05562109382810f055420a841b010e1df4328846b0fa5021e04389b30f8223fc3894155810e26cc47f87168267039c09940fd882a106c1d04087810e11ac38c84150f99021e1e289b30e7a1c6c39581270f0a198c20682bf082a0b8416d82e70d6a1adc0ea87130b66576436486d90f1616f436d8097082e1fec07e80871ae6360c5d88ce91b620f440da839f06a644a2043c5e30e7a06041c8808702a906062f18c171c86350c75189dd14d1021e043818082ab38ac6918e7917e2277452740878ff60f1c3c394bd131e4e64a5b88cd02aa2e6c0438bd6830334f46098e3f1cee0d4c1e3875c81fb025c2f181d50e7a0e4407e846f0a12117c0c08a511c5a39f45f984611a49060622f860b0ff60f1c3c394bb131e4e64a5b88cd02aa23c40438bd882ab0e5c0aa81808a13276403e8077138627044dd8787038a4d1a237c50908de0f1c1e88dec88df1feca5e898f08de52dc5fc8e311d02295407581828a1329c460e8e491a963aa4230c07708c111be4c988272732137c28480871746280c2378d028a13137c5ee8a3f1bb211be03e809f0179021e0e295f1010e3f1207ec7fb0e7a03f45db8da51b1233c46e081b5078e1854a8d95f081fb1cf430580fd0eae14244de846e8a13283c6cf8d8d19ca35bc04f83cd03be1c72237c60b078e1e1ca5d898f132224ac46285c108be36146758d751b260d4c0ef832c81fb182c3fd80fd078e1e1c4de94bb131e24ac2e085bf08be36fc2848dbc81fb368c5078d7f175a36842be84e908de01d407580fc937b182c3c3815517562e444de81b913a923c65d1845f1739105e04b85e307261d5c28b88f10722105a478cd451832277c722441791e2275c20b8d8a93af275c4ec89db08be30ec75d84611ac527664ec916293af38cc7288ddb1c9608a44eb49df94d636ec75289dd86a60714075882d80e620b220bca1d1776373c6e68dc91b8606e427480eb0a12117c831841693b7308c7558d5108c303ac1a9846093b3460c125915893af117c8b149b393ae1dec32886630d6a1c6438984150d3226ca4ebc41b08d61c624eac7fb078e3194af849cf939e177c2f28d54939f350c2ee8d3e939b18443fd83cd0e8a413c29449b3883e1f4235bc5ff0d6e1f42365c7992bb10f4e1e987dc8c8b1b2c32249a7a6fe19b4989497f8d3e11c24b8c5990d025444177496d85e61d9c3b28671028925ae349955a8c47036ca9e44738b92193432483570a361a543118472861b1d9c3b183dd22950b2e186935083c30b2c0f0496980ae51fa4b3c69b0ce610f42fc84748a6f) (ReplayFast.packedGroup 6 0x54617382db05c2105415f840d0696012435c870f1a1a33ec5648ce913f61fdc1aa80e9073a13b432e8d450dd603b40348b9b02fa273a024c1d50e261f4436486dd0dbe19cc3bf82f902a233d46878d15009227d20a8c77f04a60be41a5815119e6337c4f883d1006e1f7c842824e84a70be45658ad9157e2674024c4e1013e0f4402489090fbd05461ce805306960d5407481511aa2281c21480370cba43fc12990ca82a30be43bf8053065a0f440a88cfd0852040c854432d8ff60f9217bc34b159a33fc6888ced1aa60d541ce82f71a7e1ae438987d10d921b7436f877f1ab20be43fd94e485ef27fc01b84ed1a220d5467680771196100406f836d173d05e605f9581058a07c417d81470696094438c87172c421ae435d86c90dba1b8433981d5065a19443258593065e05e469f8d59159a33fc6888d4719da354c27387fb07a21844160835508520e7493480ed132e24344e787df097a1dfc22e85d482f35604162832f069609440bc8d0d19f62b2469e8ce91a8a35041aa80e9058213841ce87fb07a203b43b688d50bd234644328b9b06ca24c41dd8c4f07c205320bcc4e70bca0bdc1e28d6119de34046898d490ff60f4430a8178878b17942738349085233ac6a88cfd1a1e0e74160835501d90d269d6866926410be630786111aa10bde2f284e715822b2c55e8ad9157e2b3c30a82c1073a1fec1e8842911b62374990891d05ee0be4295432f836e2b2c567842920490cb63529581058a0d2c128877b0eea544420983490e361f240a9832d09ce0f1419781b3036e18f454e8ac315b2189c4e68ace878b1fec31d8d591a2a2b6407481772052112481c432f89ce18141a5832f0bca1bc407080df00d2063c5c980e901d62a02197c605041a356467f8d1119da0e74160832f11b90d2e2c2858b15990cbe2f289cf1a36186c3b68452865b18141068d3f1a1a33ec5648d3d19d234646a28585036e1384160839d0eda1fec46e8d410c36273a17dc0bf0b3a201c20d87170ce611420f8c0bf04a20b9438c87170d7619d40f84147817e0944ac08ac71a1606dc1aa81471a561ae4a7c95c50e260afc20a82e119f21b2436e86df19ce34ec696839d0ff60f4446993990bfe1f4430a81818efe1f7a0a3c0bf2b022b1c1628d2f0b1206dc12885e5028e1c6438b96210d761b743708180858b1cac43d425186d61cb43bb41f186de076c10e418199ce34b469d8cf91a162b1c30a84df0ff60f440bcc2c106aa12720a3c40d057e106c17082db05ce0b94ab4877b100e33e46738d310c9615ec2d08d0b13f22b1c1aa839d037213a40768d3b01fb1b743fb40ed8ff60f4430888dc817f1cf43a687530ce219e433b87550e2e1c4c15f841b05c20b6c17382e50d4a1ae40c083c501fa075438d87730e561f2422881530c0a07c405f80ed041a051c6738d0b1a5e34ec68b8d3113f20d2c1ce85e50ff615f40dc8514828f0834076860509ce051c6768d531a36356467f89ff1a2215fc3fd81b906960e7446e876d139e1b4430e8d46828f05e41288146841b083440842518ff63fdc8149039208a33cc6838a07052a112403b8f371dd24914788420d879a0f246834179836606e482089d313e6281c368862b13f9051e2f284e70c0a1bc406f85eb002e051a076c6051a5634fc4fd8d0d19f6351468c8d4119d216140dc84ed06960e741e487fb11ba1db44e786d10c3a34f205fc6050e36075420a82bf058a02fc1a680ed041a1fec1e681791b4e284c6da84eb1ae616140dc81df04a217746db86210c3a02bc3728db108524752128c937118e0cb20bcc3cd0ff618142f28179142236b46b881b909d215f429489370da2231c6d483310c56046462f41798bca0d342c284e704a21bc449b80e111ba037c0bc88c700d217ac0c7810906622ea2128c1b91fe6077c504412989ce16142f281290de108361a68dcd1af636bc6dd8a1d1b1615f41e481df09ce17940dc93031fee22ec094c2fb11b903b6302812901da38142b78e4481db0d341068251038a376c52083c903be3fdc076425189ce4c0c7e78fcb03be038403b8a32841b17941a68a631c7a3a8470081b909d20e740e2857d0792077c7e188dc825318143fd83cd025208341288a230ade28da128c5e5069a16142738297143e077c9818ff301c2094446e4297873a07147e4420d947215bc5124129879a1fec1a6860501da0cbc27680390252374c0ef9303041a09441cb8247018238ac42388b5117a0a5c1988099013604248c88c7c841b13b42c281b90c0a101c46e884f0bba1de4721862118f904a601c81b9069a0e740e2812911321a1c106432f9c6a15bc6f940ed83721794274807701c203b42be8e3b073a1952076c07709d206e44978937104e240c44480bd090e374404c809f08ba0af471b40e18bca161407040bf817e28d47138d7d1c42389470f81b90ff6179427380770afa03864978903125902fe1a9832f1b2e36446c78d9b141a35b42be85e509ce00e43fd81b907a21d0c49785290de2237444c882701c203b417d8209018255e405f432f86a60e740e285090ff60cbc6ef8ddd1442179427385850372237499587d9266114265268e5b1cbe13b401c8077125a2124060432f8ff60f441978a43148a16142f284e71f910cbe1e887fb0372234c191939907f652ec12b828d26050b161628e6b1b2a)) (q (ReplayFast.packedGroup 6 0x1141f083232ad223cc1fd8b4701d71dc4145825681831614ac084e70bca3f2c9908fcf01822ca45ab8365085255a45b340c187a21e4407688dd0c0a18545a68b1d155a164c5b6408583e202fc12880750e321aec0ea82fb058a1ae438b86750dc21b7436486a52c420124ac080c1005603f41a980eb010a2bd45718b3716862cd4599839d038a179430a84df02f23efc022817082f30f443fd958105ee237444c857b041254440b8c1df163103ae16482c31ae102160db958104a20b1401580fd06a602147478da71d2237cc0ba839d10ca0bda042c1b72b020944162802b01fa0d4c075817510ca02146fa8e951b520e7417b408582ea10cc2f28589036e137c04281511c0102160ba8867113616240db8353010a05446d781c502e2082438d81df0eee0d9472d41518ff6185432340eb80a636ac07580cd80d200540664085836e10cc0a881751d3a36ac1e8808482eb162412741518ff619041278e9c81fb38e45858dd11c7a360471b8e350b1206dc1ac82c307a21fec26f86150bca191c46e843307460e5c09b8bd51c52037c59f40c18d4a030471c8b0b1ba238f471b8e350b1206dc3fd84df0c2a179446c8647120220bc07e8a370c1201a424440fd858600d4a8040c18d4a030407e81511b5628446d78d711b52369c2c480e9006a027c26f86150bca0ff20a8c1c5028f43249938205260503f6352860900d203f416480ea81fb06dc6d58daf1b52369c2c487fb09be18542f288d912021222075c353073a071412d88b3116224140758e9d1d2a3a4426f85e5091103ae0db87fb10160f446fb8df31bea16242f284df0c2a24da060c35315ea2b8c5a18b3516660b0c1e8839d038a1fec06089a90c12115c034809904b622ac1fd88b506460a6c2088fe08183137c16183530372027c03b956f111101d602482fb03e202fc16282512b02103415f841508360b8416d82e72ad21dec3bb81d500a61944325857b0e36051c07e8075018203ac1a9815115ea2b8c5a1839d038a0bdca238355060505460ba815108dd05d60ba817102f228420bac3531d3a37dc6d58e970ff60f440ba839d038a222472a82f710d2226409a876f041105e6127886110ca4e640b88dad1b5e35c430887fb07a21d0c0c08da682e30d4c1ce81c502f103ae07e8e391616374471d8a371c7a36041e886110ff60d5401a83590cc204dc0cb8865072e1d0c7148e350d721c4c24c86cb0dbe11e2060c71b018211bc0758b77161503ae1a9815115c626a454581c501d617a4416415186a600d40748a63144628443fd83d1073a071443b40c18e3603044d48a3704a62842060c1070182054471c8b0b17aa0d641d18073127105460e290a302a2301c0748a8a82a303ac0b840c1820e2b8c6c08daf1ae219145d787fb07a20e7c0cb4075817e103420d877b0c9603f43bb871b0af6194417d81f12b020b9c029825105c20754ab48049058a054401c80750182041c19786b90e1e1f0404b909106961914853434b80ee071403990d321a243543eb8c18865f041c3898675031a16cc322418da15a125485140c1809202fcac08251058a0bec20d956903e20b840ea82e700a61dec328864b0af61ddc38d815100720d2c03a8049017e560412882c505f6106cab481f105c2075417380530ef61944325857b0eee1c6c0a8803909da103407e8147082a0afc0c6832f078a030441785b315d62ba457685e50ff6184432343c589da01a403b818f15d62ba457680df0bca1fec30888ba865f0f241aa8658831b0d4c01c84ed08361dec2bd82db05c20afcac0832f031a01a4060884f07c219746d98e03078a3a921f0c35316922b9457b83c587a222220c6c41b0ef6194420a818c865f1fec76f81c51b7501d602480bf2b02094416282fb083655a40f882e103aa0b9c029877b0ca2192c2bd87770e36054401c84ed082a0afc03a832f06962c341ac83c5079301a40c643c591960d5606f836c86971ae4389867508410cbe083803905ce0b84330832f2122025c35c87130cea1ecc86484bf221e42b4871824b0c890cbe03484a31b0601cc5eb407580720b84173805308f60cbc04b909100ee01d45d5432f82060db20a8c40d01fa0b84173814705b610540a8835900760d2c1298a411476287c51e861107a20cbc06f80e706da2702197c7fb026e0cbc4308a39273206021a5ca171416282450c8a1d01d2093c3fd861107a221849cc832f1426060635c87130fa21b240c0432f89ce179437842f78ff60f4446a425386b20e740e281792a82037c072836d139105e60748823049d054617382db05c2105415f840d1362268c4d7899f13420d4c1ce81510d921b7438789b70fa218441e8877f0659054638987f70d7226dc4d587fb0c220f4427385e511b9051e0dc81b71346267c4d481c51fc23b7422482051fa6009c7df404985f607c405f82c504a256040a3817908360b9cab4877b0eee19443258049037206dc4ce40498e360b9c16d82e1082a0afc206834b05ee054423d84e704a60124352870f0fee0f141978d1519c21fec308807701c10cbe1978354878b26742388611140d0cbe03b832e86ab17942738cf3157a1fec30880e90de10cbe2f284e70cba24b456c89010ff6184446c425399de2b3c68984d31401054615f841505c20b6c17382f7069605445678d411a26280435c87b10cb9) (ReplayFast.packedGroup 6 0x498a0cdd1530d261f0436184fb2906066c20a83a90e2e0d6c3d2419ba9061f0439986930d860a5c14c86630f821ccc3b985930b3a16842bd91530be61a4c36184fb29060dac352871b0efe09443d2855105360534b1082890c721c5c1ed86c903363ad475b8dc51c223a5c5ac8c251d4e399c66183a7058217bc15a419b84a6066c1598c31186630245498bb51796306c5f38b85074a0b0415ac4e1069e1e42159c1b501ce2ce45b38b65169a1fec3db86ff130d0a6e15f82e505b60b9c03e825305363a7c6e58b651abe29ec6188359007601cc1d180e710290a6e3fe87b7130626144c4891d104e149c14d8a93176a2e845e581b7074a0d6493483d118650a6e0738b3915d626c4567807309da107203eceb500fa3adc6e28d531c222d6461287fd074a0d641e895050d090a661b5869312d658941ee83a9029a1c3c331874d0ef6192c7ca41e18e9a198a028c36b1d3e372c5b2880708b257bc028802b1862078453d4297862a520a12bc34d0659094e2f485e71861066e293891910524e644c387b7199a066c76142518d261f0436185e10dba5362127c6770ad210f2114c3430ada0826177851b0a2e1a044b641f18c3615dc32885d4838b05241598804832f03742db928a83270c24187814c831f18840274181862a14cc0814179852a100a0bbc0db083105d633b918a82e3131c26081530b3221320a8c86d0522587c45041378b7221bc8a740fb86d203ea023c345008e576a094d18903265482083d4c9260501d6326869b00e90016002828d286e2ff207ec28b29321d22076c2d707be07a415a403f801604b4069803e81d72ff4a14884081d3017c76340e58a9651aa070c1fd040e48fa068cb2902322aea066d2b32556148c90140c189da236205fc113022a3222043cb5d16b21d1458f408597ca30943a28c2a80fb06e40da89c880ef1f943f4877b08361c5a03ac4cd0ded01261e7871e808b021c33080bf04a20b140f882fb009201d438c87172c421a9435c86bb0d921b7437086730cea07540428045036e0d642c5803b00ee01f40608d831b16361c6c284e70bca03840a88069086624cc09b80eb1755030612882c5018200ec2c58359036e033406887fb07a203946d98dbd09ce185407488dd073e0e545d98b3f1b4103a62f6836d176503963fd81b702ea21a4203839f072a03945d88b3f1b39039607485e502ee0bf491740d19b9203a4928923b03fe48ba066c58b036e0b14128958101be041c09b886110c6219c43284332732240448d8723019a36ec6e18dc90bca112c29584290e3657946e640cd87a20bdc1ca80cd01a236746cf84e70bca0542068c6a501a236c449680690f4d03461dd8128819b0eec6de81291b4101f6352807704a20b14060803b0b160d640db807d038a0e7498190c903be033407282f701a2219406f813681cb0b1420b8eab06ca55a43bb8eb70f9610a40a683d704763a0c114931481a30e740db87fb07a20bdc1ae886507f604dc12d825701ca01a4114933517ea2f941d78365080901f601d858b06b206dc35282c504a2560403e8e411c9a391c27387fb07a2185406880ed11ba0e8c1b68bda81db176c2f68bdb0aa24cd47178069072e08a429240d18ff606dc06f8107026e0eec43088692732101c3ef83970efe1c9c717407d8076162c1ac81b70d4a0b14128958101da2184431886710ca10cc9cc890112361c8c03e80df020e0eec06883d105ee0e5c07e8e3f1c5604a630a87df0efe1c9a07ec4e70bca24b40a880690f4e38b2068ce451c961794225852b08521c6caf28e4e80fb03f4722892d00fa034207ec2f707460e5c068892d17ae2cfc71540ed8076162c1ac81b704a224cc09b80df01a203b41b68bd881db162c09b80df036e09441b680ec81c3138407040ed89c22f5c5ef80e18ff6185407040d180d24cd45ec8bdf17ae0f443fd85e509ce18540a888db125e237445c88ef12060934225848309620a6203bc251058a030401d858b06b206dc03b80d11bb6375c6e98dd50ff6139c2f2861511b60384432806900fa04dc5de80eb81be4cd2068c03b0b160d640db82c5038a0e7486480cd1c06385470384e70ff61854068813701be03945e483bb0c06063c034825b07f60c8c1e385511bd103463fd839d038a218c434886507f6222446d825b078e17b40348de90f4e2f22066d58100a60e740e2817510c60fec066825a80ef162c0db8076818300ec2c581b705920b0c03bcd771ae635d46b58d7b02ea139c2f2843302a10116ac0804505920b0c56d4045858a0944ac0804515f62bbc5838af715b62be42c283530ff6139c2f28615052e03ac07083cd078e01f45788af3150a0d946ff4045858a0944ac08045028e3b8403b81c515ca0304574407796222c34273814701d603040e28b15161e1fec30a80e100d201dc06889a281831794273858515ba2bb457383530ff60f4430a812905fa2372022c2c504a256040228add15ca2ba45768ae706a6139c2c285e50ff60f4430a80eb01c22374034839f072a2a0c3d38ae0808b0b141289581008a2c4458a8b0d161e1fec273861501820384075cfcb1fe607fc81a40c1819a014a022d58106a60e740e2930303be03b40608b5d163e2d2c3fd83d106ca011493483232ad224341fd80eb16b103b60ef81c5073a0d4cac08b49168a2c6c3fd83d106ca))) (q (q (ReplayFast.packedGroup 6 0x35446b38583036e04e2099c98f13221604432834f1abe0b2456b81331a3d04d66ac8c5319fe01246a340d18e7a1dfc0c681b7026a00ac01d803508b202e452e8a5914c2297c0c280d0826b0d640f98255026a21849cc87dd1922057c63b42558b06162466141f386b207cc12a83d31322219409a85830b123a9a12ac3591d5e383c732858302bd07ce1ac81f304aa02840d2888110ca231409a83310b061624733425597a2387470a8e1b0ffa1624271875e83e70f4c024899110ca04d42c185891c2106360c68a7f150a2a3c0248a9a831b095c0c68afb16ba0124557418d836a17a40c6825503e615f45b3804915f9095e0da8b5516ae2be458e8b51074e1b34161825684ab138c5b58049160107ce14b843516dd06360c68ab080ef520c3e0873300a20ec41b586930d821dcc04f834b029a1f9c4b585cb0f4a186c19786770c9a18e43c085f32bd21cf4a8c8076831b2ae455a8aad030b138c1a9413989c60a5a088ccc30222399a03bc05129060ec43e0873306d6053434987a507b60a244b585f309e218e41c68373015e061405f807702720d1424d4077843a1ac403b805303e6051c01d84bf03190616a4187c10e660dac34987a50c7201441d8814d07b602bc242896b0b4a0a241c6837308f6090c0c1831b043a1ac403b805323ca1b9c8e0846b23a1060e057812b06e6090c15a8083233a1b9c8cc409f8916123c0a985cd0fca25aa041c0af030a020c05f818306ba039c04f835a830b02bc039825506aa2a240c2816d224a448c8908423223909561818b4d04aa2ab2181c30301ce3a9a1aec0bf0306039c5c089c701362f1a1adcb75013a26fa1aac0bf01ce060a04fc0bf0306028404f80e71371063687e90e3222243143ac909e81c30634070850086a715f414b434b8f821ccc34986c1245a1d4c1a5434f8bce1eda14bc7fd0bce0a5a1a5c05104e61f0439986930a2e198c16d874d12d50cbe1b5814d05120f744b587690ef61944aaf432d8d261ea43d2861f0ba2194432985f30ef61b043f182e10e2d01de03b84f92b350bde1c5814c85b717cc2e8864d09350ad61c5822c852f23642c087b6818306e42bf80c0826715f409941df87ce05ca0b7c34d024f077c39d40b78f4a1fac3f387170cae1dea03ec5f30c36054a03bc59d08a101468a9807712d617cc2d294830f821a4c3d283a906e605bc36184fb0e660dac352871b0efe48b415a877b09e2054c39e95e911fe049c3c286770eaa1d4c30286210b9a0afc16d82e7015e0c54b0d838f0aa20bdc0b0805100fa020c05f8183036e147c29080e705921ff43db897d1306261c9cc8865126e02dc4dc83d313a102de05b84e5026a0d645ce418381a2060c65b809b1c0d060e04e809f18dd034653683a1145102fe45689ad133602844d04083a34e46b48cf91a50846468203ec07d0a3e148403980e7017e2d9c5b28b4d13621fec04140bf81a21fec05f8119086a26942728b1c817f266c55c8aad0107139437a407381062a1c08c811514fd014605784fb02a618141b5877b0e7a1dfc191807d00a2020c2a2818280a313ec3bf85e9052e18fc2be85850b12014457589b100e60b1a03ec07d017e2abc08c8b1e852f1ac4228849b00a60a5c034818d058e03848cb8ccc8647483c90091ff240a108c90342fb8bce14ac23687b6859330846208b8d179e2fac1e6871e8307060c12985e90bce2e3408c8bea830714ac48c892110524e6443e89870f6e0b2417d8323030631043418bea864729f43418a4a85f7366408c8c668593372c53d818318610ad63e087330ee6164c2ce85a10af6192c8a9807712d617cc2d286930f4a0dcc0b785070d86520c352871b0efe0bac18a838f0716013c2a882fb0ba2064c0958493057e0b9416d82e7056a480c93c896922790ad6029889f052e020c03e825305664964128d24302ee016489841e184a60aca03bd1530d261f0436184fb0e66520c03b85f30c3e054c3b982510cc501de8a986930f821b0c27d836b2c4a0ea41ee814d0e1e01dc0f08f9482df1a4c0b7866280ef192c03b429b8cd24fd20b7c6930f821ccc0b787a90f4a1d34128416fa9060c540b74299802214c20b7d48307520dcc3e087330d261b0c0b7854122a613ec1b586a50efe0a642f9879f0aa2145c175961b071e0e2c0a6870f05ca0b6c17382f7031e04ac17d80af05360ad49468669257d0ad62a086b105fa046408a877b154257a415a429b8a82063c28b85a50f821ccca41836b0d261a943bf82c9150e0bf40a9877b0c0a1734af4867705360c0c0688b1f134a2c7459387fb09ca15f437a430381ce02fa17ec57b0b3a0a5a17dc5f30c3a4d2217bd5ab2ab90b2628b818f015e04ac8d4920925824a841488af11bc6039c5df42c5858a21843638a9b150a1d1438f42c58c264e6443a86bd034a02845e84297852e046408a8aad155229fc0cd8ab8852f2a1c14b86130226034458c8b1d164e1fec160c4e10de90a5e6438c85191e066e30784e10ffa1bd20b7d1530d261f0436184fb0e66520c1b586a5052e0a642d285f3033613c40b781530c3e188430d85cd0f4a1544916877b0e7a57a447f81270f0a19dc3aa82bf05b60b9c05783730efe0e3c0b0814300fa0a6c16080e718662f2c60d8be7170a0f44a9d871e85832bf45908acf056b077c321429ba47a491c936925f0846) (ReplayFast.packedGroup 6 0x1694a2140518cde4f8201ac7c129061ccc1b58051076200d4170814d07161a4c3e080b6809f482c10291fe809b18840bd40498c4a3e3201cd0b1211e05b4850403580ee520c3e0873306d6014402681df00921dec2bd864b2b963c24ac086930d820ec4352871b0efe145c18a961b0cc6023404183dd0f3e0bac1c782b502b61fdc02780f70d9219d43398053010a038401c8035151627146068c051812303c60381b709de183c1a94039825600e401d808700e614e2043c03b01ce022c34680871d66434c89590cc811742540b690c4810f1a340ff8eb9198e053c8604039815e021c05f80392136427c0ff909881071f0434986c100a2520c18a808d0cc6586c39980491e1201dc1b5804d03be1dec2bd864b0ca2572cac083b10d4a1c6c3bf87a9046e124c2eb827d291203dc20682bf00a6200c364867501060214070808b028e027c0b69091007600e4043409f9dc216fc0438a8f15262a44276860f06a62a62045c035151627146068c051812303c6038bc317de06dc1ac880109de183c2f383c32a6100d604587fd017600d404f89a881172d040738e9a806b260c4c288650ff2088459e8e99006a24ca042c10b010a27e469c8d311a6a34b42f7808a810b021406084ed0ffa02ec37a89850ff208846ae860f1a99021650089fd03362812041c0530106021406880bc810b038408880e7010a021a088c46f2185020e029810b010604443dc834f07362fd2088ca990b7e303a041c97d130a4e343fc8083044221fc4e24083952e16fc041410b973a2e644dd8b9f17422e9430784e103720a5a068c0c102fe0e9c05d897d130a4e343fc80d10442039c56940d19a4e33fc1e1837e8183355c6af8d4f1aca17a404540bd937626744ff8a0501ce0bea04fc0e714e629b453a8a5b0c1e0b02041ce751bfa020c6064085810a117c01c8b4116722cf459a85e70117183c1f74087936226644d689a9033626d2042c08516c22da454b8b5b16a22cf43fe85e70d0a183c2c080c0810b13bc383894912a64e3446886ed16562bd4545808387860e641bf40778f820124a4187331e120dac34986c100a201dc3d484690a2e0cb203bc04d0f821ccca41836b00921dec32583dd0fee1bbc20f404d8f821ccca41836b00921dec32b86510d261b0402887a512d60ad432f94830f821ccc1b580510d261b040248f090ef61e944b595cb056a12142d283730af65604352871b0efe013403b840d057e09c413082d505ba0b7c029851705d60c540c7812b015e227c0419203010e022c042809f017a039c05f91a2817b11bc85c409f813e346c3a28d58813f0be407381330e8a2b0a042c085017a027c1068b9d13762e545b88a81006e0b1205ecbe30e8a304204fc68d1712307c61e81b30c2e13841a9408ba4fa44fcab281a0810f021c0f08a9317422f2c4e58be7185e30241ac8126810f014c6a9846f1d2e3acc34690bc8107227c2bd82fd00e61ac404382530566020a043c111010d020e128923124d6081c855404da9061f04399836b00a21a4c36080491e121e944b584852b020ec402682f7081a0bac0c7812b256901363e086930f4a25ac08495770e66520c0248f092b02014403b827305aa0b7c1758073015e0c54026925880ef1f0434987a5290601441d8873306d60bda026c355224e05b48df40498f821a4c360847b290601441d8873306d61cf4af48773013e0d2c0a687e70f4a25ac1b9838d051218e41ed85a50be613c4242878107d201242e8816304f6054cab3824f04fa1a2c27e831b0ea617ac02980830306227c191853124350126a4187c10e660dac02886932bd21b043b9809f06960fa41d8814d0fce1e94242896b0be613c41ed863905120e341df873d0d4a1c6c3bf86050c3601dc0858135009202f406881090bd60dc418d802b04fa022c02681390fba264c41387f9023232c443f8cd8823304646f28e590ef2292a09cce7102323372068c57d059206d42f480d10272337470e8ec50142200427183f082731fec3ee8991132a249444189370ab212ac27181a519b103467318eb11c1a1f744618330817b15f41a7897d273221d445e94a10fba02f406881b30232069414b8559066212ac70740d18ffa2e3c66d80d1198102f63fe8e6517da0344737404987620dac0a683bf0e3602f40848049069e25f49cc88750fba3abc6678e1901420692024ce17199a3b0c0248eac817b0ec438d85eb06e2037c18d827d00d2022c02680bd14f6385c74f8ec11cda0b4c0b740bd869e0b1c4c28c1b1796272c5c28c09104e028416184ed017904d61d8836b029a0efc38d8139026a330c75a8eb31cce30940d987fd01760b441a683a72a0904e609c834d02be1f746158e151d7e3af41d38331118a06d4344415f931e26442c088c506622f243428e12827339ac6448de30092398209ac3b106d605341df871b021217ac06f831b04fa01a4045813517ca0b1c734413582320d344f18b831992331c16989348217042c6a98d1b18a6046409a410b82661f744c789950b02220c1a78d5f1a3e316c0858d4f02321c2a099cd611ad235446b38ba70afa1ff4068c4e30de901dea4187c10e6601441d8836b0d261b043b9809f069605343f3896b0f4a186c302864d2bd20fa424285f309e20f6c31c8289077e1cf4352871b0efe01dc068813502661f746b08ad91ad2)) (q (ReplayFast.packedGroup 6 0x487c333922488a749f4333928288a316d47b14225881a0f6411281f6889731d421fd4cf1ec510f61a0814884b31a8412c8805106a052221ad42728621f8c34c81e503c60c7c142880d17721c02186d4cf13010ac618682f28317019c158818a88670dcc2b840758ad212ec1d985172a1a006c03a419987aa0d0c0cc9642885307fc14684af12760eb4449854111f6146c2d292fa884b036c2864421895e135a1cfc7d7073d107617a88d68833169428c44178cd24baa208d2eb0cd24b1a203c51d0069101616681c12c89100e83f88e68803064c17840438a9a010a17ec2fd04810b7e10d838905bd0ffe25c829507590ff618994df05e206dc1eb81350f321f2c2d6839085cf0d0417382f28087002c0968042867f04b4306419b960a54320afc31329be06dc0af833f03360ebc17843f181ae52ca1f7c0d70a1d0fb6331879b078d0136acf804d05250fa6224916887cf4c8c1f2c66927710f8e334941481cf186c07343e1a1de19a486443db825a49021e9d47703c90f46224946f1bdd0f3e1488386879b0d040119641218642e48798027003e0bcc874909d06e60e3c3ac90e08463019c11843c9894a310a0a0c1ad02810f1e3b08cf70ed10f16012814087770eecafd43c389ea570a1e0c84d0b9214621dfc3dd0fe908862618220876f0ebc2654257898a095a03ac64d00e90ed62cb85910a2d0ec634d847508ee130c05e43a78e6e0e9c39943a989fa25ca1d3c3b50fa105c633b81710c510e9627c8450832b065441b41b182a622544264195833e0e0c1c4819503610e8e1b5948a8743535402494c6873f0a341af432380de0e7a15cc32b064508ae1bd91b104564d0a03ec695091e122c03e82b8827f286c09f8142873f15a4024439d83224a9a1cdc3b510690e6634886c503820f7c1f18350872b153466a438da8f21aaa1a7d3df0cda4cc2103c66921dd051e2108147069e081c9b3437f8cca494a1b6cd2121ad0d6e8cd800b2139093e06b80db240506f610e92f083474ab4334928882d71a6c8c640758c96186c22d843c80df01bc03a84c90ce6542499f85c90a26068a03ac35b099219cc34d80750c9a05ac127838d08e905ae326835b099219cc34d84ff0df6244c28b85690af101d603a8518817b17240de40758b92170c1ca406f80de0094955406f899219cc01080752a2a0dfc1b6848b23ce45b49e280bd004e10f49b2801b087e43b422d8009016608142ce806f063e0cac3b393ca817b01d41b684c9091602f403e933e817b008403a837f06da479c264951522da01549e2847b0ac2009c9e5936500360cac8768fc7001202cc1028893106620ec01e8081025a05ac05e924e8267123c099437f86fe1a6c264933f08ea17242e1848b072b054c2ad851686ff1324339869b2a124cfc23a88950b9204ce245815280eb01d4264869b08ea0d6c26486730d360e5421e84f9267e1724099884d06fe1bda1cac35b099219cc34d85690ac6156c99f807d071b13ec2ca4075899201d499f437f8af21fcc37d840d29f101d61b685f306b619cc2e9861f00e90db6264869b08e90d7e195835f29510da61958fd106bf53cc3a541838656060a1aec66b0cda4cb21adc6730c650d669e783558cce4f6a1a9c353002200248644353a2ae0034848434f83fa051a1a6c0d310390846107821102990d2e18a82f086631ae4a30432f8cca4bb210ec66725d5073e336940c81db0d848ad82d707be03b40e7821c865b0e240a6432383220a2c1e043218cca45c218dcc73124d0c0e2a5898085ff4ab433392b285fb0a7c15581730c7208fa17dc3ff19ad0be614e82f7870605320ccc1990ec50bae3e3960085cf0a9c28996370a7e0bfc3c5814485bf0e0c16ec88702990b66030881c84b309641da935085ab036c91c42d389723e7c43642d180160b2606b854b0a4652ba163c4b109ad0b162a595728587150448f42c18b4a25a215fc1450f3e1784b1982fe819713f406542b58926579a05cc5b12bce1344b1582af2aee572405c80ae8567017c145850a852f0e24a31814c851312e489d427da6a20bbc199814c84e70bcc3d482f1076a0d7c0a64271866a0bba12bc4cf02a5095634a866284a74cb4335932882a30dec0a8425192f21e3211ac06300b24522110c4cd02a5083602e952683e7003c40b41eb88c6509c43941e1801a42e20efc2a50299027e0ef809f23a5077eabf828b05224da20dec5c302a506e6339841e836f1cd439c85992a2106d616a82d9011d047e08f948703cd06ce02c8424835717c401a41a58a6a4d12085c10b05dd068e264896682f301740bc41a18ce21c420cdc3611139063e03095a0831b01841db4185868206aa0c1c0d9210105fe06d832082f7037429e416f81ba1eba0afc40b0fe1037e1668234817f037c05f415b8c320f4a0a7c05f293904e618d81bc826b0ebc36541338b2e17e2095c5f51661049e34e87b282330fb40d14111851612c40f186b32a39010e22482050086514a085c017003a145c2b38ef0820307ac0f140f78cda4bb2068d43101a210b2075c0632375039e2c9815281a3509c8ca811f00760792060c2b705b2554415d40bf802632d205ec58f020102ee28188e0813f027c8f540b7a4aa0a34921409f851a4772046c0670bf9022e173960a810f19bca0c4085a93e4d3a041c24901d501de33492a280e7) (q (ReplayFast.packedGroup 6 0x15ee76594b5053e0c7c240c149272505ee33493ec82b7024c0ad81cf02f60c76336917082f74c040bd8669279d09be33793da82f712040bd415b88f2024c0ad80dd04de45ac8b4911f103e23f4279881922e509be27f809304de0c72263c66927a50f2e01a851d02dd09be06e815b103e23f41f284f3098e0f2c33793d3270607fc13743cb835606e41c79380863b4ea40b7851d006a1252150c66927f909d64aa8315245a1f0433b81b684df326c125c31f0291091e349838f04c20a8411d415b80ca01747394093848a024a080c449040a0402049c09302b64c92037c63300de140c13a826e8127024c20b41fb97c212e4125828d00be2f842b895990566203c76594a3048e0f2c4a381fb28e258c418e94b08adf4b940b592ee82b7056c2b792c68173007405c45798cd24e2a2b8c05f051620fa2b7c15b082d0f3e02f83ce82b7141c0ad456d89ba4d2a2abd28f0cce4a422a1d1cb0cce471a29fd4ab2651134e269933689db471c33291c889d74c540b5931a889f015c02e911a82b7024c992815b09d6005404984ed0d3e432400e92890a7e4c9ca97844e8a7f15342a288e9122a10bc252963b0aad14e648a88e90a962092275c15b004213aa287c28d08660e1a0adc0932386056c049932510b6024c989869f0a72113c1c6850e8a730a2c02e80930efe12e4018843507a24a24285c0172191056e04991c301264c94049815b0a164c840b580932656006c3ce94db062a14a2285c15b00ba558c14f44ed90b64c4a227d32b11fe4cba0adc85b0a1500c614580dd09721514474884319022ffc217842b014a029c2a1803109da113c476939902b61b5c1c689468a534c9c333932c8a17024c98944eb81264c82269c66726790a7e44988a70d1d024e14f80930b9e0b3c2804093812611e224cc0d5249d10d614585450972210c10643ff80c616aa1b6c66d255d0ae600a90a681270a7c2858092834319a495640c780260aaa049c4990126031c292854d002a06840f5c00d040d068606e84eb0931031e049801d002a07840f58093853e126404980c70d3e068429494790ade0ae48f4893b11fe47aa15cc82128f22114145820d08c603a42529515279d06862a68539057207fc8f440c78a9a1a7c8ee937d03fe14e41ff93850b7a4e02049c1a10932077434f84350ada0034049853f0a1e51e40638017255a39ec8d140c7828e0db484e409385960a7c24c842703ba518c2b892ad005207fc4ba91a31a42053444780c71146134c249822d012515de1c582f28ae3005c103453f89464ad221ac4350a7e47722b7c821108a018c8f781910516029c07484a52a2a4f72294c54d0d3e249a275c69f0a51134e95784cb2345128e00b90f6886b003494f801721c106860d082ab002607ae06e829f09321a7c29296290a1e14f40f581dd002a13aa0f5c2b50869068614f84990d3e128c2b785710026134c27f854d01ba077434f805d192e31d4252951508ea068404f81eb27a115c62a6869f094649648cd924324a20a2c0ff83ad07fe129492a9515034211d22b7c2ab002615b627f853f81ba077464088930a4a0a2c1598463028e005c95644d38026153406e84d3124d14a6b14892689a758a463991e089470374287947909a6128c195919b291a490a269c50f01ba004cb148c730a51128e2518c5d002e480a251d62918e6466214fc29f0a4d073e33481ce853f128c29f84d300ae0044ab18893053d0bb633693dc855719a4928429f8cd20e3c31a8285053e0aac0f3831f05da064c2b0c66f27a510d6af384d1034103860ee80e124e610d493845598cd249222a2c8a711260a3421994228a7f149c122847909321a7c008805701ba207c2879563114e14f4334937d0492210447f93d08a7b19a49ea45398a1e51e47e84535a15a123c93844d390b6134a295c66f279114a633491de8a4f19a48b743d3894a0f4a292c66926f9145633793828a27154c0c144358ce210d2287c54b124d14362a585c48a17534c280423d818208f2284c66d21e1140e33b86328933216c24c45018cd219b49e744ff8cd247a227cc05d1cfd126624d8499001a13c600d820689df19bc87a4499893605ac25181dd0932006c275c14709ca13a633493d089cb018cab1889317f91266272849b09461a7c24c95eb0926269a24cc16b01ba4e048ee849926f9139e33791ec89cb126c01084d289c7438c8ef848f273d138600d849a89bf00448b744d78cda47e2269c4a301ba19a48b7937d23d2131e00884c6899f015c031805d2239132e14580e889930c7c7e344c784922f82262c1ff056513064538bfd0392517225fcbe103920aca25ec66d275d128e1228478893b19bca08449980ba3b2a23cc66927890c8ead783230ac6156c099426f8b9e1a7c13787bd059e11dc325849884eb173c24e869f08f2589c21c84c704e912762ad8c92893719a49d644998fee10241ee8808892b19bc9d9448f83fa526ca9443238fc256bc2e7869f0976158c19143a18cd247da191c3a10bf61ea419187a28573036415c4487855e57220c6c2950319121647d92fa89074b9433992ee88e314cc01a446f80d625bc1a5846f075e576217ec2df05fa0bc2237c06b12de1c143e488e280e725bc039870488db016c8a344698a2e01cc28c445f80b6019c8a240738a8201ca22dc54f094111663b5874688af) (ReplayFast.packedGroup 6 0x5ee01e808d0982001c99584110d32019c00380dd0a1a558c7b1932f1126229c25286710fc61efc0bd41a982b610420bdc433046103ae259815d0821038625991c2811b001c990403d800e4c92018c12d0079001e24e84d7006202340038013001a136407082b902de02340188093002a43ac87a842902f643cc47f90f681c30714057c01521c1001e26b849d0cd2023428980930062023420880d90a1e03ac9dc844b094a001c0d4881d1126203c2d5810909ea00ac0fe843103ca3f44142831f01c20bcc09682fb007a02c405745358cce4842289c16f0ac1143e0e2937c811b19a404644f5802a43ba046c08d2789138e06a846289c30194208408d89ae19a4046800d09b343bc00a8030811b1364046841101b654ca26cc03100424eb226bc6690062007495644cb8cd244fa262c51d0a4600d49df44c18b6e104225ec02503411276018802109351206407881d284e1302238c28d095e0eb2235c4a50759118e40d850e88830194257854511d223eca1294cf08cd101e031805722c50f8e06c80d5240501263d180490f510ca633683e28587152c2a692b4806300c42084275ac4a01244b5424b895e51120ffd1350419072e40f88fd288906662598328806300c427f417b8aa622120b7c96f0e0a0d2c18a853682b3206c7e84121a356199c8d7407792de0b0c3824031806201dc0f54031833200c40b786690242201418a8560824319a4258815d26f9029e33793be806300c406c8077012604840fe8159014e126c0128819256105660bd802503950486231812101b205640ff8025217d07fe06c80a703fe009485e4159a20243f40ff80a68243036487d80252175029e02e829509665494449884311f6029c0ac888c8063066403b8031012609d402e880f284e04840fe8d2103ca0c7c12589550a29048602e812109ad09d6018807703ba087c203805d091e07f440794270ace19a41258275004a206402e81dd09c64b0c15b828b03223112203c09300ee101c22084630979092e0fe857e83330664125846b0962057433481c525bd11ae06a80d90cd24984012920a878b42a401290a0849701740cc8031024201dc0ee821f006211ac1e2805d0cd207f44079427103a206414f81e504964e2a1e2c05d091e07f42b3866927f214d401292c3032204b454e81ad078911ae0cc8077088212f403b84638cd2206487e4441896652d427c815d063e05242354199812601dc22080d50331110602e880f09ae509c0fe8d2103ca0c7c3348480880f101c334881927d9101e02e881d0af90f2e2b484bb1116145c32b84d92a1107ee33792b2824312c42254077838a01da046c093277101de2708031080e01dc00181210962023400b8567084e024c0ee929f032207ec4838553065656120fdc2bd056e027c636412180ee000c0188093002e4de414593b92552118c0c88435111e4ef445184cb277611c49df812111fe4f02090c5530656048203bc03103f612c40ae80170796036403b43cb8962017422541fb81264de400b81fb01b2072a0fdc66903f64aec24e83ca880f13840188093080e004c9268559011b023414f85a511d2334c28d44078062138402e8407096205742208558880f1384049819901aa19a400b84072576500c24ec51311fe501a220c0d50895057602e815c87434eb4165c667276509d602e881d0cd20a7c9c5415d851609d42b8838702ba3d8a150c4b302f10a3e8c28fd082b712bc2628544806313fc0e2803102b6004c9bd924f10be14aa0e6d3f50cce4fda018c15b012600c424e408d89620a2c04641cb8cd24aea0e3c20d226a30da07ec1cd039603f20ccc66924c900c60e28030811b023497d81c711ea509c6904031802600c425885b70742519c074938124864e1433887e3072a4a7c1a18955033103a6242829e8063004c00880030efe45ac926937905960a2c01893bd0d324ee42318893111e224447489151146256c07493bb05424f0433887e328c625d40a6822d0e1e0a3caa984a5033230dc95442a1a77240ac3bf873d0a9653a45ff82a10a22111422084b7277e16a422c4031800219a401844d78cd2441225ec669222112760ad84bd093913563349112898b23eca2244bd8cd220649d6449d82de13a41d0c4f311ea509c0e5952482df024c1f2415b82de056c1d042a1862a25543e081b6808b2034abe831f03ce0a143c0870109ea011426a861d1549056e0ad809302de0a8425891f3097a035413a937b071e19a4935834b093912f640e8669053e07149ce427585160a7c42188fb014e0564233416f84ea024c2c0866902de135a13ac15b012609d2203c05d192e123c7659105002e4aea1e5d397098a500a13ac66904ea0e3c337866d053650140d59400853703742db8d2884eb017406e866918e623ac640857b053e4e4c9cf875b060615042a693a125460d0c406415b82b60f2c1d0415b8796073c049815b07960a6c45b82a126f6101c06a852b035606e413a837324d649b40ff8004880f0b6414f416f8cde05bc20391fa879713fc1e584bd038a024c2c280dd00ba207c47e84f30cd219b440c94148b0b0174ab188930cda4e5473d94008797024c0ad85850cd20f2c2b0458580ba558c44988b726f20a2c23193b88af7037440f88fd2ac613cc2bd4583a2fe199c8be45818cd247d22bfd4ed029115f62bd86692805))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec2c28231022e3da42cb411780ea006c0fd835b004a08c42ce8027103216842ca828b022d162e33390ee846301d400d81fb0bc600942ce835b004e165411885a10b5211be0c885bb231d045e08b85a88543199c9f04231804e07ec00d81c500ea16542cb809f00ea00942ce835b000216a40c8829f1086162c051802f21e507ee4a681fb046201d400d81fb004e0d1c012881907ae078421b85630516045c20841fb929a009c00d8075068e0f5c01281fb0976169420882a1001a07842f290f285434a242f2932a83f701d400d8027068e009420883d708ba05bc237800d03f643dc15090f288df4a2499582a1265d05be0b7846e8337146c0cd85168bcb06448c745e3a4aa002c87945e1a2de003c92845dfa2ee003c92c45dba512004c90145518aa24d9a2e9d3d50cce4f9a2e0d587152a146a2d5c66722dd07860f092888b53430c005921a8b4343e4005925a8b3b42e400592028b2f438400592428b2b435c005923a8b0b3174a6d4563a662003487c4505a386004c8cd40bf994a02fc8984437a1c2003498943d7a8ea4c0a1e5d11f001e466a1a3d09d001a470a15cd0c70cce43120ccd0f10cd643d20aed0950cce425a091d0ad0cce42ba090d1390cce44da08bc5bb0455021e1bb853e80eb009408b808700ea00b4090407588ba021c03a815d022e0ae40cc869306aa537c3e081228333021c01681988573206403ac087005a045c22e858100ea019497e82158cce46e203ac11700ea0ae4043821503ba2534084835529be0c4c18f82f107ae0d1c0cf964504ce0f2c40e80d323350f2e0ee8893013e079a1aad1ed0cce47a210ac2b9022e0774043810902f2537c18982f107ae0d1c209820b2b1101d622e867300ea045c04382150ce6107c0bc42158ce6107c10a42d99126229c80e4199822e05e6a7d835523f1045e22e80870b0a045c0aec02d0795045e2ca8585010e0ae40ee811703320094282894d05b212cc0bc855901f20574189845282f301840bc42d985b24a020ccc585022e165404382b9004a071421b894d096601840bc85ab0332156690080d524ed10de0e29281129a0b66952920f053e035416c419982ba16820bcc463253d045e2ca858500c2021c15c81dd021205e44a6850503320ae4043858502f21654349922d065610dc0308117294510de4a684370ab114164028149071e0c141a383df093d05e62ca85850572021c0e2894d02f201840cc41798572021c2c28595038a25340bc4199a70a06642b683ff244d05e6030832b033212cc2ab945b02f2486444786af244106660cc843781b2034c911419985b20a7c9c04123906a06da08bc06109660a5408b945b0b4a224c447851b0a32012442188fb1282158c21c8437024602940cc86d5016211ec38185048603076418081da8b2b20642c2c45d0b02021c01685848a6b14d490545858572021c4a68585004a16542cb92b5256e4ac40c685bb24f1165e2cb93e309660a544c692f28b2f156406980d924351566195806105b2528c449829f1fa215649c045958b2e01842ce80d305b2207c2e089450b2a23f419584b3052a16a22e0c061294616522dfd2ad0b67034c92845858b6619cc2c245b38ce6021c20f85b3042b537c18981b7042a0bc22d9c087057216cc3398025129a107c2cb80d30b3916ce16c829f0ce6107c11882fa8b57483406a927e86b353ec1ac45a98daa066435493dc8b43199493e459da4a619ac92b4597a56619ac9574595a7c219ac9ec459397c251441594591a7061626333937c810f0ae404380072386162415c8087000e4cac2c880870572104400384b302ba071401292868b230ae404384110322018406c88130f12162c16c8589000e0a7c0e2931a8b1701842598ec88b132064043c0870cee161622e80748b0319dc03a456b86e61e3a043c4e705720184043855b0b02161499785890b4a15ac99592890aae48ba2c4d32b031a4cc22b8cc592a4615c49a545858cd201849ea93d724a24f440c685570b4a15ac95645818ce615fe20f85428aaf0cac2ab456d81a6118a2abc0d32945021e2ab932f0cd2021a2abc061057209bc1cd81b9082200941ae832b01b2528c995454398b214042b644e789fe470a263c529073719bc2634117911a463c47a8117291d0d760fd85568667139c2a1426f86ba09bc99442b9804e0ae213ec333067209f41cd814c87db199c92b43cb8afe15a428b84bb0cee0f2c29783ec8aff19dc49143c78a2e518c382852f0efa233c1e3418f8522063a2adc5330e0a156c4aa8315236d0ae69b38667057200b49b5457d8cd2470a2bdc66727d115c6a9184dc8ac310cc998455983f251a22a8c66726d5151613385ad28d2538c34b82e52b250ae69818669057114de29b91ff01aa49d229bc0d301b2485a191c16b064505c60b58170852f0e0c14b42738e2a09ca0dac4150369119606d846485f3036464a41cb8c92072a0f4c69705f903b60f480ec854b0a9417c427da92a09f2037c50700dd117e032845e8a271a5c3a7450f8d460d5a26cc04711bd135e2fb8550800f070c003449d80ca16ec7b144338cde4fa2214c66d27bd0bee9c1866b26fd0ae60139366846319cc8aa41cb8bea048c28c41a9a55a43bca1a9250811b0084046417b80ca06a2046c08d000e0714989408d807a02340bd41a981ba072a046c1a90119) (ReplayFast.packedGroup 6 0x21742de932f089a10e2050c50f0b4a20dc1c1837309ba131c42c915702fa25a4917853310a1027600a91c28137087c99280930136027498992c70afa16c426885a50b861724998837b09ba131ca8a83c522ae06b44b48181245d027605c857c8137024c04c856701364c4c96384532191026e04c8455219211241028c4d013a0f4469682850136130cae48f1913f10276102844901321294050809d2b8610d41d489f888a708147ad837b2661113619582f882274c8c037d32702264c84981806f08a6005425d92c7238616e425c8017089912ee049933088a7024c2299331258e43242dc844902fe11b600e928888c310ac22490c888a715f41e390c887b700241ed444d97164a2221cc017251110d62248fa687b70164231406fa6464c84992806f26050f1634a8257026611d2037c06f078a10e486792cf269a471c00b84b9052a4a3c1ed8435263110e608983c52192005c1ffd2c72512470c21a84b9052a4c4c1edc8370a1e0dcc2d29472878b024c015821f08aa00a43dd827f264e11241028d3b02260f141e3c4b9052a0f421e2d1cf0fae4732037d3270226005403790c8866f086c0a6825f2c9101be00e801501261374263806f258e4a24a97932f030606940f4858508c24c4a0c1c3370305069618a8181034a20f21dcc449145d0d7e01c8478865f09e41a282172b1d0c8e33393c886434f1433493248073008401c42b78cce441a150d3d51f8e43da01fc16d007d09d633393b8847b0194236422b8af64f5a10ac02d0aa107d62dd837b1151060e18482ee82b3015c0ac417191263f1a0b4c11327a1059e190916e8283019c03192e682530a849e841138cd24caa07dc32f25d501d629e932e80df17ac9984055aac2150a024c525262500e6012803900ea109c2b7803902d2114c0b3811300ea05ac01381410d46143c024806f129a20dc26b81290072006c2d4827f0ace015496c80fb0ab5015697f92db2452454402a8556828300e40b4814102cf08548de4141804e05a401c845302260124037894d007201d40b5827f0ace006c2d481670282017c96b80fb25c105a601681128283059c13f814082cf4bfc97192db2452017c2ab414188ae034c96c80fb08c64b8201cc02500ea01bc01c816b23d6044c0378027129a00e403a816b02821a8c41b850f00360dcc26b85a50bc604a4298914112d2483a0a0c05d022601240378027129a00e403a816b0036178c0a0929b258a4a94907828b06f603541c3414180ea05ac024806f0072009c00d8113129a178c02e80d9103a224c0b3814126ba4e8c9cf90e5040a3f420b3d41b26ea550c9d24141813e179a037c04900ea05ac08986770ad212ec28b802d0b8617240b883c72a12222a01cc1130072013e01683548073044c013894d00ea05ac03786a3106e143c00d837309ae04a42d2889f0a620ff494c803901aa14d201cc53100ba204c27c854902ce00e4102804f12d244fa094c265047a529a037c05d02260124013894d084e01bc00d859d025205041bd83cf0a6e035400283c5040a482a0a0d21309c64a72094d2a3216e4a5c2ac816880df01d40b58027056e01740248113129a159c00d814100de04a4148822b0bce169444f82cf02eb00b41ac412981b2044c4a6859726b252d419584f927420814873406f8322036402e85a100de0a442318aa107b6437a037c0d926be4e9c19594b4809301d442d86330a06012403740f980aa017c8a2406f8b9e141cad78323087225fa024c0750b9e01bc34f816b022656bc3f0827500921cc40ec83b903b501d62f78075025203e42c093c0825303e403a81290cee4f02094c075030503e603a80f90ce605d207cc11303ea253403a93b9277a493433293bb01f24de4094916b004a4b9c00785ed255103e6089807501f20c4c2fa4175883e05d20fac075004e4d8a0c1d22d02eb4ee433293ba82d3081427c411389ce165422684bd022605a40c1817503ea11343dd928883eb0094949417582d6109c0ba835f25a213ac02e85f082eb20dc0ba850f06e607d4969435f86be19dc12a853e86bf4b4c1ff931c830705a40898595097a024c226816b26aa4d5c3dd8175252a4c7c1ff92d482d3109c2ca816b0ace113425e81130be60d7c049873d04fe03ec968805d030603640c88541103a205c28d889310e21694a54954302d20a1481184ea8be711342ca84bd012605ac9aa811325aa17b401292948bdb01742f941138b2a12f4049844d0ace05ac089932f0cee15a425d801b0b920f1c2c241138b2a05ac25e80930e7a09fc2269331022603ec1afc0252511044e0b5932a81f70cac08481dd052a1f5ca2d835f111e1504494851b0a2e16943c7837305e220dc07d82b7160e044c63b44bd889a4c0c2ca844d0bda14fa13fd4ef04fe1fba226c595097a19a428093d50d2a11322adc83702ea143c1b981f525e512f625e873d0bf216540b581090cd213a41cd93670ab60cac2df9251002652d497545f98b2a17b4280415981b205622fbd3b90beb199c9df459580ea165499145f381b20caca5145f18516179a2f7c07523c917b634a867a8bd719a49eb45e9aa9e054a230c37b08c1179e06c85e586f60e1a2cac07507c90fb634f867a84634af433392ba822f0fb49284075846201d408b894d0036227a118c11700ea006c1a941fb801643ba08bc0750036)) (q (ReplayFast.packedGroup 6 0x36c011927889ef152c29e431b8cd214f418d92ea82d3092c0b444ed80460b0a275c0dd18e513762a794fc88b7036c22d44d780ba16e42e244d18cea12f620f85008977009c24d4087810e04d2259d331089a4c8a246c05f00c24de2242c05f00ba4b72211c4b100c2108a237c44927710c6e35180dd0a960c6a229c6750aa9113e25c87ce80e701cc277444d896237ea220c5bb115110fe63988eb00ba26041259408807b00f491a40e180220382215c01122f1101e01c849a880700f499d43ed8b4a4222062c0c5011d0eee24a84d283130eec5fd81890f510bae34c86f905d61e821ebc4c524990f1e00690ea873f152c4ac4337807a4caa173c5a7117509469c786672715065e032840681c30164a3d80e082f74aa495884212569055e2da8464820f19e412a850081d715e498a40e180b234da046c1c10d8901560e98518807b00f401c86c9020e4c8201ed325007a0714364833700aa02342088caf01d603848e1918f032e064400b85da81c31614070817a81d74c8c046c6c902ae006c3648337011a4b1c02e91c2811b1b242c2803d02ae4b1cab18979106e0dcc99885b91d1a4cbc33b857080ab1b241cf403d811a1b24128805500790236989808d078e0fb499183d72385023600a83c70b0a0fb4046932301d60b9c8e040eb8b0a03ac8e1408d87da1b2412883c72646161404643eda6060156364815700aa09421ebc4b3098203a21e3c6c904a2024c98186c902ae0fb4128439f82ae009c9814251a6260c34998815726060a34128801b0b09094612892c6866f00840ab43338a9e0e7a186c02702ad0b9e0cb8410831b00e49904157a64204d69958107805e071409a830d02ae000403782e7031a1044998807128da23d42a09427020e01cc19b8209063e15cca2d8332866f01bc0ab8001026a0c34173818d08224cc4083807328da0cdc1ae846f23850cde94285532621041e083850508de176a0c6c06f02ae0c3409a82e704524cc420885bb002e0d1c1eb818d265d0b9e000846900464cc4208946d0a82146c17392890aa64cba09ac30d02ae01bc017842701364c8c2878837003216141a9896304a604d4035430d82ae0004037802f038a007400a801f061a12bc2c2928907ae01cc9988403265e518c0f4826e861b00bc037801526461a8c287883707120e0c2c28353085602f4081833682af00bc0e2806f078e10fc0ab841100ca0c3406c80d523fa01cc1ae4157884e0f1c22e843f057a01bc114827f0ace1044998807111f225dc2dd84af23864cbc69487d71d1a055c660443f878e0074998841100e223f443c9288878f109c1e3809a87a3102c1e843c7803e10fc991802f084e0f1c4b192c700ba13b221fc01f264601bc01786a30a1e20dc2d28373004657a4963843f08823a344bc881d01b24a22220d1cd0a624a4a21fd1cf0a624a5221ac5bb1a5110ae24684f6861b12bc22e843f0619108e21f875a87a3106c19a819281831a8c06043c7889e167c8a140c184da124ca9080c12b4d0496b07829280df4cac017932500de4c8c09291c3078e0f4496343c7824a470c99184af2512071499885b5111a008c47a88fd260650c4a1384112a4a10ac06e8c730066142a092d323038a4cc4311846c80df4c94017885b266201bc9448125003e0f1a037c45d084e008c03744038aa60cac201913a882b037420843c7a38612e45c585b9258d00f601e9308871b1a8c2048415057656b2186c24b18ea12bc8e241c7871a03a4475830c824b109c22e806e813b25543828125030100be9959313013a00bc0e383c7095e104422092892606470c1488759041a0dcc3c482f311ca0d04144932e87ff121444943c7805e027420884410899071e017809d0822110400f930282b71464ade851a805f0274991815b038e00bc00a801907fe4c0a017d289084e026ca6e90c9003e470c25c802f29621e2442188e5128a44ec21786d7265e15043ea9636838f4a2421381c70846470a0e3c4b91d164b1a0adc0172192007401191c3078e4c0a04ed32b264a056c04e9313251200548e181c7258d0fe66538c4282b74c9498983f9004610440ad9302877310447ab932e8327064c177424b897231d204ed32b262602741258067264a4a242a694430b6e4b1a125c09d095e4c948648411049605ec47a9431284e10ac0198bfd089902761fc9323264a4a24963854d07724c0c0498435013a4cc21dcd325003e0ee2226c023260510d6049890b26610ee686491c3251212e402f83b88847007c04d43f9884e008c04d43c7878e4c9a1e8c5b707290f1625792fb11ea509c211919305b90ee61dc87ce838f12e414881c6877312e4148802f186e44d405243a989720a446fc425784ae4182183c00907710b7614681e684a358e403185e4843f154c1cf41f381b20fe20a8c4b902a104de1bd813683df015c0f9417d801e0b22081c1ad0a5e0c1c081411386ea0b72050c1330761026e990811326464c0c04d869b0b7a0284993932f0126199c99693310696255418a8373036e4b1c3d680dd0b7214e412840a1a64e05f42de932f0a9614fc34d857d245e0ad406b9573017e455c050881f00b24c4a0bec5bd265e152c29f869b245e035c0509313071a55ca050c093266220dc42c92c706e6455c2dc8968813b07bc645409ba64e4c0c04d9325013a4b1c0509313053e) (q (ReplayFast.packedGroup 6 0xea62da83ee873f018c1c9c059228d0dae02b92dc864715040d342f790a65162153c38905ed03fe15380fe81131c5cac58653011256fa147c28f08b50c3633393d6854f555c2a340a9854e545405495da8607199c9d640f981f20be602f8059223d0b5633593ce854f136415342bd8382075a153d5152bb65784167429d91fe4f1a14cc32327890a26338963e85030b0c288427f8cce443213ec6672231084e10992f884b3199c881424780ce01648c0423b83ca078c18f828507d50896a0786672825084e33392f684134fc433393ec832f065c22f92e683ff16d4a2641f386e63fc205cc015017107be1ba83508397076418083610816104c1c941a580c607ca0afc09d03490516109815e81f303e40a2418f89be4c9a0adc03902b5021619480848063002c0184171826a100a0b4c0d503dd03e602e80f8820f194c0e540e98386041a072c01f00dd01168e18169264a063c02293210a52039407481ff066e255418f81712646462c00d843b0a8654541a94171803605c410492c682e34b449a690d100ba558c0b8420981ba52d20ffc33712aa0c7c208932b038f516c35984f281d30394294833710be4c4a072c673083e14fa030d4e7122e0fba022c169264a063c0e3804509620ee2022c169038e039409a85290fc601142d2896b0a7d01163f186710d320184258845d084e119c66a88f50a82509c02240e581d21054258845d01ca4cba074c1ff266212c42da80e9262507fe3c5813481cb32bc07241e1922a256c1cf41c7884e01bc04d41bb922a23a43e1842e835f1334149416980724c840d78169262614fc09a86990a520e3c12387c10f4a1fac20041af826a06bc0b4878b262506be0378039013612c422e932f2662104425985bb264e23d466a94310aa610e4230418f80de4c0a0b4c06f00724c8401c809b2606021e25881c680df01bc0838087031a4c92043c107010d01be083818f2386141c0d7806f02d106beb20878b02d207842a693312626017c2de84452645063e08391c3020e4cbc08381bb031e1044aaa9322831f141c08381e1020e06ec208805d03fe32bc0c7854f284224442a4934306e61a9c01381ae83ff59040c741e180464a220ddc453031d06be9649315078e4d020c7c107061905a60139320820f041c27f4145899e46ca083c4d1020e008c0d04107820e063c0a28541037607841a082f306e60b4c00c8169001a43ca0b4c10703c2063c0dd81450a8206bc0b48410835f0d041798951003219e41538227048a0ac41c8836b0449063e10481bb03c2041c20881af0a82154c28d85a527c606440c793c0835f07841048411037607fc0d793bd27ca08362dd8cd482d303640b441af83c206ec20881ff27c607840dd8209082207fc08393bd09622604ac181ae82d3017c0b441ff89720a440ff859a841306ec0f081070412154c97993e30aa60a6445f420980be091410492ef01b24f941bd80e122e60064879800d0cda4f641409514841312e4148859b11ca1e2410692f307524bd20a2c34105e6146c0a296368377041c0dd823b00320d040f084110412017406c854104b209f49cb90e5001a108a13ec437049509662b2854106820bcc00c8951087a0efc0c2893d18ba05a20ddc1070476254433c8341048a0ac41b581bb05e600641538225072108ee083803905aa0af414481e10ace10449c2819100ba08ec13f82590a82145c28d85a5053a00349f5827d096218bc66083730f060bc4af68cbe853b09fc0c880d9081e14c447e837305e257b414e844d281212e46608783197d0a76a05928b283509660c881090072096400693eb04fa12c42dd8cb903e232ea13ec0192211096606c843e84771a840a48805071e535c13e829d0476098412c93e327821cc423442d585124e14083850f106e16941b992f30a620a6600684848513078408380390aa60a2422e84b113020af44739485035e09fc2a981090072159c208819105f2330465c831f0e8207c41778cbd0a321cbc1d141af80720af42a98109292a170420881af03220be46608cb9063e1d041778f0919790a2633683e503c2041c122855300720b54280828925de4e04287883712c616941b9829922e50a2614487d711ca1494494850f106e16942b542d5a7be4bd49c393e512c6017406c842b04950a969fd866727f10786203810788f213fc08384bb054a008c16a81e10f16123401183e509621f3c0d042d5854a008c08384bb089e07861e6830305aa00640f042d5896200042a682d50032158a1e6c00d00320f32227c0230822017414d93bd089e4aa21e3c37b09b90a96152800d000612ec08383030962121426080e4860700641e342a58976041c1528302888b12c416a4303a5961044275805d0a1a23f49e0844d27d505ee0bd92b6854b0a940e2802305860c0c954829b08210c0e06d83030eb64f02181c48d10e621aca18895f01b61b243bf94af02ee0c0c5ff94e90bba40bc25b84ab0cda4eec262844527710a96152848d09da13e40b442a5871e2c8c20882c3063601740b4c75b04964ef2083c47909fe041c0b441bb868219e477f86a305620bbc179836b054a06ec0fb4485803243da0b4c169001a0064103416989a205a21f4c3e922dd116606e80d724350c6e06e80db24f105a625d831b090a116427b816888b3037420b4445888a116445d44f981ba) (ReplayFast.packedGroup 6 0xe8200bc03b002e53dc1c78149100a0c4c18280a306b1005e04a803b002e253401f8015005a100c8f693e922ea495c04080d5086a4efa01fc0950076253401f925124ae0c4c2d6837e807f032402b8017129a227c06a803f02d2203c4298871286201fc2a08981012e5094220837305e23ec4b15831323d9032600b9175062616b40b340958076071404a40a3aa4651a424f837501d902564a683b90076025400a8017129a035406480a3010209d2064c71b08ba066c2a080c90eb60d52064cc9f041a0f2a04ac017129a227c01d8095014600fc92681950cd651a4929403f807e020423790ea814745ac0ca866b28d245c204ac1c5047a117444f871b0072066c2a083b90e3603544098c750eb628bc2a484af012a025c220835506e658ac0944097a1f20c1c9eb409587d24242040c8370a1e0dcc160403b807601060168590807700b401d92f1043a00ee01d8081129a005c016917524ae010414f801523d9023e0a681c113d5020601d894d0772005c2d5802d0082005414f835480db199c2f0403b80764b7401d803926ee00ec00b894d00d900fe02b80d502d200fc517406d913e457c1b5924321c24df406a8169060e00fe429854100fd00ee01c803b25ca00ec01f8017228e430c02c821d25e2537c18f808f25de23fc04a92ea807700ec00b894d007245a4874924b0082224c9d68fc7063e537c165403b807600fc00b894d113e0204036925729be0c4c18f879d24aa23fc928809587fa112410283230a3501b603180d5103a205c4498853012a01fc2a0830700da4f4a04ac01722ea45bc26494de8103018c00b894d113e43d485380d500d900ee01d894d077100ee01f858b00c6005c4a6889f01aa10bc231881711d6214c2d5816d00fe1504216830700764f4203fc16d01aa145c28d851d0b4a03d420e89688077112416a863108924f5481c90350886111c40b8853102620e440e8893048a4ee422584ad012a04c401d803703ca078c03f8081064e0a1c126847f11b90256078872901dd023e14694df06260c7c17882dd06e650da036c81d114e224c2d78313063e0bc40f2837303f2540c12181d4807f005c4a6803912860bd401f937725ba227c8af836b248643840b4804101aa05b4429889301de03d428e85190a2e16942a08969145e524c01d94ec807f00fc01681bc807f00fc4a6802d01aa045a01fc02d037a250c17a802d129a045c00b802d00c6253444f881710a6023c01f894300da0c2c0c3408fa2ea4fa4a2c837b0a3a10644b4406d92860c2c00b894d113e018c016881710a6199c8b7816d28b2147439087250a32145cab38379074630fa01fc017129a250c17a806d22be0dac96e924321c200fc94f406d92860bd400b894d007201b411a808ba2d24b9495390e9007e492a036c017005a01b4043c06300b231aa036c94d010e0f8c036408782ea005c4a6889f101e118c4189195010e486c861927925de37c419f863127a9021e00b894d113e118c4a182f5005a0bfc4a6889f010e18c41a685d304560cac1bd82b0810f4954879803f22e501b690d80d324f10156069921c802f25340ee801701163fb441b82652c922dec1828389037e0dd40da82ba802f00b44a680a300da3fb400b8265061607140478055033607c406480950aba15942f4406d814600b44a6806d0452025c1a294ad04320c2c215809f025501b60518087005a00e44a68097068a07e40839377270a4a7c9c1806d26f9041ea56830b068a086410b814d005a18c44ba819b0406041c19740a383a63ddc0e994f7129a025c1a28279033e028c04f814d05c6023a051c03903ba028c01440b18ab2034c06c92188147025c1a2819f03f209e4043894d03a653dc062808f071602c4179831f03ca224c419924321c200c494f409f867615da04bc087005a0bea045c02d0b22021e0438039015205d2043c09f002a00b401c894d03ba05040458175068a52b413c81f9042e0864185814d00aa04ac349922d07161c5433e82f30b961b243f5831f06760f7c11c87a5112e0d4419880970162021c8f1828b291a224c42180a3073a120a043c2f30676159c0a0823b1126210c1aa828b010e028c9738191046104ae00b81f08117027c016894d2c8e08a4095819b02ea15742b294ad04f218c413d830b0856015410180970cc2022cac9412bac8e53dc4ba842a813f074ca7b8223028200e4113802d129a07740ba8345295a09e4349922d033e538c17282d7018a4c5c361847b092e10dc2d2812b07ee1e4c1798351063e19f404f81e70452224c47d944d084f4aa4926912f21d50d3692890a7240654bc92c4107820e588a158c0d3069a540c44994f480ab58d402a41f182b600e40f8819a82b71464582815a847300e411c4203833600e420582b103e20cf4213855d04050ac62058519160a163c158815a886f593428d422392860c1401681dd081a088c1a2835885630cf421382038efa0ac20e9c02d129a07744a1830b02ea0d1413c94e305c6074c28c85170c361754b1a820283a7066c0e98b970407553c04b40c5829a080c062442f81aa58a2215c14d040627aa213c671067a1fb4ada440f80724ed4925822901a64a9a201d175001e495a200d169001e492a1f5d24f001e45b21e6cca322bd0f1e92e800f22f50a7614e93ca877f253408b43b98cce49421b5c36b22bd)))) (q (q (ReplayFast.packedGroup 6 0x3b434982810b4a1c5402540a3849e10042018ca10bc2177c161832b225a14e44ae408da55645b49e4829d249e4f149d5832b01a6592c3b5855315a9022e2c8801b0192253444f85bd02d6116404582f3063e0e7c40e881f1126245c05d8fc7054249449e982c92759022e00d808b019205d42de894d00861164349809f00fe0704a7b814d0e1e1b0c046889f02d609543cc80a30b621bcc06582e903f20acc07c919a81471e544608350811b0534387808c811f4dec05880a28117006c0b5801702ea16f42ba804308aa253429d81dd29ee03140478107011503162de869308160e2c38a877726660bcc2e685c70b4604cc0a982210e1a0e62047c2f129d60bca045c6930eee4ccc0a681c10b461c3c36193170f8a1e643ca81330442095c983862c8037006c2c8408981da027c025d4f7011d006e0218175009603b404494ad0616023c04f80f507160d1410b81f90d2609cc17985a5063e005400d808a8113012c062894d008605d404480ed29ee023c04f824f028201b409740898096031400b894d07d6010c0ba811101da1a4ca7b808f081a0e2c04f871505e20bcc04482db063e20d409487c5051a17443268717262e090c31b411181da1a4c0c4812b07160cf43f387ab0f4a1f142e8864b0c361df43b240c582ea03b40218693129a06e407a80c5295a0d1413c830b03f2023c743838b013e1fac3d585a518f6022e00b81e51126245404581e5112623ec9db87ff25f503160ba8043037203d40a080ed129a005c29d869329ee023c1c5809f0fd61c5417985750f4a0c7c1ef87c5046e18741a886bb03ae07e414c824f03ca55c44498891080207842ef408b929a048408b404b8b2205040888175029252b4182830b04f20d140258043129a0774a71840d05ca031498b847b011605e40ae41118222005c9bd41118096050400b894d05460442080c10124a903ee00b894d278e03ec92741498b2205240cb894d113e012c04541498096065c4a6889f0223005c4a68149022e0354974408b811604ba025c591009605d41a281f9295a0c141858279008625340ee94e3081a1c3c98b847b02220504062816725ce057406e82b323c9059e0bc816706e63d6c1aa41798b520d6c356896082bb2294875411182ea010c13c834503ba52b4a71870f262e11ec20681f9060a0c2c0dc8017129a03149db8017039a04448f3407f860a09c2025c0c9008605d44a681dd00960f5c973810706020bd413a807e80972534021817502ba03240cb81b9113e1a4c0bc809f29ee041c0a681c10e1e075c361808d03f20b5c02583510f2a059e179831f02cd05e6127881f122e045c2e981210b6e0ae410982d10701059e045957082bb19c43f18975020e070414481d722b60baa045c0d7011505262318224825703b404781c1070a0c2c3e383bc820f0c1437482ee81eb03b4a7b8975011d033eae78796812b148c01d4089a722498c9ff92b9048e15b2021c0430112025418985ad04ba03b40ed82630b1a053409583892a2e1dea04ac0890626010c2d681dd012902260218359019e1a5c133825d01da076c1859593011e02241c482ad093d033e1ac804303ba151205dc15d214d010e0168042812b0254a7840a98152576c1a282790d2a008405d40a382aa0f349bb836b058652ba021c591005a0efc07a81490086008400d810701ae028caed834504f21a5405dc0bb019d028e0cc80a302f1052607a81490085057687a90e90ea243da0a4c0a906b1010e016804281f3035c8f7909d23c603e4a7382c480870efc0838043002a035c4a683550b2601b6036840280870efc4a6889f020e03d4021814900420be20a4c0d7103a05ac16c81288263118c9f2412f88c604a2091d3b523c6550c953412181ae0fbc14093b2810f42a400491328087010c0ee81ca8087041c0438042820343cc9f093b105a24f8a021c94d113e010c0978131051a04841aa81230166492c08092508263253492a412f929a007492a85350246036c1ed91308087253444f80d70b260d5406b894d113e0074094846300b2160c848913d008645ba045c0dd08ad021e1df810701ae03d44a6812f0b26021c2de869b05ea207c1aa85d3003a0b14045412f801e002c0ae412b8ca216643e8961a820f00b406440fb87e64ba207ac041005a17dc07d80f501920efc08380d70256041c005801b21e9041e083822b0a46035c0c54107861a002c1d486671222228c47b81ff08f6041c8a692ea825700842c991ec81eb032407d85f7077e019c03480d701ea4ecc825904727d216d409585210a3e04c4228881f1026119419284ad094e23f4959854b125e07fc9f38903025e12241b99534826316d400590f5129a0d641a294ad04f207e41858e8706aa12c41ff8d208257035c03394b9031612c400591ed002a43d207ac3030a46035c07a800b061a148c06b8067075252e43338911096223dc0ff847b020f0d648f4942d21dd03ee00b80c901f62534457916b249a4efc00780d7103e245c96583ee81f7253408b8067129a035c07d840327d245d4409854903ea4bc207dc94d01ae148c03680f58cce062c9eb40ed860a5702064c0170531028e0058592812f199c3329114812b076c2c6836f060102062df846280ff499c8c3803b85ee05a200bc017007601fc97883130b5a03ea03fc21d002f00e400b803f805a) (ReplayFast.packedGroup 6 0xc292848704da45bc0c7805b0a1a4baa03cc6730116005c992809500f20714001931280f3005c9918673069219c403a854b008a150c99885b500aa4c4c243962b082209b41b980dd00ca455c4c59165064a244403c943e812b022c00b86730cea0252045c08b0cea023e0168490811719d426380170aa1022623b95df08e9020e5be8476810319a49b7407faa42124ca8a95a70182030c0554061824e018203dc1270d3a518c14b823f04820bc4156817280c70f0429681b080c3121cb1582690659015602a806100f6018c07e84fe80f7000c02a8061002a0084031801701fa0d1a031c669002e131c8f4885f00c612fa030c00306be0156001801700420112019c033240a035493d403381b20152002c34b062a01ac29981048007000c0088017000a011200dc45909324ba2002c0050cd2005c97584c701aa217c9284011802e139a002c0fd097d000e0028003093600cc00d847900c2004400a801d000e0b0c03d828d00fe02040fe83ad094a54541b683330851020685c833321f101fe17690f72a2a07f4235407ba7c64ac419490f3065654540fe83d280230074003807b00224ad495b92b1002a02c2008c00700f6004402c80db0902020203dd17722f245cc199913c80c3018415a850080c30074030406381ae4942030c5b10b4a11e400b866922de016400884650345006e01985bd08f2007404c801700c20054274828d040e07f40068bfd09ca224c44788e91066215442e891512821b4c0d1800d03fa19b43378069000e036c2a683ad094a12d425495151816006c4ab8511085240f422382e680c3005433484e9051a45bc0d9808301b602a2019c3e508f2007400a801703d6068c0338157000e17aa001c005002e07740308003012a005c9929321265e152c9918033266231649948063013e1044596847b098e0f44116915280c7005c9929321265e4a24031832b01b6152c00b80d1121e33449634033802e4c8c033846d0b6a005c147817702fe00cc031c0152191000e03080050116005c8ab8059264a4c84997854b2646000c62c932900f6016400b8373082203742db8b2d2842018c192407b80f6455c992922f02fa06ac9964003802e4c8c8ab8059264a4c84997854b266216d403f80170112016400184a100c6052a03fc5c5258d01ee1a5852880c701eca684061802e0014113807f0b7a005c113807f26424c8c00e8017264a4a2400a801700c2005c86485b502fe1124993406191fe4cc2018c5b70a19006e096811f063e0bbc018811d05ea03cc0778521023100160468061002e023c003801b00da027400a85850146029c06280170b0a001c113806301760dec33680c9016e4954853838703fa0012064c37b00c6035421784632a0625ec9ec8243059e0fb410040c5802a001c97a90c325de07f41468bfd111e03dc4a083c92a29029e979925927c6018c27140a38b62579c15a884b0b92170c117852d0a2e039c1d3409d80da028c047406d8a660c540c0809d002a01b2051c0070bd6005c05f841706f6029c1cf95030392028a00dc08f093605bc0478141003502ee00b858524b60354098401b802a007400d40b18106087c054c1fd2171029e06a82aa814755c418f949301c2149a00dc017069a006c10394e10345006e87b93d500364ad2047c01703ba4c84047809588ba026a047c017265e4c8c0b78067245e005486494e108d9018604680610a660c540c08015045201b61b8873680c30184045801500d902069f292ef22e64ac412481a480db089c03685bd045202040318c4b25ca4bbc90d927917fa224c4198c3925d5020611480170b0a19a404084e8811b005c263408b802e11740ee809a80c3089c00b8061000e4c8447f802e80c300540458061044e005c114818300da01fc0af808d18ba2ff44498833011e019c9d492a921d6493461c93b8811f2ff444982290e7a118c213840f078a533c238408da77a4ec487992b100ce495400d93d08117005400b822700c201fc0458067014d022e00b822700fe0144146801709de07f421880050ac202261bd841080ff00bc990406d802e07740a340618c62012e00b8542808f005c13740438b9206ba00dc00b01a607446f8400f8016003c8494017808605d40168017071e144a00bc1750036005c01dc0470151005e021801b02ea005c4a6804b00760224030806d02aa0f34127929f27064b74921915f270205a40b6885328be03c41f88015022a55e48ee406d808605d4044806d00862534127808d25de4f8492a92b1085e148c48b87b5084a4ec428193e280db25340364061802e4dec025894d002e0fac07d403b929a227c025817500861a4c00b808b08b2023c0aa90e127064b74921836b22be01843ed816d0076169442980f105ea04b494f871505de01fc18f81c12aea55c2047c0430096253444f808b012a023ca7b818700fe116400b853b0eee0e7c80392ef22e64f8492a93d127c605b4291876b18510256047894d08b2227c1ea82f5011a4bbc8b993e1012a4952047c94d08b2227c04690f325624bbc8b993e124aa04b43ed816d0a465562046d03b0726401a045c01701f64dea025c04302ea022c044801b0b7a05ac00b894d011e05ac00b81750b7a010c04486c9129a1a4c04680a3073e010c0ba8089129a093c0b585bd103a207c449804b002a048a025c9170112)) (q (ReplayFast.packedGroup 6 0xa49ac4033801e00cc03181348067021c00080c5270500a6014801703ba00043348042805300049be400f801e005c014400f81da0394019800f01da021c062803b00f900ce076808708ba00cc4a680c500460222019c0e501d9003e076800f006600d4078803900da134a01ac07708ba0bbc178800700020ce41c883af129e021c0db808880670bc4003800105de0ce41c883ab03b5003e01c800f061e0c2c1dd400f81da016c04680e50002090c01c807701ae0b344a681c129220dcc00c800f004600cca818034811b00e400080e5129a0ddc5a9800f004600cc0eb821129220dcc00f804f04a20f3c1524089800e07c2043c34112a202ec072407d8072082203bc0e700720004003807727124fcc1bd801f009e03a4022894d06ee49741e393ef01aa0f3a03bc077003e01cc0118039008a2534003800100de013c0ad85a500fa045c0b2858280fb00e49534077803e03a201ac00100720942003c693000e198c01a837700ed00d634980070cc6005c01a85510f820c4c04394de806b001c00b803480ef525404a40358aa200d43e0831312e21cd2003c077000e03d203bc0e50002010a039c67904a901b601c8494805f011415a802e80d707ec92840638002149202dc02d0009010e9818055262500a6000803900aa03aa002c0e50922000402a80ca8003010c00081a1000a0074008400580860e6c01480ab002e001420880890086004c06a84228053001422e816f0556010a000c0890052016c3c580430cd219bc00080ab000e001400b94170866104406c80bc80b7018c021800500ee016c33485b280c700a400080ab0086001c002845d002e19a4336878b002205bc0c1925103d2034c214807d27b1016e0008423000900a60558017000a138400080ab0212010c003800508ba005c01c841110f219a447e849b073601d49eb844d02de0cac2a98011002a06a2000c0890052000400a8043000a13fc03b839a8053031c0214001808602ac006803921d2000400280170b0a00a403990f2805302ac021801706a6077408480390052003415795210a11010e0558017000a117401c804302e204d40b784d2808702ac00b8039264202ac00b84c700861a740558017008a0abcad6962b038a01b405f805b00d60d4403182bf0a3501aeb1583890d3a0abcad684870156005c1708283029a064c35d958880c70d4437d86250ce2573202dc0ab000a005c22e841100ca071425283b3014e150406a94410b7648da021c0ab002e0114b1583890d3a0abcad681c5024e548410580c30156005c02282af2a42094a002c063000a010c025885900b60284081808d066a157c085400580c602ac0498017009a028c002820b00d609ba002c0ab002e018c02681dd00fe0014263408d8156013405c81dd0072027c0144089880e02ac00b818c80fb02f4208406381c602aa026c0ab002e0cdc012c04b004a02ac010804d03ba19f4a9140538826106c067819c809b012c012810503060272012c0ab03ba0e34025807f0d46024c0128105106e0e2403180830112024407d864b00fa02a4b24804d011a02c40c183a500a60f541a1816080a702ac0ee814300a600a2054c2610d7e030a046c025020a018c05581dd0096037ca91404d8c560132041c6530916020a031c04b2a46023405581dd071a01fc239867d106e1a8c0c180630152122c11986c4811b023424583c2811b1a8caa54025811a567c1b9804b015600f40ee807f2a46009421d82930b4a13fc20b801301f1023602580ab012600e40ee838d0d46098407e80a90816023406187c90bb2020a082c08d015503f602582610156077408d82ba81330e0c1c4809881f702ac04984db024903e629889690995012e02580aa808f011c055403da4a202ac00b8669007902ae07a802d01ea023c055835881eb039404740ad8d2e0bf4205841b0826584c184819301860dcc1b287ad0e6e1474056408f811e154204fc6a30172027a079d15d12d248ea018c0650061016e34e805a81e30d2c4aa813901c903be072930481db00e49b040e780724b92071c01707cd0386195855306f9037e001867c8197032c98940db8aa2015428a40878eaa1cd2007c00f010d035e033916081a3070410881d68133053412f80988197015429240bb86160c4c0c280bb05e503268f891eb23ca10848f740c5a9be051419c840481170c5c0e0808b03ad030e0a695890325030606a80bd895e1272008c011009e474a037c06f29be0c4c06f833905e21cd439b83910f960eda05dc1ed07ba08440fb404f809e01ba04ac2cd012a0af2055c2cd0156575415340b783b2076c13b821081575754055849f2b1a077a058c3d905ae0aea055c2a9093d02a62eb88870659029e25280e30765028e1c186ce80b7016c11f824104d60dd204fc3570b9220dc1c18195013e195c26183b102c613f427d8053014e04fc2de813d0145029e1c187bb0276028eaeb81ee813f0d5c04880bd032a0ed40d68052813b026416f826b037e175a04cd6490436567a049c0170125025610781c104221f1cac7408b8422070418c4079802e104202dc3830712044a001c08b0ce601e4334805b00064df202dc079011611e402d83e5000e19a49eb8673002e0d2433880750a96150c05c885923d2063c26b92ea80b7001c33493d70ce6005c1a4867100ea150c16385b523d2) (q (ReplayFast.packedGroup 6 0x5c1618a2e80334efc01d9174802f00bc224801724a20b449e94017805e112404393d4802b004400c8003001a00440028027005e003c875803b212201641668087005a43dc87a817d214e022c0118311081203fa002c00d000a003e000802d053100160068011010e003c18b808b081200141888023295a03fa007c02d08ba003c1c093e724ae005400c90f4802b000c033800b02ee008c9594013859a02dc18580d0801f0004007821d04f22d4c00d866700d6009c009400f801e000c08b86670a464bac9eb813722dd003e00a86930cf6003a00ac019113d003e0018001005e006c033801524364bac979801905a2003a00ac6930cf6004e00185b700ce00bc694804f0ba6045c168802880230044006c00701ca4c0a003c0550007000401980ab002e001c0068021008a000c25e400d800200cc05580170642001c0108007006602ac00b80450cd213a427f92eb00ba037424784f0800f00cc0558017000e011427f8015006602ac00b83e70002004c00a803301560714965803f001a005c0038045005e12c4a33853c802700cc3c58015001a00d40038033015600bc0e28017004a004c8f891e523d6188c8d18965007e116428280bc802700040128015001a00d401980ab002e001c022802f038a00fc965801d0062004c01e895512ca0c7c95481c7256100c6017800d002a00cc0558017000e011401f829b07c9009600a800d006602ac00b8007008a00bc0e280c9000200cc055803f2596037402e801d02f60094303848f094500969de955527c500765c5839509724ef200ac033015600bc00b8007008a00d400a802512aa0c7c334883706e600340e293d127ae47a497584b9052a0fe439f807512ca068a00ac001006602ac00b80030afd00360008007006602ac00b84790089001e0008015005e00cc0e2800d000e00c434b803505fa0fd4965803f0816106c0c183d12c26015c0c9857506e60c7c1b0836312d20074001841e803b000400480330156005c09a803d03fa00746ad957115a2043c9554035820a00ca018c04b0065007601980ab12aa0c7c01f81e50b0e224a003c015001a002401980ab005e005c00380b9026a07f4018801d006a255418f81e51126161c07b4035808e00ca00ec02f002a003401880330156005c05c813503fa001c0e2809d28c619bc01a93e727d201442a587d706d200741ae4035800200cc003809d28c600bc00a800d006202ac00b80b9026a07f43518069005607141e8895500a6020c1618575063e0d8c56786e3034e00dc5004031800200cc0558017017204d40fe8007001200c404e9463279614ac1e892e902b24aaa018c001039d00360008015006600bc055801703ba003405c8135006245b403f81ce806300cc0558017017204d40fe8007038a0774018809d00fe518c8bc917322ee152c3eb866f06d245d41e8913c806300cc0558017017204d418e80330172001c00e831b0062518c01a4031806602ac00b8135058600e40dd82ed010a0db44ae80e0801b005401780330156005c018800d0082150a018c001002a00cc055802f002e00c4992916d276e073c0008033015607149e68017264a09b4a9092e9090e0a149e386010d6601c2018c015006600bc055801700621a5c02182fd0306131a021c041006602ac0e2866900860124a90803f050a037430084311126019448a93c32a564f02024d17922d645dc2109172808700cc243826d22dd010601980ab002e04d46659156806300cc055802f002e0104021932300624cba021c0ab005e0bb40189300808300cc055801700720104a318043063a09bc980807b12ca00fc042831b0179010e01980ab002e04d40309156808300cc055801700820cdc8ab932900c2060ca624041806600e40558017063a09bc980866d0306494c01f80610182021201cc0330156071400b834e802b005401c403f806601e40554039806602ac00b83e0806b026441b403380820122017c02f007e03bc0728080805f005c1a4402989ea00a401780e508f900a6017821509ea00a400a802d04b100a627a80290066005401682b6806713d400a8033005a09f2019c03309ea005401a95470cce00b404b8377222d00d600a802d057100ce000802f002a436488580e5005a000413f402f805e000400a90ec805f00a4017801521d500be0178033006a00042a58017038a00e403c85b72a8e519ca108043094a2444494808500061a74b1582af03e500e60e280390087005487c4039802e16d42638017082a02b201ac01521d100ce02a80ae806300c403c402f802a005c26a90d2805313d400f845d002219a404d4011802e0852007c0e50cce00b487a400781720132002c0e50622215a000c00502ea004400780070002007c0374011801e00b401480550921003e00780870065003e007802900aa15440118089002253fc26340118022102404584c68023001c000839106720bbc18880e4801f003c0008011007200d406d803b005d00e601c916e80231a54034803900220d5c2d2801f00520154003800126da4b6406d837b00862534079401180520154007800700224d9c1bb812927ae4f540a892ea80731a540148055001e001c33386630aa219d49f0801f0ba64fa49788151002100d601d80e4806700a402a8550805300a4000803306ee4d62019c03300021622019c0330002) (ReplayFast.packedGroup 3 0x7011e03940e1800d02ea00440068005004e00bc00780010a9a008c1618073255100060068011000a00540008377003e013c013802f001e000c9de93d10076514c8b988eb001213ac9774003800600340088005002a007c027805f004e00bc352829109720b4c2cd8c8311ca1e2445180a5029e02d40598243072e096ca4b83fb0032252c33386fc800300b400180010a760ddc013802b08aa007c027805f005e003c00d836700464ccc04380130672005c08082c30aea3a5c72b8b3900160434066400b8006017c125800b022d006e011824f04f200ac44f802f010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36056 : (runProg 6 (evenMask 217) (s36056,get4 s36056 0) p36056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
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
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h34 h50 h66 h67 h73 h77 h89 h98 h116 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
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
  have good : Claims4 f s36056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u48 (R u32 Z3284 32) 48),(R Z6425 u116 116),(R u1 Z4 1)⟩,⟨Z995,Z4793,Z7176,Z995⟩,⟨(R u32 Z1638 32),Z5147,(R Z7803 u116 116),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z5550,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z269,Z3463,Z6682,Z269⟩,⟨Z1145,Z4905,(R Z7303 u77 77),Z1145⟩,⟨Z1934,Z5242,Z1934,Z1934⟩,⟨(R u50 Z2640 50),Z5733,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3672,Z6852,(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1330 u25 25),Z4975,Z7489,(R Z1330 u25 25)⟩,⟨(R u112 Z2074 112),Z5334,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2839,Z6038,Z2839,Z2839⟩⟩,⟨⟨Z695,Z3875,Z7009,Z695⟩,⟨Z1490,Z5065,(R (R Z7648 u34 34) u98 98),Z1490⟩,⟨(R u48 Z2248 48),Z5433,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z6246,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3328,Z6486,(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1039 u116 116),Z4814,(R Z7197 u77 77),(R Z1039 u116 116)⟩,⟨(R u96 Z1655 96),Z5170,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z5589,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z320,Z3519,Z6748,Z320⟩,⟨Z1178,Z4923,Z7336,Z1178⟩,⟨(R Z1975 u98 98),Z5266,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2725 113),Z5778,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z538 u3 3),Z3715,Z6892,(R Z538 u3 3)⟩,⟨Z1368,Z4996,(R (R Z7522 u34 34) u98 98),Z1368⟩,⟨Z2143,Z5362,Z2143,Z2143⟩,⟨(R u50 Z2960 50),Z6094,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z747,Z4737,Z7056,Z747⟩,⟨(R u32 Z1532 32),Z5082,(R Z7676 u116 116),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z5457,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,(R Z6298 u77 77),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3386,(R (R Z6553 u34 34) u98 98),(R Z164 u3 3)⟩,⟨(R (R Z1094 u69 69) u81 81),Z4837,Z7226,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1824,Z5192,Z1824,Z1824⟩,⟨(R u48 Z2466 48),Z5618,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z379,Z3569,(R Z6780 u77 77),Z379⟩,⟨(R u32 Z1203 32),Z4939,Z7379,(R u32 Z1203 32)⟩,⟨Z2004,Z5291,Z2004,Z2004⟩,⟨(R Z2781 u114 114),Z5858,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z613,Z3821,Z6928,Z613⟩,⟨(R u89 Z1401 89),Z5019,Z7538,(R u89 Z1401 89)⟩,⟨Z2189,Z5384,Z2189,Z2189⟩,⟨Z3006,Z6142,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4755,Z7083,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1573 32),Z5104,(R (R Z7746 u34 34) u98 98),(R u32 Z1573 32)⟩,⟨Z2319,Z5483,Z2319,Z2319⟩,⟨Z3189,Z6350,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3432,Z6602,(R u1 Z207 1)⟩,⟨Z1125,Z4866,(R Z7259 u116 116),Z1125⟩,⟨(R (R Z1892 u33 33) u53 53),Z5213,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2511 113),Z5680,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z469,Z3642,(R (R Z6819 u34 34) u98 98),Z469⟩,⟨(R u96 Z1242 96),Z4955,(R Z7432 u77 77),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z5314,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2820,Z5977,Z2820,Z2820⟩⟩,⟨⟨Z638,Z3858,Z6973,Z638⟩,⟨(R u96 Z1444 96),Z5043,(R (R Z7588 u34 34) u98 98),(R u96 Z1444 96)⟩,⟨Z2223,Z5407,Z2223,Z2223⟩,⟨(R Z3046 u121 121),Z6186,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4776,Z7116,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1604 96),Z5127,(R (R Z7763 u34 34) u98 98),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z5524,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,(R Z6377 u116 116),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 (R u96 Z3310 96) 112),Z6434,(R u1 Z36 1)⟩,⟨Z1010,Z4799,Z7181,Z1010⟩,⟨(R u96 Z1643 96),Z5151,Z7813,(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z5561,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z288,Z3495,Z6698,Z288⟩,⟨Z1151,Z4910,(R (R Z7310 u34 34) u98 98),Z1151⟩,⟨(R Z1950 u34 34),Z5251,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2645,Z5744,Z2645,Z2645⟩⟩,⟨⟨Z512,Z3684,Z6861,Z512⟩,⟨(R u89 Z1337 89),Z4979,Z7494,(R u89 Z1337 89)⟩,⟨Z2084,Z5340,Z2084,Z2084⟩,⟨Z2865,Z6048,Z2865,Z2865⟩⟩,⟨⟨(R Z719 u77 77),Z3879,Z7014,(R Z719 u77 77)⟩,⟨(R u89 Z1503 89),Z5069,Z7652,(R u89 Z1503 89)⟩,⟨(R u48 Z2255 48),Z5438,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6262,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3337,(R (R Z6535 u34 34) u98 98),(R u67 Z139 67)⟩,⟨Z1044,Z4819,(R Z7201 u77 77),Z1044⟩,⟨Z1770,Z5175,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z5598,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u67 Z333 67),Z3525,Z6755,(R u67 Z333 67)⟩,⟨Z1187,Z4927,(R (R Z7354 u34 34) u98 98),Z1187⟩,⟨Z1983,Z5270,Z1983,Z1983⟩,⟨(R u50 Z2746 50),Z5818,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u67 Z558 67),Z3733,(R Z6902 u77 77),(R u67 Z558 67)⟩,⟨Z1379,Z5001,(R (R Z7526 u34 34) u98 98),Z1379⟩,⟨(R Z2161 u34 34),Z5368,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u50 Z2966 50),(R Z6110 u77 77),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R Z772 u77 77),Z4741,Z7061,(R Z772 u77 77)⟩,⟨(R u96 Z1546 96),Z5088,(R (R Z7733 u34 34) u98 98),(R u96 Z1546 96)⟩,⟨Z2302,Z5465,Z2302,Z2302⟩,⟨(R Z3156 u121 121),(R Z6313 u77 77),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3393,(R (R Z6558 u34 34) u98 98),(R u67 Z174 67)⟩,⟨Z1101,Z4843,(R Z7232 u116 116),Z1101⟩,⟨Z1828,Z5196,Z1828,Z1828⟩,⟨(R u112 Z2472 112),Z5627,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z392,Z3579,(R (R Z6796 u34 34) u98 98),Z392⟩,⟨(R u32 Z1212 32),Z4943,(R Z7402 u77 77),(R u32 Z1212 32)⟩,⟨Z2015,Z5296,Z2015,Z2015⟩,⟨Z2787,Z5887,Z2787,Z2787⟩⟩,⟨⟨Z619,Z3826,(R Z6937 u77 77),Z619⟩,⟨Z1413,Z5028,Z7551,Z1413⟩,⟨Z2202,Z5391,Z2202,Z2202⟩,⟨(R (R Z3023 u51 51) u57 57),Z6150,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u50 Z896 50),Z4761,Z7090,(R u50 Z896 50)⟩,⟨(R u32 Z1577 32),Z5108,(R (R Z7751 u34 34) u98 98),(R u32 Z1577 32)⟩,⟨Z2332,Z5493,Z2332,Z2332⟩,⟨Z3201,Z6356,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z247,Z3437,Z6610,Z247⟩,⟨Z1129,Z4871,Z7271,Z1129⟩,⟨Z1899,Z5224,Z1899,Z1899⟩,⟨(R u50 (R u49 Z2526 49) 50),Z5691,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z475,Z3649,(R (R Z6839 u34 34) u98 98),Z475⟩,⟨Z1250,Z4959,(R (R (R Z7446 u34 34) u77 77) u98 98),Z1250⟩,⟨(R u48 Z2045 48),Z5318,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2827,(R (R Z5991 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨Z644,Z3862,(R (R Z6992 u34 34) u98 98),Z644⟩,⟨(R u96 Z1451 96),Z5052,(R (R Z7593 u34 34) u98 98),(R u96 Z1451 96)⟩,⟨Z2229,Z5417,Z2229,Z2229⟩,⟨(R Z3051 u121 121),(R (R Z6196 u34 34) u98 98),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z967,Z4780,(R (R (R Z7131 u34 34) u98 98) u116 116),Z967⟩,⟨(R u96 Z1608 96),Z5133,(R (R Z7767 u34 34) u98 98),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z5535,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3251,Z6394,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3320,(R (R Z6453 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1017,Z4803,Z7185,Z1017⟩,⟨(R u96 Z1647 96),Z5156,(R Z7820 u116 116),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z5566,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3503,(R (R Z6721 u34 34) u98 98),(R (R Z295 u66 66) u69 69)⟩,⟨Z1164,Z4914,Z7317,Z1164⟩,⟨Z1959,Z5257,Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z5760,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z518,Z3701,(R Z6870 u116 116),Z518⟩,⟨(R u89 Z1341 89),Z4984,Z7499,(R u89 Z1341 89)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5345,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2876,(R (R Z6063 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z735,Z3883,Z7032,Z735⟩,⟨(R Z1516 u77 77),Z5073,Z7660,(R Z1516 u77 77)⟩,⟨(R u112 Z2273 112),Z5445,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3133,Z6274,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z154,Z3352,(R (R Z6541 u34 34) u98 98),Z154⟩,⟨(R (R Z1068 u17 17) u53 53),Z4824,Z7208,(R (R Z1068 u17 17) u53 53)⟩,⟨Z1796,Z5181,Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z5603,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z353,Z3531,(R Z6764 u77 77),Z353⟩,⟨Z1192,Z4931,(R (R Z7358 u34 34) u98 98),Z1192⟩,⟨Z1990,Z5275,Z1990,Z1990⟩,⟨Z2754,Z5837,Z2754,Z2754⟩⟩,⟨⟨Z579,Z3759,(R (R Z6907 u34 34) u98 98),Z579⟩,⟨Z1385,Z5007,(R (R Z7530 u34 34) u98 98),Z1385⟩,⟨Z2168,Z5376,Z2168,Z2168⟩,⟨Z2991,Z6122,Z2991,Z2991⟩⟩,⟨⟨Z777,Z4745,(R Z7068 u77 77),Z777⟩,⟨(R u96 Z1556 96),Z5093,(R (R Z7737 u34 34) u98 98),(R u96 Z1556 96)⟩,⟨Z2310,Z5473,Z2310,Z2310⟩,⟨Z3165,(R Z6324 u77 77),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z185,Z3399,(R (R Z6562 u34 34) u98 98),Z185⟩,⟨Z1112,Z4851,(R (R (R Z7251 u34 34) u98 98) u116 116),Z1112⟩,⟨(R (R Z1865 u98 98) u116 116),Z5200,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2477 112),Z5646,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z405,Z3613,Z6802,Z405⟩,⟨(R u32 Z1219 32),Z4947,(R Z7407 u77 77),(R u32 Z1219 32)⟩,⟨Z2019,Z5303,Z2019,Z2019⟩,⟨Z2807,Z5951,Z2807,Z2807⟩⟩,⟨⟨Z624,Z3830,(R Z6945 u77 77),Z624⟩,⟨(R u32 Z1420 32),Z5032,Z7559,(R u32 Z1420 32)⟩,⟨Z2208,Z5396,Z2208,Z2208⟩,⟨Z3032,Z6166,Z3032,Z3032⟩⟩,⟨⟨Z920,Z4767,Z7095,Z920⟩,⟨(R u32 Z1581 32),Z5114,(R (R (R Z7755 u34 34) u98 98) u116 116),(R u32 Z1581 32)⟩,⟨(R Z2343 u77 77),Z5511,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3208,(R (R Z6364 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z258,Z3446,(R Z6630 u116 116),Z258⟩,⟨Z1134,Z4878,(R Z7279 u116 116),Z1134⟩,⟨(R Z1918 u97 97),Z5229,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2612 113),Z5707,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z481,Z3656,(R (R Z6843 u34 34) u98 98),Z481⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4967,(R (R (R Z7450 u34 34) u77 77) u98 98),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z5322,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2831,(R Z6005 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z678,Z3867,(R (R Z6996 u34 34) u98 98),Z678⟩,⟨(R u96 Z1458 96),Z5057,Z7614,(R u96 Z1458 96)⟩,⟨Z2236,Z5421,Z2236,Z2236⟩,⟨Z3078,Z6206,Z3078,Z3078⟩⟩,⟨⟨Z971,Z4784,(R (R Z7136 u34 34) u98 98),Z971⟩,⟨(R u32 Z1629 32),Z5139,Z7773,(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z5541,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3259,Z6404,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3324,Z6466,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1029,Z4807,(R Z7190 u77 77),Z1029⟩,⟨(R u96 Z1651 96),Z5164,(R Z7840 u116 116),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z5576,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z300,Z3510,Z6734,Z300⟩,⟨Z1172,Z4919,(R (R Z7322 u34 34) u98 98),Z1172⟩,⟨(R Z1971 u98 98),Z5262,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2718 113),Z5770,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z531,Z3707,Z6881,Z531⟩,⟨Z1350,Z4992,(R Z7506 u116 116),Z1350⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5354,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z2892 u116 116),Z6076,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z739,Z4733,Z7041,Z739⟩,⟨(R u32 Z1522 32),Z5078,Z7665,(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z5452,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,Z6290,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z160,Z3375,(R (R (R Z6547 u34 34) u98 98) u116 116),Z160⟩,⟨(R (R Z1089 u69 69) u81 81),Z4829,Z7215,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1808,Z5185,Z1808,Z1808⟩,⟨(R u48 Z2461 48),Z5610,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z366,Z3543,(R (R Z6769 u34 34) u98 98),Z366⟩,⟨Z1198,Z4935,Z7370,Z1198⟩,⟨Z1996,Z5286,Z1996,Z1996⟩,⟨Z2774,Z5843,Z2774,Z2774⟩⟩,⟨⟨Z593,Z3763,Z6914,Z593⟩,⟨(R u89 Z1397 89),Z5015,Z7534,(R u89 Z1397 89)⟩,⟨(R Z2184 u98 98),Z5380,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6132 u34 34) u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R (R Z7076 u77 77) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1560 96),Z5100,(R (R (R Z7742 u34 34) u98 98) u116 116),(R u96 Z1560 96)⟩,⟨Z2314,Z5477,Z2314,Z2314⟩,⟨Z3180,(R Z6342 u77 77),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3425,(R Z6578 u116 116),(R u1 Z200 1)⟩,⟨Z1119,Z4860,(R (R Z7255 u34 34) u98 98),Z1119⟩,⟨(R Z1869 u116 116),Z5205,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2482 112),Z5670,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z417 1),Z3617,Z6811,(R u1 Z417 1)⟩,⟨(R u96 Z1235 96),Z4951,(R (R (R Z7413 u34 34) u77 77) u98 98),(R u96 Z1235 96)⟩,⟨Z2027,Z5308,Z2027,Z2027⟩,⟨Z2815,Z5966,Z2815,Z2815⟩⟩,⟨⟨Z631,Z3854,Z6951,Z631⟩,⟨(R u32 Z1430 32),Z5036,(R (R Z7568 u34 34) u98 98),(R u32 Z1430 32)⟩,⟨Z2214,Z5402,Z2214,Z2214⟩,⟨Z3042,Z6178,Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4771,Z7100,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1600 96),Z5119,(R (R Z7759 u34 34) u98 98),(R u96 Z1600 96)⟩,⟨(R Z2347 u77 77),Z5516,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3226,Z6370,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z265,Z3455,Z6649,Z265⟩,⟨Z1140,Z4889,(R (R (R Z7297 u34 34) u77 77) u98 98),Z1140⟩,⟨(R (R Z1923 u69 69) u97 97),Z5236,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z5718,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z498,Z3666,(R (R Z6847 u34 34) u98 98),Z498⟩,⟨Z1322,Z4971,(R Z7458 u77 77),Z1322⟩,⟨(R u112 Z2067 112),Z5330,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2835,Z6029,Z2835,Z2835⟩⟩,⟨⟨Z688,Z3871,(R (R Z7000 u34 34) u98 98),Z688⟩,⟨Z1482,Z5061,(R (R Z7644 u34 34) u98 98),Z1482⟩,⟨Z2241,Z5425,Z2241,Z2241⟩,⟨Z3101,(R Z6234 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z989,Z4789,(R Z7158 u116 116),Z989⟩,⟨(R u32 Z1634 32),Z5143,(R Z7783 u116 116),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),Z5545,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,Z6413,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u112 (R u96 Z3300 96) 112),(R Z6426 u116 116),(R u1 Z5 1)⟩,⟨Z997,Z4794,(R (R Z7178 u34 34) u98 98),Z997⟩,⟨(R u32 Z1639 32),Z5148,(R Z7804 u116 116),(R u32 Z1639 32)⟩,⟨(R u112 Z2390 112),Z5552,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z270,Z3465,Z6685,Z270⟩,⟨Z1147,Z4906,(R Z7304 u77 77),Z1147⟩,⟨(R Z1945 u34 34),Z5247,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u50 Z2641 50),Z5737,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3675,Z6853,(R (R Z509 u66 66) u73 73)⟩,⟨Z1333,Z4976,(R (R Z7491 u34 34) u98 98),Z1333⟩,⟨(R u112 Z2076 112),Z5335,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R Z6042 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z697,Z3876,Z7011,Z697⟩,⟨(R u89 Z1497 89),Z5066,(R (R Z7649 u34 34) u98 98),(R u89 Z1497 89)⟩,⟨(R u48 Z2249 48),Z5434,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R (R Z6254 u34 34) u98 98),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3331,Z6490,(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1040 u116 116),Z4816,(R Z7198 u77 77),(R Z1040 u116 116)⟩,⟨(R u96 Z1656 96),Z5171,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z5591,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3521,Z6750,(R Z321 u3 3)⟩,⟨Z1181,Z4924,(R Z7337 u116 116),Z1181⟩,⟨(R Z1976 u98 98),Z5267,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2726 113),Z5797,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z544,Z3716,Z6893,Z544⟩,⟨Z1370,Z4997,(R (R Z7523 u34 34) u98 98),Z1370⟩,⟨Z2146,Z5364,Z2146,Z2146⟩,⟨Z2962,Z6098,Z2962,Z2962⟩⟩,⟨⟨Z748,Z4738,(R (R Z7058 u34 34) u98 98),Z748⟩,⟨(R u32 Z1533 32),Z5083,Z7683,(R u32 Z1533 32)⟩,⟨Z2292,Z5458,Z2292,Z2292⟩,⟨(R Z3152 u121 121),(R Z6302 u77 77),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3388,(R (R Z6554 u34 34) u98 98),(R Z165 u3 3)⟩,⟨Z1095,Z4839,(R (R Z7228 u34 34) u98 98),Z1095⟩,⟨Z1825,Z5193,Z1825,Z1825⟩,⟨(R u48 Z2467 48),Z5620,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z380,Z3572,(R (R (R Z6783 u34 34) u77 77) u98 98),Z380⟩,⟨(R u32 Z1206 32),Z4940,(R Z7384 u116 116),(R u32 Z1206 32)⟩,⟨Z2006,Z5292,Z2006,Z2006⟩,⟨(R Z2782 u114 114),Z5862,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z614,Z3823,(R Z6932 u77 77),Z614⟩,⟨(R u89 Z1402 89),Z5020,Z7539,(R u89 Z1402 89)⟩,⟨Z2191,Z5385,Z2191,Z2191⟩,⟨Z3009,(R Z6145 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z883,Z4757,(R (R Z7085 u34 34) u98 98),Z883⟩,⟨(R u32 Z1574 32),Z5105,(R (R Z7747 u34 34) u98 98),(R u32 Z1574 32)⟩,⟨Z2326,Z5487,Z2326,Z2326⟩,⟨Z3191,Z6351,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3433,Z6603,(R u1 Z211 1)⟩,⟨Z1126,Z4867,Z7265,Z1126⟩,⟨(R (R Z1894 u33 33) u53 53),Z5215,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z5685,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z470,Z3644,(R Z6823 u116 116),Z470⟩,⟨(R u96 Z1244 96),Z4956,(R Z7433 u77 77),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5315,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2821,Z5978,Z2821,Z2821⟩⟩,⟨⟨Z639,Z3859,Z6974,Z639⟩,⟨(R u96 Z1445 96),Z5044,(R (R Z7589 u34 34) u98 98),(R u96 Z1445 96)⟩,⟨Z2226,Z5411,Z2226,Z2226⟩,⟨(R Z3047 u121 121),Z6188,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4777,(R (R Z7128 u34 34) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1605 96),Z5128,(R (R Z7764 u34 34) u98 98),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z5525,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3248,(R Z6378 u116 116),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3317,Z6437,(R u1 Z37 1)⟩,⟨Z1014,Z4800,(R Z7182 u116 116),Z1014⟩,⟨(R u96 Z1644 96),Z5152,Z7817,(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z5563,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z289,Z3498,Z6702,Z289⟩,⟨Z1160,Z4911,Z7311,Z1160⟩,⟨Z1953,Z5252,Z1953,Z1953⟩,⟨Z2646,Z5745,Z2646,Z2646⟩⟩,⟨⟨Z513,Z3686,(R Z6863 u116 116),Z513⟩,⟨(R u89 Z1338 89),Z4981,(R Z7495 u116 116),(R u89 Z1338 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5342,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2866,Z6050,Z2866,Z2866⟩⟩,⟨⟨(R Z720 u77 77),Z3880,Z7015,(R Z720 u77 77)⟩,⟨(R u89 Z1505 89),Z5070,(R Z7654 u116 116),(R u89 Z1505 89)⟩,⟨(R u48 Z2260 48),Z5442,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6266,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z141,Z3339,(R (R Z6537 u34 34) u98 98),Z141⟩,⟨(R Z1063 u17 17),Z4820,Z7202,(R Z1063 u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5177,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z5599,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z336,Z3527,Z6757,Z336⟩,⟨Z1188,Z4928,(R (R Z7355 u34 34) u98 98),Z1188⟩,⟨Z1984,Z5271,Z1984,Z1984⟩,⟨Z2748,Z5822,Z2748,Z2748⟩⟩,⟨⟨(R Z561 u73 73),Z3735,Z6903,(R Z561 u73 73)⟩,⟨Z1380,Z5002,(R (R Z7527 u34 34) u98 98),Z1380⟩,⟨(R Z2162 u34 34),Z5373,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2984,Z6113,Z2984,Z2984⟩⟩,⟨⟨(R Z773 u77 77),Z4742,(R Z7062 u116 116),(R Z773 u77 77)⟩,⟨(R u96 Z1547 96),Z5089,(R (R Z7734 u34 34) u98 98),(R u96 Z1547 96)⟩,⟨Z2304,Z5466,Z2304,Z2304⟩,⟨(R Z3157 u121 121),(R Z6314 u77 77),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3394,(R (R Z6559 u34 34) u98 98),(R u67 Z175 67)⟩,⟨Z1102,Z4847,(R (R Z7248 u34 34) u98 98),Z1102⟩,⟨(R Z1840 u34 34),Z5197,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2473 112),Z5631,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z401,Z3589,Z6797,Z401⟩,⟨(R u32 Z1215 32),Z4944,(R Z7403 u77 77),(R u32 Z1215 32)⟩,⟨Z2016,Z5298,Z2016,Z2016⟩,⟨Z2795,Z5899,Z2795,Z2795⟩⟩,⟨⟨Z620,Z3827,(R Z6938 u77 77),Z620⟩,⟨(R u32 Z1414 32),Z5029,(R Z7552 u116 116),(R u32 Z1414 32)⟩,⟨Z2203,Z5392,Z2203,Z2203⟩,⟨(R (R Z3025 u51 51) u57 57),Z6154,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u50 Z899 50),Z4762,Z7092,(R u50 Z899 50)⟩,⟨(R u32 Z1578 32),Z5109,(R (R Z7752 u34 34) u98 98),(R u32 Z1578 32)⟩,⟨Z2333,Z5497,Z2333,Z2333⟩,⟨Z3202,(R (R Z6361 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z249,Z3439,Z6614,Z249⟩,⟨Z1130,Z4875,(R Z7272 u116 116),Z1130⟩,⟨Z1900,Z5225,Z1900,Z1900⟩,⟨(R u50 (R u49 Z2527 49) 50),Z5692,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z478,Z3651,(R (R Z6840 u34 34) u98 98),Z478⟩,⟨(R u89 Z1281 89),Z4960,(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z5319,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2828,Z5994,Z2828,Z2828⟩⟩,⟨⟨Z671,Z3863,(R (R Z6993 u34 34) u98 98),Z671⟩,⟨(R u96 Z1452 96),Z5053,(R (R Z7594 u34 34) u98 98),(R u96 Z1452 96)⟩,⟨Z2230,Z5418,Z2230,Z2230⟩,⟨Z3054,Z6198,Z3054,Z3054⟩⟩,⟨⟨(R u67 Z968 67),Z4781,(R (R Z7133 u34 34) u98 98),(R u67 Z968 67)⟩,⟨Z1624,Z5136,(R (R Z7768 u34 34) u98 98),Z1624⟩,⟨(R u48 Z2362 48),Z5536,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3252,Z6398,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3321,(R (R Z6454 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1018,Z4804,Z7187,Z1018⟩,⟨(R u96 Z1648 96),Z5157,Z7827,(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z5570,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3505,Z6722,(R (R Z296 u66 66) u69 69)⟩,⟨Z1165,Z4915,Z7318,Z1165⟩,⟨Z1960,Z5259,Z1960,Z1960⟩,⟨(R u113 Z2712 113),Z5764,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z519,Z3703,(R Z6872 u116 116),Z519⟩,⟨(R u89 Z1342 89),Z4985,(R (R Z7502 u34 34) u98 98),(R u89 Z1342 89)⟩,⟨Z2110,Z5346,Z2110,Z2110⟩,⟨(R Z2887 u116 116),Z6066,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z736,Z3884,Z7033,Z736⟩,⟨Z1519,Z5075,(R Z7661 u116 116),Z1519⟩,⟨(R u112 Z2274 112),Z5446,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3134,Z6278,Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z157,Z3357,(R (R Z6542 u34 34) u98 98),Z157⟩,⟨Z1070,Z4825,(R Z7209 u116 116),Z1070⟩,⟨Z1797,Z5182,Z1797,Z1797⟩,⟨(R u48 Z2458 48),Z5607,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z354,Z3533,Z6765,Z354⟩,⟨Z1195,Z4932,(R (R Z7359 u34 34) u98 98),Z1195⟩,⟨Z1993,Z5277,Z1993,Z1993⟩,⟨(R Z2758 u53 53),Z5839,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z588,Z3760,Z6908,Z588⟩,⟨(R u89 Z1388 89),Z5012,Z7531,(R u89 Z1388 89)⟩,⟨Z2172,Z5377,Z2172,Z2172⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6129 u34 34) u98 98),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4746,(R Z7070 u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1557 96),Z5095,(R (R Z7738 u34 34) u98 98),(R u96 Z1557 96)⟩,⟨Z2311,Z5474,Z2311,Z2311⟩,⟨Z3167,(R (R Z6325 u77 77) u116 116),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3417,(R (R Z6566 u34 34) u98 98),(R Z193 u66 66)⟩,⟨Z1114,Z4853,(R (R Z7252 u34 34) u98 98),Z1114⟩,⟨(R Z1866 u98 98),Z5201,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2478 112),Z5658,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u1 Z408 1),Z3614,Z6804,(R u1 Z408 1)⟩,⟨(R u32 Z1221 32),Z4948,(R Z7409 u77 77),(R u32 Z1221 32)⟩,⟨Z2024,Z5304,Z2024,Z2024⟩,⟨(R (R Z2809 u51 51) u53 53),Z5954,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z627,Z3831,Z6946,Z627⟩,⟨(R u32 Z1424 32),Z5033,Z7560,(R u32 Z1424 32)⟩,⟨Z2209,Z5397,Z2209,Z2209⟩,⟨Z3033,Z6170,Z3033,Z3033⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4768,(R (R Z7097 u34 34) u98 98),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1582 32),Z5116,(R (R (R Z7756 u34 34) u98 98) u116 116),(R u32 Z1582 32)⟩,⟨(R Z2344 u77 77),Z5512,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3210,Z6365,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z261,Z3451,Z6641,Z261⟩,⟨Z1137,Z4883,(R Z7281 u116 116),Z1137⟩,⟨(R (R Z1919 u69 69) u97 97),Z5230,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2613 113),Z5712,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z483,Z3658,(R (R Z6844 u34 34) u98 98),Z483⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4968,(R (R (R Z7451 u34 34) u77 77) u98 98),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z5326,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2832,Z6014,Z2832,Z2832⟩⟩,⟨⟨Z679,Z3868,(R (R Z6997 u34 34) u98 98),Z679⟩,⟨Z1466,Z5058,(R Z7619 u116 116),Z1466⟩,⟨Z2237,Z5422,Z2237,Z2237⟩,⟨Z3081,Z6208,Z3081,Z3081⟩⟩,⟨⟨(R u67 Z979 67),Z4785,Z7145,(R u67 Z979 67)⟩,⟨(R u32 Z1630 32),Z5140,Z7775,(R u32 Z1630 32)⟩,⟨(R u112 Z2376 112),Z5542,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,(R (R Z6409 u34 34) u98 98),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3325,(R Z6470 u116 116),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1036,Z4808,(R (R (R Z7192 u34 34) u77 77) u98 98),Z1036⟩,⟨(R u96 Z1652 96),Z5166,Z7851,(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z5583,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z308,Z3512,Z6735,Z308⟩,⟨Z1173,Z4920,Z7328,Z1173⟩,⟨(R Z1972 u98 98),Z5263,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2719 113),Z5772,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z533 u3 3),Z3708,Z6887,(R Z533 u3 3)⟩,⟨Z1353,Z4993,Z7508,Z1353⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5356,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2946,(R Z6078 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z740,Z4734,(R (R Z7043 u34 34) u98 98),Z740⟩,⟨(R u32 Z1523 32),Z5079,Z7666,(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z5453,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3145,(R Z6293 u77 77),Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z161,Z3378,(R (R (R Z6548 u34 34) u98 98) u116 116),Z161⟩,⟨(R Z1090 u81 81),Z4831,(R (R Z7217 u34 34) u98 98),(R Z1090 u81 81)⟩,⟨(R u67 Z1810 67),Z5186,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u48 Z2463 48),Z5611,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z372,Z3564,Z6771,Z372⟩,⟨Z1199,Z4936,(R Z7371 u116 116),Z1199⟩,⟨Z1997,Z5287,Z1997,Z1997⟩,⟨Z2775,Z5846,Z2775,Z2775⟩⟩,⟨⟨Z599,Z3764,Z6916,Z599⟩,⟨(R u89 Z1398 89),Z5016,Z7535,(R u89 Z1398 89)⟩,⟨(R Z2186 u98 98),Z5381,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2998 u114 114),Z6133,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4752,(R Z7078 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1561 96),Z5101,(R (R Z7743 u34 34) u98 98),(R u96 Z1561 96)⟩,⟨Z2315,Z5480,Z2315,Z2315⟩,⟨Z3181,(R Z6344 u77 77),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3427,Z6582,(R u1 Z201 1)⟩,⟨Z1121,Z4861,(R (R Z7256 u34 34) u98 98),Z1121⟩,⟨(R (R Z1870 u98 98) u116 116),Z5206,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),Z5671,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u1 Z421 1),Z3618,(R Z6812 u116 116),(R u1 Z421 1)⟩,⟨(R u96 Z1236 96),Z4952,(R Z7422 u77 77),(R u96 Z1236 96)⟩,⟨Z2028,Z5309,Z2028,Z2028⟩,⟨Z2816,(R Z5970 u77 77),Z2816,Z2816⟩⟩,⟨⟨Z633,Z3855,Z6958,Z633⟩,⟨(R u32 Z1431 32),Z5038,Z7571,(R u32 Z1431 32)⟩,⟨Z2217,Z5403,Z2217,Z2217⟩,⟨Z3043,Z6180,Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4773,Z7103,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1601 96),Z5120,(R (R Z7760 u34 34) u98 98),(R u96 Z1601 96)⟩,⟨Z2348,Z5520,Z2348,Z2348⟩,⟨Z3233,Z6371,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z266,Z3456,(R Z6658 u116 116),Z266⟩,⟨Z1141,Z4892,(R Z7298 u77 77),Z1141⟩,⟨Z1924,Z5237,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z5720,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3668,Z6848,Z501⟩,⟨Z1324,Z4972,(R (R Z7462 u77 77) u116 116),Z1324⟩,⟨(R u112 Z2070 112),Z5331,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2836,Z6030,Z2836,Z2836⟩⟩,⟨⟨Z692,Z3872,Z7001,Z692⟩,⟨Z1486,Z5062,(R (R Z7645 u34 34) u98 98),Z1486⟩,⟨Z2242,Z5430,Z2242,Z2242⟩,⟨(R Z3103 u116 116),Z6237,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z991,Z4790,(R Z7160 u116 116),Z991⟩,⟨(R u32 Z1635 32),Z5144,Z7791,(R u32 Z1635 32)⟩,⟨(R u112 Z2386 112),Z5546,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6414,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u112 (R u96 Z3306 96) 112),Z6429,(R u1 Z12 1)⟩,⟨Z999,Z4797,Z7179,Z999⟩,⟨(R u32 Z1640 32),Z5149,(R Z7805 u116 116),(R u32 Z1640 32)⟩,⟨Z2401,Z5558,Z2401,Z2401⟩⟩,⟨⟨Z272,Z3467,Z6686,Z272⟩,⟨Z1148,Z4907,Z7307,Z1148⟩,⟨(R Z1946 u34 34),Z5248,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u50 Z2642 50),Z5738,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3677,(R Z6857 u116 116),(R (R Z510 u66 66) u73 73)⟩,⟨(R u89 Z1335 89),Z4977,Z7492,(R u89 Z1335 89)⟩,⟨Z2079,Z5338,Z2079,Z2079⟩,⟨Z2841,Z6045,Z2841,Z2841⟩⟩,⟨⟨Z715,Z3877,Z7012,Z715⟩,⟨(R u89 Z1499 89),Z5067,(R (R Z7650 u34 34) u98 98),(R u89 Z1499 89)⟩,⟨(R u48 Z2253 48),Z5435,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3115,Z6257,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3333,(R (R Z6533 u34 34) u98 98),(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z1041 u116 116),Z4817,(R Z7199 u77 77),(R Z1041 u116 116)⟩,⟨(R u96 Z1658 96),Z5172,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z5592,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3522,Z6751,(R Z323 u3 3)⟩,⟨Z1185,Z4925,Z7339,Z1185⟩,⟨Z1977,Z5268,Z1977,Z1977⟩,⟨Z2734,Z5801,Z2734,Z2734⟩⟩,⟨⟨Z548,Z3719,Z6897,Z548⟩,⟨Z1377,Z4999,(R (R Z7524 u34 34) u98 98),Z1377⟩,⟨(R Z2158 u34 34),Z5365,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u50 Z2963 50),Z6102,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z749,Z4739,Z7059,Z749⟩,⟨(R u32 Z1534 32),Z5086,Z7684,(R u32 Z1534 32)⟩,⟨Z2295,Z5459,Z2295,Z2295⟩,⟨(R Z3153 u121 121),(R (R (R Z6310 u34 34) u77 77) u98 98),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3390,(R (R Z6555 u34 34) u98 98),(R u67 Z172 67)⟩,⟨Z1098,Z4840,Z7230,Z1098⟩,⟨Z1826,Z5194,Z1826,Z1826⟩,⟨(R u48 Z2469 48),Z5624,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z382,Z3575,(R (R Z6787 u77 77) u116 116),Z382⟩,⟨(R u32 Z1209 32),Z4941,Z7394,(R u32 Z1209 32)⟩,⟨Z2007,Z5293,Z2007,Z2007⟩,⟨(R Z2783 u114 114),Z5871,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z616,Z3824,(R Z6934 u77 77),Z616⟩,⟨Z1406,Z5021,Z7542,Z1406⟩,⟨Z2193,Z5389,Z2193,Z2193⟩,⟨Z3018,(R Z6146 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z894,Z4758,Z7087,Z894⟩,⟨(R u32 Z1575 32),Z5106,(R (R (R Z7748 u34 34) u98 98) u116 116),(R u32 Z1575 32)⟩,⟨Z2327,Z5488,Z2327,Z2327⟩,⟨Z3192,Z6353,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3434,(R Z6605 u116 116),(R u1 Z212 1)⟩,⟨Z1127,Z4868,(R Z7266 u116 116),Z1127⟩,⟨(R (R Z1896 u33 33) u53 53),Z5217,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z5686,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨Z471,Z3645,Z6825,Z471⟩,⟨(R u96 Z1245 96),Z4957,(R (R (R Z7444 u34 34) u77 77) u98 98),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z5316,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2822,Z5982,Z2822,Z2822⟩⟩,⟨⟨Z640,Z3860,Z6975,Z640⟩,⟨(R u96 Z1446 96),Z5045,(R (R Z7590 u34 34) u98 98),(R u96 Z1446 96)⟩,⟨Z2227,Z5413,Z2227,Z2227⟩,⟨(R Z3048 u121 121),(R (R Z6193 u34 34) u98 98),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4778,(R (R Z7129 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z5131,(R (R Z7765 u34 34) u98 98),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z5530,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3249,Z6381,Z3249,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3318,Z6442,(R u1 Z38 1)⟩,⟨Z1015,Z4801,Z7183,Z1015⟩,⟨(R u96 Z1645 96),Z5153,(R Z7818 u116 116),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z5564,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z293,Z3500,Z6705,Z293⟩,⟨Z1161,Z4912,Z7313,Z1161⟩,⟨Z1954,Z5253,Z1954,Z1954⟩,⟨Z2647,Z5746,Z2647,Z2647⟩⟩,⟨⟨Z515,Z3688,Z6866,Z515⟩,⟨(R u89 Z1339 89),Z4982,Z7497,(R u89 Z1339 89)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5343,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2869,Z6054,Z2869,Z2869⟩⟩,⟨⟨(R Z721 u77 77),Z3881,Z7018,(R Z721 u77 77)⟩,⟨Z1507,Z5071,Z7655,Z1507⟩,⟨(R u48 Z2261 48),Z5443,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6270 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z152,Z3341,(R (R Z6538 u34 34) u98 98),Z152⟩,⟨(R (R Z1065 u17 17) u53 53),Z4821,Z7203,(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5178,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2453,Z5600,Z2453,Z2453⟩⟩,⟨⟨(R u67 Z345 67),Z3528,(R Z6758 u116 116),(R u67 Z345 67)⟩,⟨Z1189,Z4929,(R (R (R Z7356 u34 34) u98 98) u116 116),Z1189⟩,⟨Z1988,Z5272,Z1988,Z1988⟩,⟨Z2749,Z5826,Z2749,Z2749⟩⟩,⟨⟨Z567,Z3756,Z6904,Z567⟩,⟨(R Z1382 u25 25),Z5004,(R (R Z7528 u34 34) u98 98),(R Z1382 u25 25)⟩,⟨Z2165,Z5374,Z2165,Z2165⟩,⟨Z2985,Z6114,Z2985,Z2985⟩⟩,⟨⟨(R Z774 u77 77),Z4743,Z7064,(R Z774 u77 77)⟩,⟨(R u96 Z1548 96),Z5091,(R (R (R Z7735 u34 34) u98 98) u116 116),(R u96 Z1548 96)⟩,⟨Z2305,Z5467,Z2305,Z2305⟩,⟨Z3158,(R Z6318 u77 77),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3395,(R (R Z6560 u34 34) u98 98),(R u67 Z176 67)⟩,⟨Z1103,Z4848,(R (R Z7249 u34 34) u98 98),Z1103⟩,⟨Z1843,Z5198,Z1843,Z1843⟩,⟨(R u112 Z2474 112),Z5637,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z403,Z3591,Z6799,Z403⟩,⟨(R u32 Z1216 32),Z4945,(R Z7404 u77 77),(R u32 Z1216 32)⟩,⟨Z2017,Z5301,Z2017,Z2017⟩,⟨Z2796,Z5903,Z2796,Z2796⟩⟩,⟨⟨Z621,Z3828,(R (R Z6940 u77 77) u116 116),Z621⟩,⟨(R u32 Z1418 32),Z5030,(R Z7553 u116 116),(R u32 Z1418 32)⟩,⟨Z2204,Z5393,Z2204,Z2204⟩,⟨Z3030,Z6158,Z3030,Z3030⟩⟩,⟨⟨(R u50 Z902 50),Z4763,Z7093,(R u50 Z902 50)⟩,⟨(R u32 Z1579 32),Z5110,(R (R Z7753 u34 34) u98 98),(R u32 Z1579 32)⟩,⟨Z2335,Z5498,Z2335,Z2335⟩,⟨Z3206,(R (R Z6362 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z251,Z3443,Z6622,Z251⟩,⟨Z1131,Z4876,Z7274,Z1131⟩,⟨Z1905,Z5227,Z1905,Z1905⟩,⟨(R u50 (R u49 Z2529 49) 50),Z5696,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z479,Z3652,(R (R Z6841 u34 34) u98 98),Z479⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4965,(R (R (R Z7448 u34 34) u77 77) u98 98),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z5320,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2829,Z5998,Z2829,Z2829⟩⟩,⟨⟨Z676,Z3864,(R (R Z6994 u34 34) u98 98),Z676⟩,⟨(R u96 Z1456 96),Z5055,(R (R Z7596 u34 34) u98 98),(R u96 Z1456 96)⟩,⟨Z2231,Z5419,Z2231,Z2231⟩,⟨Z3075,Z6202,Z3075,Z3075⟩⟩,⟨⟨Z969,Z4782,(R (R Z7134 u34 34) u98 98),Z969⟩,⟨(R u32 Z1627 32),Z5137,(R Z7770 u116 116),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z5537,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3255,Z6400,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3322,Z6458,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1021,Z4805,(R Z7188 u77 77),Z1021⟩,⟨(R u96 Z1649 96),Z5158,(R Z7833 u116 116),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z5571,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3506,(R Z6725 u116 116),(R (R Z298 u66 66) u69 69)⟩,⟨Z1167,Z4916,Z7319,Z1167⟩,⟨Z1966,Z5260,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z5767,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z3704,Z6875,Z522⟩,⟨(R u89 Z1343 89),Z4990,Z7503,(R u89 Z1343 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5351,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2890,Z6070,Z2890,Z2890⟩⟩,⟨⟨Z737,Z3885,Z7036,Z737⟩,⟨(R u32 Z1520 32),Z5076,Z7662,(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z5447,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z6282,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z158,Z3359,(R (R (R Z6545 u34 34) u98 98) u116 116),Z158⟩,⟨Z1072,Z4826,Z7211,Z1072⟩,⟨(R u67 Z1798 67),Z5183,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2459 48),Z5608,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z359,Z3536,Z6766,Z359⟩,⟨Z1196,Z4933,(R (R Z7360 u34 34) u98 98),Z1196⟩,⟨Z1994,Z5280,Z1994,Z1994⟩,⟨Z2762,Z5841,Z2762,Z2762⟩⟩,⟨⟨Z590,Z3761,Z6909,Z590⟩,⟨(R u89 Z1389 89),Z5013,Z7532,(R u89 Z1389 89)⟩,⟨Z2178,Z5378,Z2178,Z2178⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6130 u34 34) u98 98),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4749,(R Z7073 u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1558 96),Z5096,(R (R Z7739 u34 34) u98 98),(R u96 Z1558 96)⟩,⟨Z2312,Z5475,Z2312,Z2312⟩,⟨Z3175,(R (R Z6326 u77 77) u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3418,Z6570,(R u1 Z195 1)⟩,⟨Z1116,Z4854,(R (R Z7253 u34 34) u98 98),Z1116⟩,⟨(R (R Z1867 u98 98) u116 116),Z5202,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),Z5665,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u1 Z411 1),Z3615,Z6805,(R u1 Z411 1)⟩,⟨(R u96 Z1229 96),Z4949,(R Z7410 u77 77),(R u96 Z1229 96)⟩,⟨Z2025,Z5305,Z2025,Z2025⟩,⟨(R (R Z2810 u51 51) u53 53),Z5958,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z628,Z3832,Z6947,Z628⟩,⟨(R u32 Z1425 32),Z5034,Z7563,(R u32 Z1425 32)⟩,⟨Z2210,Z5398,Z2210,Z2210⟩,⟨Z3034,(R Z6174 u77 77),Z3034,Z3034⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4769,Z7098,(R (R Z931 u81 81) u114 114)⟩,⟨Z1598,Z5117,(R (R (R Z7757 u34 34) u98 98) u116 116),Z1598⟩,⟨(R Z2345 u77 77),Z5513,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3211,Z6366,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z262,Z3452,Z6642,Z262⟩,⟨Z1138,Z4887,(R Z7294 u77 77),Z1138⟩,⟨(R (R Z1920 u69 69) u97 97),Z5231,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2614 113),Z5713,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z484,Z3663,(R (R Z6845 u34 34) u98 98),Z484⟩,⟨Z1307,Z4969,(R (R (R Z7452 u34 34) u77 77) u98 98),Z1307⟩,⟨(R u112 Z2064 112),Z5327,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,Z6022,Z2833,Z2833⟩⟩,⟨⟨Z680,Z3869,(R (R Z6998 u34 34) u98 98),Z680⟩,⟨Z1474,Z5059,Z7629,Z1474⟩,⟨Z2239,Z5423,Z2239,Z2239⟩,⟨(R Z3099 u116 116),Z6218,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z980,Z4786,(R Z7146 u116 116),Z980⟩,⟨(R u32 Z1631 32),Z5141,(R Z7776 u116 116),(R u32 Z1631 32)⟩,⟨(R u112 Z2377 112),Z5543,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3261,(R (R Z6410 u34 34) u98 98),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3326,Z6474,(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1037 u116 116),Z4812,(R Z7193 u77 77),(R Z1037 u116 116)⟩,⟨(R u96 Z1653 96),Z5167,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z5586,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z309,Z3514,(R (R Z6738 u34 34) u98 98),Z309⟩,⟨Z1175,Z4921,Z7331,Z1175⟩,⟨(R Z1973 u98 98),Z5264,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2720 113),Z5773,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z534 u3 3),Z3710,Z6889,(R Z534 u3 3)⟩,⟨Z1359,Z4994,Z7510,Z1359⟩,⟨Z2136,Z5357,Z2136,Z2136⟩,⟨Z2958,Z6081,Z2958,Z2958⟩⟩,⟨⟨Z741,Z4735,Z7045,Z741⟩,⟨(R u32 Z1530 32),Z5080,(R Z7667 u116 116),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z5455,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,(R Z6294 u77 77),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3384,(R (R Z6549 u34 34) u98 98),(R Z162 u3 3)⟩,⟨(R (R Z1091 u69 69) u81 81),Z4832,Z7220,(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1812 u97 97),Z5188,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2464 48),Z5616,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z377,Z3566,(R Z6773 u116 116),Z377⟩,⟨Z1200,Z4937,Z7374,Z1200⟩,⟨Z1998,Z5289,Z1998,Z1998⟩,⟨Z2776,Z5849,Z2776,Z2776⟩⟩,⟨⟨Z605,Z3810,(R (R Z6922 u34 34) u98 98),Z605⟩,⟨(R u89 Z1399 89),Z5017,Z7536,(R u89 Z1399 89)⟩,⟨(R Z2187 u98 98),Z5382,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2999,Z6134,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4753,(R Z7079 u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1570,Z5102,(R (R Z7744 u34 34) u98 98),Z1570⟩,⟨Z2316,Z5481,Z2316,Z2316⟩,⟨Z3182,(R Z6346 u77 77),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3428,Z6586,(R u1 Z205 1)⟩,⟨Z1122,Z4862,Z7257,Z1122⟩,⟨Z1871,Z5211,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z5673,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z424 1),Z3619,Z6814,(R u1 Z424 1)⟩,⟨(R u96 Z1238 96),Z4953,(R (R (R Z7424 u34 34) u77 77) u98 98),(R u96 Z1238 96)⟩,⟨Z2029,Z5312,Z2029,Z2029⟩,⟨Z2818,Z5973,Z2818,Z2818⟩⟩,⟨⟨Z634,Z3856,(R (R Z6961 u34 34) u98 98),Z634⟩,⟨(R u32 Z1432 32),Z5041,Z7574,(R u32 Z1432 32)⟩,⟨Z2218,Z5404,Z2218,Z2218⟩,⟨Z3044,Z6182,Z3044,Z3044⟩⟩,⟨⟨Z936,Z4774,(R (R Z7108 u34 34) u98 98),Z936⟩,⟨(R u96 Z1602 96),Z5122,(R (R Z7761 u34 34) u98 98),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),Z5522,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z6373,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z267,Z3458,(R Z6666 u116 116),Z267⟩,⟨Z1142,Z4903,(R (R Z7301 u77 77) u116 116),Z1142⟩,⟨Z1928,Z5238,Z1928,Z1928⟩,⟨(R Z2626 u116 116),Z5725,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z504,Z3670,(R Z6850 u116 116),Z504⟩,⟨Z1325,Z4973,(R Z7465 u77 77),Z1325⟩,⟨(R u112 Z2071 112),Z5332,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2837,Z6034,Z2837,Z2837⟩⟩,⟨⟨Z693,Z3873,(R Z7003 u116 116),Z693⟩,⟨(R Z1488 u25 25),Z5063,(R (R (R Z7646 u34 34) u98 98) u116 116),(R Z1488 u25 25)⟩,⟨(R u48 Z2243 48),Z5431,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3104 u116 116),Z6238,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z992,Z4791,Z7174,Z992⟩,⟨(R u32 Z1636 32),Z5145,(R Z7797 u116 116),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z5547,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6418,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R u112 (R u96 Z3309 96) 112),Z6430,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1005,Z4798,Z7180,Z1005⟩,⟨(R u32 Z1642 32),Z5150,(R Z7806 u116 116),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z5559,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z287,Z3488,Z6697,Z287⟩,⟨Z1149,Z4909,Z7308,Z1149⟩,⟨Z1948,Z5250,Z1948,Z1948⟩,⟨(R u50 Z2644 50),Z5743,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨(R Z511 u66 66),Z3680,Z6860,(R Z511 u66 66)⟩,⟨(R u89 Z1336 89),Z4978,Z7493,(R u89 Z1336 89)⟩,⟨Z2083,Z5339,Z2083,Z2083⟩,⟨Z2864,Z6046,Z2864,Z2864⟩⟩,⟨⟨(R Z718 u77 77),Z3878,Z7013,(R Z718 u77 77)⟩,⟨Z1501,Z5068,(R (R Z7651 u34 34) u98 98),Z1501⟩,⟨(R u48 Z2254 48),Z5436,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,Z6258,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3335,(R (R Z6534 u34 34) u98 98),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1042,Z4818,(R Z7200 u77 77),Z1042⟩,⟨Z1765,Z5173,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z5597,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3524,(R (R Z6754 u34 34) u98 98),(R Z326 u3 3)⟩,⟨Z1186,Z4926,(R (R Z7353 u34 34) u98 98),Z1186⟩,⟨Z1978,Z5269,Z1978,Z1978⟩,⟨(R u50 Z2745 50),Z5817,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z557,Z3724,Z6899,Z557⟩,⟨Z1378,Z5000,(R (R (R Z7525 u34 34) u98 98) u116 116),Z1378⟩,⟨Z2159,Z5366,Z2159,Z2159⟩,⟨Z2965,Z6106,Z2965,Z2965⟩⟩,⟨⟨(R Z771 u77 77),Z4740,Z7060,(R Z771 u77 77)⟩,⟨(R u32 Z1535 32),Z5087,Z7687,(R u32 Z1535 32)⟩,⟨Z2301,Z5464,Z2301,Z2301⟩,⟨(R Z3154 u121 121),(R (R (R Z6312 u34 34) u77 77) u98 98),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3392,(R (R Z6557 u34 34) u98 98),(R u67 Z173 67)⟩,⟨Z1100,Z4842,Z7231,Z1100⟩,⟨Z1827,Z5195,Z1827,Z1827⟩,⟨(R u48 Z2471 48),Z5625,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z391,Z3578,(R Z6790 u77 77),Z391⟩,⟨(R u32 Z1210 32),Z4942,(R (R (R Z7401 u34 34) u77 77) u98 98),(R u32 Z1210 32)⟩,⟨Z2014,Z5294,Z2014,Z2014⟩,⟨(R Z2785 u114 114),Z5883,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z617,Z3825,(R (R (R Z6936 u34 34) u77 77) u98 98),Z617⟩,⟨Z1411,Z5023,Z7545,Z1411⟩,⟨Z2198,Z5390,Z2198,Z2198⟩,⟨(R (R Z3020 u51 51) u57 57),Z6149,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z895,Z4760,(R Z7089 u116 116),Z895⟩,⟨(R u32 Z1576 32),Z5107,(R (R Z7750 u34 34) u98 98),(R u32 Z1576 32)⟩,⟨Z2329,Z5489,Z2329,Z2329⟩,⟨Z3193,Z6354,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3436,(R Z6606 u116 116),(R u1 Z213 1)⟩,⟨Z1128,Z4870,Z7269,Z1128⟩,⟨(R (R Z1897 u33 33) u53 53),Z5220,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z5687,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z472,Z3647,Z6827,Z472⟩,⟨(R u96 Z1247 96),Z4958,(R (R (R Z7445 u34 34) u77 77) u98 98),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z5317,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,(R (R Z5990 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨Z643,Z3861,Z6980,Z643⟩,⟨(R u96 Z1450 96),Z5046,(R (R (R Z7591 u34 34) u98 98) u116 116),(R u96 Z1450 96)⟩,⟨Z2228,Z5414,Z2228,Z2228⟩,⟨(R Z3049 u121 121),(R (R Z6194 u34 34) u98 98),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4779,(R (R Z7130 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z5132,(R (R Z7766 u34 34) u98 98),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z5531,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3250,Z6389,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3319,Z6446,(R u1 Z40 1)⟩,⟨Z1016,Z4802,Z7184,Z1016⟩,⟨(R u96 Z1646 96),Z5155,(R Z7819 u116 116),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z5565,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3501,Z6715,(R (R Z294 u66 66) u69 69)⟩,⟨Z1162,Z4913,(R Z7314 u116 116),Z1162⟩,⟨Z1958,Z5256,Z1958,Z1958⟩,⟨Z2648,Z5754,Z2648,Z2648⟩⟩,⟨⟨Z516,Z3699,(R Z6869 u116 116),Z516⟩,⟨(R u89 Z1340 89),Z4983,Z7498,(R u89 Z1340 89)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5344,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2870,(R (R Z6062 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z723,Z3882,Z7021,Z723⟩,⟨(R u89 Z1510 89),Z5072,Z7657,(R u89 Z1510 89)⟩,⟨(R u112 Z2269 112),Z5444,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6272 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z153,Z3351,(R (R Z6539 u34 34) u98 98),Z153⟩,⟨(R (R Z1067 u17 17) u53 53),Z4822,(R (R Z7205 u34 34) u98 98),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5179,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z5601,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3530,Z6761,(R Z350 u69 69)⟩,⟨Z1190,Z4930,(R (R Z7357 u34 34) u98 98),Z1190⟩,⟨Z1989,Z5274,Z1989,Z1989⟩,⟨Z2750,Z5827,Z2750,Z2750⟩⟩,⟨⟨Z573,Z3758,Z6905,Z573⟩,⟨(R Z1383 u25 25),Z5006,(R (R Z7529 u34 34) u98 98),(R Z1383 u25 25)⟩,⟨Z2166,Z5375,Z2166,Z2166⟩,⟨Z2988,Z6118,Z2988,Z2988⟩⟩,⟨⟨Z775,Z4744,Z7065,Z775⟩,⟨(R u96 Z1549 96),Z5092,(R (R Z7736 u34 34) u98 98),(R u96 Z1549 96)⟩,⟨Z2308,Z5472,Z2308,Z2308⟩,⟨Z3163,(R Z6322 u77 77),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z184,Z3397,(R (R Z6561 u34 34) u98 98),Z184⟩,⟨Z1105,Z4850,(R (R Z7250 u34 34) u98 98),Z1105⟩,⟨(R Z1844 u34 34),Z5199,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2476 112),Z5642,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z404,Z3608,(R Z6800 u116 116),Z404⟩,⟨(R u32 Z1218 32),Z4946,(R (R Z7405 u77 77) u116 116),(R u32 Z1218 32)⟩,⟨Z2018,Z5302,Z2018,Z2018⟩,⟨Z2797,(R (R Z5915 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z622,Z3829,(R Z6943 u77 77),Z622⟩,⟨(R u32 Z1419 32),Z5031,Z7557,(R u32 Z1419 32)⟩,⟨Z2205,Z5395,Z2205,Z2205⟩,⟨Z3031,Z6162,Z3031,Z3031⟩⟩,⟨⟨(R Z904 u17 17),Z4765,Z7094,(R Z904 u17 17)⟩,⟨(R u32 Z1580 32),Z5113,(R (R (R Z7754 u34 34) u98 98) u116 116),(R u32 Z1580 32)⟩,⟨Z2338,Z5502,Z2338,Z2338⟩,⟨Z3207,(R (R Z6363 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z256,Z3445,(R Z6629 u116 116),Z256⟩,⟨Z1133,Z4877,Z7277,Z1133⟩,⟨Z1911,Z5228,Z1911,Z1911⟩,⟨(R u50 (R u49 Z2531 49) 50),Z5704,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z480,Z3654,(R (R (R Z6842 u34 34) u98 98) u116 116),Z480⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4966,(R (R (R Z7449 u34 34) u77 77) u98 98),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z5321,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2830,Z6002,Z2830,Z2830⟩⟩,⟨⟨Z677,Z3866,(R (R (R Z6995 u34 34) u98 98) u116 116),Z677⟩,⟨(R u96 Z1457 96),Z5056,(R Z7599 u116 116),(R u96 Z1457 96)⟩,⟨Z2235,Z5420,Z2235,Z2235⟩,⟨Z3077,Z6204,Z3077,Z3077⟩⟩,⟨⟨(R u67 Z970 67),Z4783,(R (R Z7135 u34 34) u98 98),(R u67 Z970 67)⟩,⟨(R u32 Z1628 32),Z5138,Z7772,(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z5540,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3258,Z6402,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3323,Z6462,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1027,Z4806,(R Z7189 u77 77),Z1027⟩,⟨(R u96 Z1650 96),Z5160,(R Z7837 u116 116),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z5575,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3509,Z6728,(R Z299 u66 66)⟩,⟨Z1169,Z4917,Z7320,Z1169⟩,⟨Z1970,Z5261,Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z5768,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z3706,Z6878,Z524⟩,⟨Z1347,Z4991,Z7504,Z1347⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5353,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z2891 u116 116),Z6074,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z738,Z3886,Z7039,Z738⟩,⟨(R u32 Z1521 32),Z5077,Z7663,(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z5448,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3140,Z6286,Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z159,Z3372,(R (R (R Z6546 u34 34) u98 98) u116 116),Z159⟩,⟨Z1077,Z4828,Z7214,Z1077⟩,⟨Z1799,Z5184,Z1799,Z1799⟩,⟨(R u48 Z2460 48),Z5609,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z360,Z3542,Z6767,Z360⟩,⟨Z1197,Z4934,(R (R Z7361 u34 34) u98 98),Z1197⟩,⟨Z1995,Z5285,Z1995,Z1995⟩,⟨Z2768,Z5842,Z2768,Z2768⟩⟩,⟨⟨Z591,Z3762,(R Z6911 u116 116),Z591⟩,⟨(R u89 Z1390 89),Z5014,(R Z7533 u116 116),(R u89 Z1390 89)⟩,⟨(R Z2183 u98 98),Z5379,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6131 u34 34) u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4750,(R Z7074 u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),Z5097,(R (R Z7741 u34 34) u98 98),(R u96 Z1559 96)⟩,⟨Z2313,Z5476,Z2313,Z2313⟩,⟨Z3179,(R Z6334 u77 77),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3424,Z6574,(R u1 Z199 1)⟩,⟨Z1117,Z4859,(R (R Z7254 u34 34) u98 98),Z1117⟩,⟨(R (R Z1868 u98 98) u116 116),Z5203,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2481 112),Z5666,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z415 1),Z3616,(R (R Z6808 u34 34) u98 98),(R u1 Z415 1)⟩,⟨(R u96 Z1232 96),Z4950,(R Z7411 u77 77),(R u96 Z1232 96)⟩,⟨Z2026,Z5306,Z2026,Z2026⟩,⟨(R (R Z2813 u51 51) u53 53),Z5962,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z630,Z3852,(R (R Z6949 u34 34) u98 98),Z630⟩,⟨(R u32 Z1426 32),Z5035,Z7566,(R u32 Z1426 32)⟩,⟨Z2212,Z5401,Z2212,Z2212⟩,⟨Z3035,(R Z6176 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4770,Z7099,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1599 96),Z5118,(R (R (R Z7758 u34 34) u98 98) u116 116),(R u96 Z1599 96)⟩,⟨(R Z2346 u77 77),Z5514,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3222,Z6369,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z263,Z3454,Z6646,Z263⟩,⟨Z1139,Z4888,(R Z7295 u77 77),Z1139⟩,⟨(R (R Z1922 u69 69) u97 97),Z5234,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2615 113),Z5717,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,Z3665,(R (R Z6846 u34 34) u98 98),Z497⟩,⟨Z1321,Z4970,(R (R Z7455 u77 77) u116 116),Z1321⟩,⟨(R u112 Z2065 112),Z5328,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2834,Z6026,Z2834,Z2834⟩⟩,⟨⟨Z681,Z3870,(R (R Z6999 u34 34) u98 98),Z681⟩,⟨Z1476,Z5060,(R (R Z7643 u34 34) u98 98),Z1476⟩,⟨Z2240,Z5424,Z2240,Z2240⟩,⟨(R Z3100 u116 116),Z6230,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z984 u81 81),Z4788,(R Z7152 u116 116),(R Z984 u81 81)⟩,⟨(R u32 Z1633 32),Z5142,Z7779,(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),Z5544,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,(R (R Z6411 u34 34) u98 98),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3327,Z6478,(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1038 u116 116),Z4813,(R (R Z7196 u77 77) u116 116),(R Z1038 u116 116)⟩,⟨(R u96 Z1654 96),Z5168,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),Z5588,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z310,Z3515,(R Z6742 u116 116),Z310⟩,⟨Z1177,Z4922,(R (R Z7333 u34 34) u98 98),Z1177⟩,⟨Z1974,Z5265,Z1974,Z1974⟩,⟨(R u113 Z2724 113),Z5777,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z536 u3 3),Z3713,(R (R Z6891 u34 34) u98 98),(R Z536 u3 3)⟩,⟨Z1360,Z4995,Z7511,Z1360⟩,⟨Z2140,Z5361,Z2140,Z2140⟩,⟨Z2959,Z6086,Z2959,Z2959⟩⟩,⟨⟨Z742,Z4736,Z7055,Z742⟩,⟨(R u32 Z1531 32),Z5081,(R Z7674 u116 116),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z5456,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,(R Z6296 u77 77),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3385,(R (R Z6550 u34 34) u98 98),(R Z163 u3 3)⟩,⟨(R (R Z1093 u69 69) u81 81),Z4833,(R Z7221 u116 116),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1818,Z5190,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z5617,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z378,Z3568,Z6775,Z378⟩,⟨Z1201,Z4938,(R Z7377 u116 116),Z1201⟩,⟨Z2002,Z5290,Z2002,Z2002⟩,⟨Z2780,Z5852,Z2780,Z2780⟩⟩,⟨⟨Z612,Z3820,(R Z6926 u116 116),Z612⟩,⟨(R u89 Z1400 89),Z5018,Z7537,(R u89 Z1400 89)⟩,⟨(R Z2188 u98 98),Z5383,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3005,Z6138,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4754,(R Z7080 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1572,Z5103,(R (R Z7745 u34 34) u98 98),Z1572⟩,⟨Z2318,Z5482,Z2318,Z2318⟩,⟨Z3184,Z6349,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3430,Z6594,(R u1 Z206 1)⟩,⟨Z1124,Z4864,Z7258,Z1124⟩,⟨Z1873,Z5212,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z5679,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z459,Z3620,Z6817,Z459⟩,⟨(R u96 Z1241 96),Z4954,(R (R Z7428 u77 77) u116 116),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z5313,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2819,Z5975,Z2819,Z2819⟩⟩,⟨⟨Z637,Z3857,(R (R Z6972 u34 34) u98 98),Z637⟩,⟨(R u96 Z1440 96),Z5042,Z7577,(R u96 Z1440 96)⟩,⟨Z2219,Z5406,Z2219,Z2219⟩,⟨Z3045,Z6184,Z3045,Z3045⟩⟩,⟨⟨Z941,Z4775,(R Z7112 u116 116),Z941⟩,⟨(R u96 Z1603 96),Z5126,(R (R Z7762 u34 34) u98 98),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z5523,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,Z6374,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z268,Z3460,(R Z6670 u116 116),Z268⟩,⟨Z1143,Z4904,(R Z7302 u77 77),Z1143⟩,⟨Z1933,Z5239,Z1933,Z1933⟩,⟨(R u50 Z2639 50),Z5727,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3671,Z6851,(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1328 u25 25),Z4974,(R Z7488 u77 77),(R Z1328 u25 25)⟩,⟨(R u112 Z2073 112),Z5333,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2838,Z6036,Z2838,Z2838⟩⟩,⟨⟨Z694,Z3874,Z7006,Z694⟩,⟨(R Z1489 u25 25),Z5064,(R (R Z7647 u34 34) u98 98),(R Z1489 u25 25)⟩,⟨(R u48 Z2247 48),Z5432,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,Z6242,Z3105,Z3105⟩⟩,⟨⟨Z993,Z4792,Z7175,Z993⟩,⟨(R u32 Z1637 32),Z5146,Z7799,(R u32 Z1637 32)⟩,⟨(R u112 Z2388 112),Z5548,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6422,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36056 ok36056)
