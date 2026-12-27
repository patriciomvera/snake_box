import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 8855256906177794457646) (lf 15637749927) (lf 15637749927)) (node (lf 57729259987013) (lf 141304023040074) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 16778477594) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112161730035850) (lf 1144026468625399884) (lf 112161730035850) (lf 112161730035850)) (node (lf 131404458746023) (lf 7896125307828606435400) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 8781415869095107444750) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 1126030759867301926) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118208171532423) (lf 6862963500321660567580) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639145) (lf 1157552657113350158) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 93468420816916) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052860663447770) (lf 111063962566726) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 122606218076303) (lf 9297996769550045495326) (lf 122606218076303) (lf 122606218076303)) (node (lf 516153) (lf 1157518573862993958) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 108861718052886) (lf 6376087631) (lf 6376087631)) (lf 3424537))) (node (node (node (lf 1171591) (lf 3309929) (lf 1171591) (lf 1171591)) (node (lf 102816082665643) (lf 8855364992568851546158) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638012101) (lf 141304023318636) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 945863684893736996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697611) (lf 7895918111459421437968) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703057) (lf 9150666036628746534988) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 108861181181966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017710) (lf 945866983831322666) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7969822190145161576596) (lf 9150422815860589019164) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325099) (lf 115459526656020) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 8707773011286746021908) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 1062964974337228874) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 9371927861033094037534) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 17248337958) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1126029659281915926) (lf 14966972575) (lf 14966972575)) (lf 3309861))) (node (node (node (lf 11342651537) (lf 3424633) (lf 11342651537) (lf 11342651537)) (node (lf 11879686315) (lf 9371765743541136310324) (lf 11879686315) (lf 11879686315)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 137453047676964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187983) (lf 9372026932528314974224) (lf 1187983) (lf 1187983)) (node (lf 1523894) (lf 9372026971011221946454) (lf 1523894) (lf 1523894)) (node (lf 16174948553) (lf 8781713106670514438158) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 129753781469226) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 837756402579759242) (lf 7895963155152276619294) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 1157554856673509398) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 6125057705276382412822) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 1071986467780018284) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 9371864816135868874792) (lf 1368103) (lf 1368103)) (node (lf 1459212463588810756) (lf 17248370730) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2105565) (lf 1125991176642805786) (lf 2105565) (lf 2105565)) (lf 3309867))) (node (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 9298122883533751631926) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432133) (lf 945846091231035406) (lf 14027432133) (lf 14027432133)) (node (lf 139104127590605) (lf 8781532975879558823974) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136348821) (lf 9372026936926361485336) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 725162012908371982) (lf 3691307031) (lf 3691307031)) (node (lf 117112149942421) (lf 6125057704176870785044) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040439) (lf 1044950575425060932) (lf 1040439) (lf 1040439))) (node (node (lf 14832345237) (lf 7896017198347805163550) (lf 14832345237) (lf 14832345237)) (node (lf 4228309023) (lf 747687708901818404) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 7305676347593705472022) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 1035927981128999046) (lf 8043618180232095678508) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393167559) (lf 115462009790534) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 108861986488346) (lf 15638241477) (lf 15638241477)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 128105521160357) (lf 8043618181331607306286) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 141303217799278) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 8707610890496253411364) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 1144052856904466556) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 9150512912042392404040) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 7453367389375915655182) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058031) (lf 945863685296390186) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419859607) (lf 7600842270470639566876) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622745) (lf 10805690382) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 945863683819995156) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1144052309766652090) (lf 14094483526) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8191210140627843104918) (lf 9371864810638310735902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 1157533967026012198) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 8707773012386257649686) (lf 6376054815) (lf 6376054815)) (lf 3195163))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 837765199746654346) (lf 8855392014166615818286) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 141304023335022) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 7453376408669798318116) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198828687) (lf 7600842263873569800208) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 9372081008709192351820) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 8707773007988211138574) (lf 5436465169) (lf 5436465169)) (node (lf 9372022478413690945710) (lf 111062083518506) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50031738724379) (lf 8043699236229295472668) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550758555) (lf 747686058896179222) (lf 12550758555) (lf 12550758555)) (node (lf 16711885001) (lf 1044950572203835412) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824383) (lf 8781695125257353756746) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1315079681447624741) (lf 7600842277067709333544) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 1157532867782803498) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 6125057707475405668378) (lf 778321) (lf 778321)) (lf 3227943))) (node (node (node (lf 92369178460294) (lf 3539321) (lf 92369178460294) (lf 92369178460294)) (node (lf 130304812884139) (lf 9372080995515052818484) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249124504285802504266) (lf 8707538820807587446798) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1639371844329504812) (lf 130852890460196) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1450129) (lf 8043483061248158040088) (lf 1450129) (lf 1450129)) (node (lf 11363464596172608667668) (lf 9372081016405773746266) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 120410953392339) (lf 1126030758256689166) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107210014928) (lf 945864786552864836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981886983952621706) (lf 7895981169550786134046) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091067) (lf 137449759227926) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 945846091767906326) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195139) (lf 137454927102062) (lf 3195139) (lf 3195139))) (node (node (lf 1324083581899038726) (lf 8855401018067335692328) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 125908377215173) (lf 1157533969039278148) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777825) (lf 8560054946807259938842) (lf 1777825) (lf 1777825)) (lf 3506477))) (node (node (node (lf 11611021451) (lf 963877532305375248) (lf 11611021451) (lf 11611021451)) (node (lf 97318524510375) (lf 9372062982216054931510) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906611405) (lf 7231871352502177021966) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 108862791794726) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 116560313417877) (lf 6862900449926877265948) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819292327) (lf 747686058359308302) (lf 12819292327) (lf 12819292327)) (node (lf 8117540287063797563540) (lf 8781388850795878055956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136904835801273) (lf 137453047939140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696870935) (lf 7896026205547059920926) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325111) (lf 882795697723179044) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 8707628897198181531670) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 57727112241189) (lf 9150503889449974857772) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 1071965573770756166) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1062964971116003354) (lf 15369543845) (lf 15369543845)) (lf 3293509)))) (node (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 9150485876150976970798) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 1157554862176436328) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 7231889378995314442276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593097067841052678) (lf 6420169578360718196752) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8781505959233624260750) (lf 9372026963314640552008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439694991) (lf 8781532962685419290638) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 1126007670391210026) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107210772) (lf 8043600157037493141532) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 1157509776561881108) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7453376399873705295892) (lf 8120901717) (lf 8120901717)) (node (lf 1711438235534327868) (lf 1126027463479853126) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 270367) (lf 9150512888952648220702) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 141301338390566) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 1044950572338053142) (lf 14967070935) (lf 14967070935)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 9298122879135705120814) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181425459019851) (lf 7231790287708884205582) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846282987) (lf 108862657576996) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574581174410) (lf 7896026197850478526480) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879653521) (lf 9150666037728258162766) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1044950571801182222) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991999184976) (lf 1071972171444502570) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1270064576834273307) (lf 8043744272225569259548) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9224227824150619963546) (lf 882794047717539862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 137453047545876) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061708313116862) (lf 129755928952906) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 99517413531813) (lf 7379517376979811090472) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 1157536166317735978) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 8781388854094412939290) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408169))) (node (node (node (lf 109962438312080) (lf 3391869) (lf 109962438312080) (lf 109962438312080)) (node (lf 15906250925) (lf 9371846809433940754486) (lf 15906250925) (lf 15906250925)) (node (lf 14027432139) (lf 6051225688587089690638) (lf 14027432139) (lf 14027432139)) (node (lf 139104127639725) (lf 7305676356389798494246) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 7895918115857467949080) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 88520216551438) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 7231799298206673846292) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 108864805060676) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10478020867438799962132) (lf 7600842271570151194654) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12684992669) (lf 1157518573057687578) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 6272640665065582018582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 1126030764296487016) (lf 3260675) (lf 3260675))) (node (node (lf 96218610196615) (lf 9372062974519473537064) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878649893058) (lf 1157552660737228868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 1125993375666094106) (lf 1892581) (lf 1892581)) (lf 3359035))) (node (node (node (lf 13758734475) (lf 878304192522305566) (lf 13758734475) (lf 13758734475)) (node (lf 131403519221927) (lf 8043708259921224646714) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556295) (lf 91268994875406) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 14094221350) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 882794047180668942) (lf 3825655833) (lf 3825655833)) (node (lf 6376054807) (lf 91269397528596) (lf 6376054807) (lf 6376054807)) (node (lf 1153058409375531192) (lf 129755526299716) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696838159) (lf 9371765731446508404766) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 1157536165915082788) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 7305793441184017317910) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 97318121824421) (lf 9298086849239174463532) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486173319) (lf 141304023007302) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 8707908122574102265882) (lf 15638257831) (lf 15638257831)) (lf 3227975)))) (node (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 1342104577880981547) (lf 9371864819434403758126) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107132035269) (lf 141304023285864) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8781415881189735350308) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365063) (lf 6420178585559972954128) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702993) (lf 9298086866831360507980) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 945864782928986126) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773452463) (lf 8707755008982864412714) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393367) (lf 7600896313666168111132) (lf 12416393367) (lf 12416393367)) (node (lf 12685107371) (lf 765700457271476244) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 8781541973183208931348) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 130855172161606) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319071) (lf 9298122870339612098590) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 1071947981584711718) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 137453047562262) (lf 14967038159) (lf 14967038159)) (lf 3490079))) (node (node (node (lf 13490069639) (lf 3539313) (lf 13490069639) (lf 13490069639)) (node (lf 59926403964965) (lf 9372026949020989390894) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043708269824413548682) (lf 81373390077966) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250155) (lf 1126010968523489316) (lf 16846250155) (lf 16846250155))) (node (node (lf 1225005489071464462) (lf 9371864802941729341456) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12550856885) (lf 9372081009808703979598) (lf 12550856885) (lf 12550856885)) (node (lf 16174948559) (lf 137453047496718) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279994892218925104) (lf 8781695107665167712298) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120409073885339) (lf 9371927859933582409756) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 115459526672406) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 6272586621870053474326) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 1062977069502005352) (lf 1056889) (lf 1056889))) (node (node (lf 98967590600869) (lf 9371765736944066543656) (lf 98967590600869) (lf 98967590600869)) (node (lf 42336097181701) (lf 1157554858015686698) (lf 42336097181701) (lf 42336097181701)) (node (lf 2105567) (lf 7231871359099246788634) (lf 2105567) (lf 2105567)) (lf 3522857))) (node (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 15906349229) (lf 9371873831031705026614) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629963) (lf 84671925010446) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057823917) (lf 1125993376471400486) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 9371765728147973521432) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163456660) (lf 2105377) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530437) (lf 82473304375316) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523817047) (lf 8707773037675025088580) (lf 8523817047) (lf 8523817047))) (node (node (lf 12684861595) (lf 8855220868584682405918) (lf 12684861595) (lf 12684861595)) (node (lf 4228341815) (lf 1157552657918656538) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 8707610882799672016918) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 16779165806) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 9297942734051098345516) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 17248583748) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 107762474844186) (lf 1892547) (lf 1892547)) (lf 3408193))) (node (node (node (lf 13758734493) (lf 1144021519950659638) (lf 13758734493) (lf 13758734493)) (node (lf 131403384971431) (lf 9298140900131284402234) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 7453250295785603809294) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 8781713119864653971494) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291965446) (lf 9297870667660967264284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825541145) (lf 909815644944941070) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 7453250299084138692628) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067163835) (lf 945866985710370886) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 86441664369572614550765582) (lf 7822257243650597011486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 17248321572) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 107762206408726) (lf 16980353229) (lf 16980353229)) (lf 3227927)) (node (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1157555959674814538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166769830) (lf 129752707727386) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3490121))))) (node (node (node (node (node (lf 17314136068) (lf 3260747) (lf 17314136068) (lf 17314136068)) (node (lf 11879653541) (lf 9150404811357684154414) (lf 11879653541) (lf 11879653541)) (node (lf 57730333745221) (lf 141302815146088) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 7231871364596804927524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112161730035856) (lf 963883583041880142) (lf 112161730035856) (lf 112161730035856)) (node (lf 131403384938639) (lf 9150503904843137646664) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 93468018163726) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 16778575910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118209782210711) (lf 8043555121041219354652) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 1157554856136638478) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 1125993375263440916) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144052860663447738) (lf 1126010970805190726) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 122606218043535) (lf 9371783745845017919518) (lf 122606218043535) (lf 122606218043535)) (node (lf 516145) (lf 882796797234806822) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 1126008768560676886) (lf 8523604059) (lf 8523604059)) (lf 3473689))) (node (node (node (lf 1237127) (lf 3244397) (lf 1237127) (lf 1237127)) (node (lf 96218878664843) (lf 9150512897748741242926) (lf 96218878664843) (lf 96218878664843)) (node (lf 15638077641) (lf 15973228654) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 8781532974780047196196) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938911367) (lf 8043492064049366286352) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 9372026965513663807564) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 1126008768023805966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 8560199070791429079082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 10805739540) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 8781559987581718446100) (lf 14564368585) (lf 14564368585)) (node (lf 1153060608667254972) (lf 1071972173591986250) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 29140078370853) (lf 9372026940224896368670) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 137450094862374) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 130851950936086) (lf 17114587295) (lf 17114587295)) (lf 3326245))) (node (node (node (lf 13490135185) (lf 3449251) (lf 13490135185) (lf 13490135185)) (node (lf 130304007577771) (lf 8043618184630142189620) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 7453160223793056235534) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 127554355527716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879456911) (lf 9372080975723843518480) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 9372062999808240975958) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 129751902421006) (lf 14027399313) (lf 14027399313)) (node (lf 132507191877809) (lf 1126030760135737386) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981871590655615114) (lf 8043537107742221467678) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 1157555956185153558) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 6272631657866327261206) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 15839412332) (lf 2105585) (lf 2105585))) (node (node (lf 30239724216359) (lf 7896134297435675148328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463857246212) (lf 137450363297834) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810593) (lf 7231889373497756303386) (lf 1810593) (lf 1810593)) (lf 3326251))) (node (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 9371909859828724056118) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513101) (lf 90169483231246) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590573) (lf 107763280150566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 98966516727957) (lf 9372080980121890029592) (lf 98966516727957) (lf 98966516727957)) (node (lf 11437260579666835849238) (lf 725164211931660302) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311307415701) (lf 6272631656766815633428) (lf 119311307415701) (lf 119311307415701)) (node (lf 712759) (lf 1062964973934575684) (lf 712759) (lf 712759))) (node (node (lf 8117414157133615939732) (lf 8043591150937750011934) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228243487) (lf 1157516374705487908) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 7453250300183650320406) (lf 6241820701) (lf 6241820701)) (lf 3547567)) (node (node (lf 1035927981531652230) (lf 9150485875051465343020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 141301338652742) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241445) (lf 1126008768829112346) (lf 15638241445) (lf 15638241445)) (lf 3178821)))) (node (node (node (node (lf 13020250246) (lf 3457357) (lf 13020250246) (lf 13020250246)) (node (lf 15637749925) (lf 7600959373956556062766) (lf 15637749925) (lf 15637749925)) (node (lf 119310502125765) (lf 2105554) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404841) (lf 8781397866791225835556) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 7600743184681767469072) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 9371873840927309676616) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717255) (lf 945863683417341966) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 8560172049193664806954) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386017198214) (lf 8043564128240474112028) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16711622837) (lf 17248141326) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962077846) (lf 8560172037099036901396) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 137453047955526) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104910) (lf 7896134291938117009438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788214909369626001440) (lf 909818394999078950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 8781559988681230073878) (lf 8523604047) (lf 8523604047)) (lf 3244315))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064430763) (lf 9371900848231422787630) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1486237360290627659) (lf 2105594) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846266603) (lf 945864784405381156) (lf 16846266603) (lf 16846266603))) (node (node (lf 6420178585566483398790) (lf 7895990169053459496976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686313) (lf 8855401038958056620110) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 8781559984283183562766) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1126010968926142506) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 9371864809538799108124) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856939) (lf 1157516373765963798) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 1062964970713350164) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118554334) (lf 127556905664586) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1315075283132653572) (lf 7895990182247599030312) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9445588753034933305504) (lf 891806195512819754) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 6272631660065350516762) (lf 761937) (lf 761937)) (lf 3260711))) (node (node (node (lf 109961364504710) (lf 3187075) (lf 109961364504710) (lf 109961364504710)) (node (lf 15906218155) (lf 8043618185729653817398) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504260) (lf 8781325797102559870990) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873101) (lf 1126030759733084196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1712273) (lf 6420178589958019465240) (lf 1712273) (lf 1712273)) (node (lf 12416622757) (lf 9372063014101892137072) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 16778379278) (lf 117661972979906) (lf 117661972979906)) (node (lf 9445818464107210014896) (lf 8560181070686570725444) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 141304022614038) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 8781388851895389683734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 2048210) (lf 3219847) (lf 3219847))) (node (node (lf 1324087979945549830) (lf 9150548923247225389096) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 125908377247941) (lf 909834887673495620) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105553) (lf 8707628899397204787226) (lf 2105553) (lf 2105553)) (lf 3522861))) (node (node (node (lf 13758505099) (lf 878288799225069596) (lf 13758505099) (lf 13758505099)) (node (lf 97318524510351) (lf 9372080996614564446262) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 7453232281387094294542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 8781559997477323096102) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1237015) (lf 7379409283991684235292) (lf 1237015) (lf 1237015)) (node (lf 12819292311) (lf 1157516373229092878) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573217428) (lf 90169885884436) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140754200363224) (lf 8781695121958818873412) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 34636696870927) (lf 8043600158137004769310) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 891802896977936420) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8781415873493153955862) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 10920724719606218145828) (lf 9371864818334892130348) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127007083520135) (lf 1157555959406379078) (lf 127007083520135) (lf 127007083520135)) (node (lf 1062977070777794724) (lf 1071972170370760730) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342661)))) (node (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9371846805035894243374) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1157555961688080488) (lf 14027399367) (lf 14027399367)) (node (lf 128108474212521) (lf 7305676355290286866468) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105863934074886) (lf 6862891436130552741904) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719377) (lf 9372062992111659581512) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 107761669537806) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 7453376411968333201450) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573028833030774806) (lf 9371765730346996776988) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 34638576050203) (lf 738678859507204116) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 945864783331639316) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498287898684) (lf 8781713137456840015942) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270365) (lf 9371873817837565493278) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 1157552658723962918) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 1062964970847567894) (lf 14967070927) (lf 14967070927)) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9371909855430677545006) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 7305577264003856629774) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 945866983428669476) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574581174406) (lf 9150404794865009737744) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686377) (lf 9298239990318203011150) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 1062964970310696974) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184944) (lf 14094254122) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1270064576834289691) (lf 8855419025868775440412) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124077) (lf 891801246972297238) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1126029659147698196) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 1126029662771576906) (lf 2105473) (lf 2105473))) (node (node (lf 125905692598437) (lf 7896026211044618059816) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 115460130742314) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 90170288537626) (lf 1827037) (lf 1827037)) (lf 3424553))) (node (node (node (lf 1171595) (lf 3416479) (lf 1171595) (lf 1171595)) (node (lf 12684992677) (lf 9371864823832450269238) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849541) (lf 6125012664882062114830) (lf 121509793849541) (lf 121509793849541)) (node (lf 130307900154029) (lf 8560054953404329705510) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944596496389) (lf 8043492068447412797464) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148056213) (lf 91270270689318) (lf 12148056213) (lf 12148056213)) (node (lf 48933972254741) (lf 7305586274501646270484) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040505) (lf 1126008771647684676) (lf 1040505) (lf 1040505))) (node (node (lf 10478164998020239958042) (lf 7822203200455068467230) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 891801247240732698) (lf 16980091053) (lf 16980091053)) (node (lf 9224362949183415074970) (lf 7231871356900223533078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 16779116648) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 9372080988917983051816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276696404162) (lf 1157554859760517188) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925349) (lf 7305793443383040573466) (lf 1925349) (lf 1925349)) (lf 3473723))) (node (node (node (lf 11611119761) (lf 981891931754414110) (lf 11611119761) (lf 11611119761)) (node (lf 131403519221903) (lf 8043735281518988918842) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 1125991175837499406) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007367613317292) (lf 8707908129171172032550) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 1157532865903755278) (lf 8120639543) (lf 8120639543)) (node (lf 5839052823) (lf 1125991176240152596) (lf 5839052823) (lf 5839052823)) (node (lf 1153058409375531192) (lf 130855037943876) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 52228882882575) (lf 7379535385880762466334) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 1157552658589745188) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7453367393773962166294) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 101716168335525) (lf 9371873825534146887724) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466157489772093634) (lf 141301338685514) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 127553684439066) (lf 16040911047) (lf 16040911047)) (lf 3260743)))) (node (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 163830319906859) (lf 7822347324439237607470) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027399365) (lf 1157555961956515948) (lf 14027399365) (lf 14027399365)) (node (lf 136904835670185) (lf 93469494558756) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113809185431687) (lf 6862900443329807499280) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703085) (lf 9371873843126332932172) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 8560181040999756775438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407143362735) (lf 8781541985277836836906) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14563877015) (lf 7822257242551085383708) (lf 14563877015) (lf 14563877015)) (node (lf 12685107355) (lf 882794047583322132) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 108861583835156) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606910172) (lf 1126030762014785606) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319069) (lf 8855419026968287068190) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 1157555957258895398) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 127553416003606) (lf 17114587351) (lf 17114587351)) (lf 3178789))) (node (node (node (lf 11342651527) (lf 3252619) (lf 11342651527) (lf 11342651527)) (node (lf 11068532865974057410602) (lf 9298276001523035996206) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8634004080183119200394) (lf 6051207674188580175886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1044950573277577252) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090458612408334) (lf 7896134284241535614992) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12483739828) (lf 9372026969911710318676) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 8781695092272004923406) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107241) (lf 127554758180906) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 102815008776331) (lf 9372026939125384740892) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 141301338259478) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 7231817313704694988822) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 1071984268756762728) (lf 1056881) (lf 1056881))) (node (node (lf 125355869667493) (lf 7600959370658021179432) (lf 125355869667493) (lf 125355869667493)) (node (lf 46734412128261) (lf 1071950180607967274) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826977) (lf 945847191547985946) (lf 1826977) (lf 1826977)) (lf 3162411))) (node (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 9371900852629469298742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832738507) (lf 6125057700878335901710) (lf 14832738507) (lf 14832738507)) (node (lf 139104396091597) (lf 7453367402570055188518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339658901) (lf 8043618169236979400728) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 1319041) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1125982380146999316) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817015) (lf 8781560013969997512772) (lf 8523817015) (lf 8523817015))) (node (node (lf 14832345243) (lf 9150368773764572102686) (lf 14832345243) (lf 14832345243)) (node (lf 4228341807) (lf 10805788698) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 91269531746326) (lf 6241869901) (lf 6241869901)) (lf 3416479)) (node (node (lf 819750800968704134) (lf 9371729710346070769708) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468216364308684806) (lf 141304022990916) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1925315) (lf 1126007669317468186) (lf 1925315) (lf 1925315)) (lf 3473729))) (node (node (node (lf 94568470151306) (lf 963877535123947578) (lf 94568470151306) (lf 94568470151306)) (node (lf 105015105904783) (lf 9371927876426256826426) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104501263) (lf 945849389765967886) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856700463) (lf 129753513033766) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301511) (lf 9371657643955939688476) (lf 87421443301511) (lf 87421443301511)) (node (lf 8120639529) (lf 1157536164438687758) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 945849390168621076) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 8560199086184591867974) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421577519247) (lf 8043618172535514284062) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 137449960644644) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1126007669049032726) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 128104984289447) (lf 7600869301964008489006) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 13557309514) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1126029659550351386) (lf 1908841) (lf 1908841)) (lf 3539273))))) (node (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 9371765740242601426990) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098593321030) (lf 141303083581548) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1621361844068098088) (lf 7453232293481722200100) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1171471) (lf 1080981571400237142) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 9371864833728054919240) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 1125993374860787726) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090799) (lf 7305793452179133595690) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 819742003801809030) (lf 9297933718055750565916) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622839) (lf 1071945231530573838) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 7305793440084505690132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663316666) (lf 1062964974068793414) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7010483411371519295630) (lf 8043681222930297585694) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499769) (lf 1157532867514368038) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 945866982489145366) (lf 6376087583) (lf 6376087583)) (lf 3490073))) (node (node (node (lf 1368199) (lf 3211631) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 9298086850338686091310) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769540) (lf 17248927854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 107763145932836) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955783) (lf 9150341744470226436112) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702697) (lf 9298276018015710412876) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 945866981952274446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762365821102) (lf 8707773023381373927466) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 9371783744745506291740) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 17248190484) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 111060607123476) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002892771967038) (lf 14094516298) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 24741763391493) (lf 9372080983420424912926) (lf 24741763391493) (lf 24741763391493)) (node (lf 1450145) (lf 141304022745126) (lf 1450145) (lf 1450145)) (node (lf 9371950412022486253726) (lf 1126030758793560086) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162407))) (node (node (node (lf 13490266257) (lf 3473785) (lf 13490266257) (lf 13490266257)) (node (lf 11611234469) (lf 9371864822732938641460) (lf 11611234469) (lf 11611234469)) (node (lf 51132458688581) (lf 945838394649526286) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 1126027461198151716) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11879456911) (lf 5829873772398985314328) (lf 11879456911) (lf 11879456911)) (node (lf 1387141674337476644) (lf 9372081014206750490710) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948497) (lf 1126029658745045006) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 16778608682) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 981886983952629915) (lf 9150341752166807830558) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 10805755926) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 7231862349700968775702) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 137454792884332) (lf 3162371) (lf 3162371))) (node (node (lf 10846928735012546469894) (lf 8855364989270316662824) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 117111747322053) (lf 141304022777898) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 7305676349792728727578) (lf 1777873) (lf 1777873)) (lf 3391789))) (node (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 9150666024534118629430) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 1125990076325855246) (lf 14832738501) (lf 14832738501)) (node (lf 130307497500845) (lf 1126007670122774566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 116558702772373) (lf 6346391615862070296604) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639143) (lf 738678859104550926) (lf 12416639143) (lf 12416639143)) (node (lf 121510330671253) (lf 7453223277486374420500) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523538487) (lf 1071972173189333060) (lf 8523538487) (lf 8523538487))) (node (node (lf 1302559) (lf 6863008537417445982238) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 765702107411333156) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 945849390302838806) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 1384489) (lf 7600977387255553949740) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 1157552660871446598) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676933) (lf 111061009776666) (lf 15906676933) (lf 15906676933)) (lf 3195205)))) (node (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 15637815465) (lf 7896107279136445759534) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147973) (lf 16778936481) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 91270471270436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 7895891089861657165840) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 8855401035659521736776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 8560172033800502018062) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 8781532978078582079530) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419851398) (lf 6862999529118679597084) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416524441) (lf 137449759162382) (lf 12416524441) (lf 12416524441)) (node (lf 999917328870719638) (lf 8707745989688981749780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711438235534458972) (lf 8781695123058330501190) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 8191210140627843072142) (lf 8043708244528061857822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 1157536166049300518) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 111060741341206) (lf 6375989279) (lf 6375989279)) (lf 3277083))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 8855401021365870575662) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181424653697099) (lf 6051198666989325418510) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906726091) (lf 8560181053094384680996) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600770206283894702214) (lf 8855220860888101011472) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 9150548944137946316878) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 111060204470286) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 1044950573680230442) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1270046982769180699) (lf 8043708243428550230044) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16845856923) (lf 765700457405693974) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 1071972169968107540) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 1126027463748288586) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1315079681179164676) (lf 8855220874082240544808) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1614019) (lf 1157533967294447658) (lf 1614019) (lf 1614019)) (node (lf 729169) (lf 7305649328194964455450) (lf 729169) (lf 729169)) (lf 3309863))) (node (node (node (lf 109962438246534) (lf 3219847) (lf 109962438246534) (lf 109962438246534)) (node (lf 11879686309) (lf 8855337975369133785142) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082885) (lf 82472901722126) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 16778559524) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14027202705) (lf 6862900447727854010392) (lf 14027202705) (lf 14027202705)) (node (lf 12416622741) (lf 9372081028500401651824) (lf 12416622741) (lf 12416622741)) (node (lf 119860996235458) (lf 6051207677487115059220) (lf 119860996235458) (lf 119860996235458)) (node (lf 9445818464107209818288) (lf 8707755023276515573828) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 33537051025429) (lf 6715398556030482104350) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 747686059164614682) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 90170020102166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 129757942218856) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348203014) (lf 9371909852132142661672) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8412670172896167502018) (lf 1157536168062566468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1712289) (lf 8781415875692177211418) (lf 1712289) (lf 1712289)) (lf 3391797))) (node (node (node (lf 11611119755) (lf 878304192388087836) (lf 11611119755) (lf 11611119755)) (node (lf 131403519221931) (lf 8043699252721969889338) (lf 131403519221931) (lf 131403519221931)) (node (lf 1695823) (lf 8560036925811680657422) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 111061815083046) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650343447) (lf 7526983236581629083676) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290327) (lf 765700456868823054) (lf 12282290327) (lf 12282290327)) (node (lf 990910679573102740) (lf 7231871355800711905300) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754200363192) (lf 127556503011396) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 52228882915343) (lf 9150404802561591132190) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1157533966891794468) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 93468555034646) (lf 14832853197) (lf 14832853197)) (lf 3408145)) (node (node (lf 10920940896786848227366) (lf 8855364991469339918380) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 127008023109831) (lf 13288874054) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 14094123034) (lf 16040927463) (lf 16040927463)) (lf 3162439)))) (node (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 32438747504683) (lf 8855355985369596788782) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906183) (lf 17248878696) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 7453250307880231714852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593105864873598982) (lf 7600761199080276983824) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7583703087) (lf 9372081006510169096264) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491847) (lf 1126007668512161806) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407411798191) (lf 945864784808034346) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10330573028833030774804) (lf 7379535384781250838556) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11584834534455803985946) (lf 747686058761961492) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901705) (lf 8560181044298291658772) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498287898684) (lf 129755660517446) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 270361) (lf 8043744273325080887326) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 1062940782329954342) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 1071972170102325270) (lf 17114587355) (lf 17114587355)) (lf 3490077))) (node (node (node (lf 10268844167) (lf 3482023) (lf 10268844167) (lf 10268844167)) (node (lf 26941055131685) (lf 9150666020136072118318) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 7453151216593801478158) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943787) (lf 8781559996377811468324) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842271574514024582) (lf 9371765723749927010320) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686353) (lf 9298276019115222040654) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 1071972169565454350) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991998988336) (lf 137453047726122) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421711769739) (lf 9150566931048665137180) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094124061) (lf 909815645481811990) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 130851816718356) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 1126030762283221066) (lf 1056895) (lf 1056895))) (node (node (lf 125906229469349) (lf 8855256902879259574312) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 141301338423338) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 1125990077131161626) (lf 1827033) (lf 1827033)) (lf 3457321))) (node (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 130304812884133) (lf 7896134305132256542774) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 7231817309306648477710) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 8707628905994274553894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 9297870665461944008728) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 141302814277665) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 7453160227091591118868) (lf 51132995510293) (lf 51132995510293)) (node (lf 991319) (lf 945866985576153156) (lf 991319) (lf 991319))) (node (node (lf 10478164998020239958036) (lf 7895990176750040891422) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091037) (lf 909815645750247450) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956382669815962) (lf 7453232285785140805654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163))) (node (node (lf 127004935774343) (lf 7600842279266732589100) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276964839618) (lf 1157555959272161348) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876163) (lf 945863684222648346) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 13758603409) (lf 963877534184423468) (lf 13758603409) (lf 13758603409)) (node (lf 105015105904807) (lf 8855419042361449857082) (lf 105015105904807) (lf 105015105904807)) (node (lf 61029271330891) (lf 7231889366900686536718) (lf 61029271330891) (lf 61029271330891)) (node (lf 1957999) (lf 127554489745446) (lf 1957999) (lf 1957999))) (node (node (lf 10256632915856673923078) (lf 8855148809891132719132) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825639449) (lf 891801246435426318) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 7231889370199221420052) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 1126030761880567876) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52231030431767) (lf 7527109338470707314718) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325175) (lf 1071946882073083940) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 945863683954212886) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 11342766245) (lf 9150666019036560490540) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1157552661139882058) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 1126027460527063066) (lf 16040911015) (lf 16040911015)) (lf 3293511)))) (node (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 163831125213227) (lf 7896134300734210031662) (lf 163831125213227) (lf 163831125213227)) (node (lf 128107668906181) (lf 17248911468) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 1125993376337182756) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938927759) (lf 7600770206279531741200) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 9371900864724097204300) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 8707754993589701623822) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773255855) (lf 108863060230186) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393365) (lf 8043618171436002656284) (lf 12416393365) (lf 12416393365)) (node (lf 16845873339) (lf 891801246838079508) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1126008768426459156) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606910140) (lf 16778838086) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1319065) (lf 9150566932148176764958) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 11141390374) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 1126027460258627606) (lf 14967038111) (lf 14967038111)) (lf 3195173))) (node (node (node (lf 13490135175) (lf 3375481) (lf 13490135175) (lf 13490135175)) (node (lf 11068532865974057410596) (lf 9372062977818008420398) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8634058123378647646346) (lf 6272568603073497448462) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234301610) (lf 1071972171041849380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090458612408334) (lf 8855364976076177129488) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1491124) (lf 9372081013107238862932) (lf 1491124) (lf 1491124)) (node (lf 14027432137) (lf 127552879132686) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107217) (lf 1126027461600804906) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073901723) (lf 9372080982320913285148) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 1044923634303172630) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 8707556839604143472662) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 15570976872) (lf 2105599) (lf 2105599))) (node (node (lf 125356406538405) (lf 7896107275837910876200) (lf 125356406538405) (lf 125356406538405)) (node (lf 1459212463857270853) (lf 1157555957527330858) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 8707610884998695272474) (lf 1810649) (lf 1810649)) (lf 3195179))) (node (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 8855401025763917086774) (lf 1433647) (lf 1433647)) (node (lf 15906480331) (lf 7231862345302922264590) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 945863685027954726) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 9371864807339775852568) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655831) (lf 725160913396727822) (lf 3825655831) (lf 3825655831)) (node (lf 121510330785989) (lf 7305604288900155785236) (lf 121510330785989) (lf 121510330785989)) (node (lf 8120885303) (lf 111063828348996) (lf 8120885303) (lf 8120885303))) (node (node (lf 121508719730843) (lf 9371729702649489375262) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 17248239642) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 1125991176374370326) (lf 8389369947) (lf 8389369947)) (lf 3449251)) (node (node (lf 1035927981531660455) (lf 7896026213243641315372) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762355195910) (lf 909835987185123398) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 128658297356482) (lf 945864783734292506) (lf 128658297356482) (lf 128658297356482)) (lf 3506497))) (node (node (node (lf 112160656195722) (lf 981891933633462330) (lf 112160656195722) (lf 112160656195722)) (node (lf 131404458746027) (lf 9372026955618059157562) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197523471) (lf 8560054940210190172174) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 1126029660355657766) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782161559) (lf 6862945485923151052828) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 115459526606862) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 8560054943508725055508) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578660539) (lf 8707773038774536716358) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076311) (lf 8855274911780210950174) (lf 122606218076311) (lf 122606218076311)) (node (lf 9371806279240076607646) (lf 141304022728740) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 945864783465857046) (lf 16980353181) (lf 16980353181)) (lf 3326231)) (node (node (lf 12416524455) (lf 7600878309163263246382) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 17248632906) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 130852219371546) (lf 66528037642313) (lf 66528037642313)) (lf 3162443))))) (node (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 7600896323561772761134) (lf 12416524453) (lf 12416524453)) (node (lf 12101532535098593321028) (lf 130855977885806) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621357445551554600) (lf 945847192219074596) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 25840603766799) (lf 1144046259834699888) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 8855365006862502707272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 7305793436785970806798) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 7453367404769078444074) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963857191877664902) (lf 6862972507520915324956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622761) (lf 1157555955648282638) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 7453367392674450538516) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1135045110511911098) (lf 1071972173323550790) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8191075032088930599054) (lf 8043699237328807100446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499761) (lf 891803996489564198) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 8560199059796312801302) (lf 8523604055) (lf 8523604055)) (lf 3522841))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (node (lf 102816082649227) (lf 9371873826633658515502) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663051) (lf 137454926700654) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 1126007669988556836) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198697607) (lf 6715398548333900709904) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702673) (lf 9372062994310682837068) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 8560199055398266290190) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 8781559999676346351658) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50029859676187) (lf 8043681221830785957916) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 137449759211540) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 1126010967449747476) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824415) (lf 137453047988298) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 29139809902597) (lf 7379481348182792060968) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105521) (lf 882798996258062378) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 16778444822) (lf 778333) (lf 778333)) (lf 3211559))) (node (node (node (lf 13490266265) (lf 3506553) (lf 13490266265) (lf 13490266265)) (node (lf 130303739125925) (lf 9372026952319524274228) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 8559964868217642598414) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 129753378816036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14026940559) (lf 6862891440528599253016) (lf 14026940559) (lf 14026940559)) (node (lf 1387141674337476628) (lf 9372026973210245202010) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8855378520966094717072) (lf 130851414065166) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057660081) (lf 7453376426261984362564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983818403978) (lf 6862963501421172195358) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107357) (lf 17248206870) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 7453223278585886048278) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 15973630062) (lf 3187075) (lf 3187075))) (node (node (lf 1324087980348211239) (lf 9150512894450206359592) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840344261) (lf 891820489163980868) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 945849390571274266) (lf 2105561) (lf 2105561)) (lf 3457325))) (node (node (node (lf 10537279627) (lf 3539327) (lf 10537279627) (lf 10537279627)) (node (lf 61026049777679) (lf 9372026953419035902006) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 6272640660667535507470) (lf 15906480325) (lf 15906480325)) (node (lf 139104127393965) (lf 8781541983078813581350) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313385109) (lf 6420178592157042720796) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416639127) (lf 1157515273717448718) (lf 12416639127) (lf 12416639127)) (node (lf 990910679573217476) (lf 945846091633688596) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872528070709319761976) (lf 14094467140) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 17044242358287) (lf 7600878300367170224158) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 1157518573728776228) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 8560054944608236683286) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 31338833174565) (lf 8855355984270085161004) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1157554859894734918) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1044950572606488602) (lf 15906676901) (lf 15906676901)) (lf 3227973)))) (node (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 8855337970971087274030) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 17249026258) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 1125991177313894436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448981879765196806) (lf 5829873768000938803216) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959783715618958) (lf 9150548940839411433544) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491851) (lf 8707745986390446866446) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 107763548586026) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 6863008536317934354460) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 141304022548494) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 107762072190996) (lf 8120901719) (lf 8120901719)) (node (lf 1711438235534458940) (lf 127556637229126) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 1318945) (lf 8855364983772758523934) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 115459862306854) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 1126010967583965206) (lf 8523603999) (lf 8523603999)) (lf 3293467))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578930204810) (lf 9150548926545760272430) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181425459003467) (lf 6272559595874242691086) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726059) (lf 8781541981979301953572) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 9371729694952907980816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686381) (lf 9371909873022863589454) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1126010967047094286) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 1062964972189745194) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1270064574955225115) (lf 8043735265026314502172) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001260044443) (lf 1157518572789252118) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909840411) (lf 14094073876) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 8781713139655863271498) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1315079681447600132) (lf 9150368779262130241576) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1630403) (lf 909820594022334506) (lf 1630403) (lf 1630403)) (node (lf 1056849) (lf 945846092036341786) (lf 1056849) (lf 1056849)) (lf 3326247))) (node (node (node (lf 109962438312070) (lf 3375485) (lf 109962438312070) (lf 109962438312070)) (node (lf 130304007577765) (lf 9150485880549023481910) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1125982379744346126) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 7231889380094826070054) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14027202705) (lf 7600770210677578252312) (lf 14027202705) (lf 14027202705)) (node (lf 12685058213) (lf 9372081032898448162936) (lf 12685058213) (lf 12685058213)) (node (lf 119861130453186) (lf 6272568606372032331796) (lf 119861130453186) (lf 119861130453186)) (node (lf 9445818464106941382832) (lf 8781541999571487998020) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 51129237069845) (lf 6862972508620426952734) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 1157516374034399258) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 1125990076862726166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 1126029664784842856) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 9372026945722454507560) (lf 100617059377319) (lf 100617059377319)) (node (lf 954875284611965122) (lf 115461875572804) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9445732885817342951584) (lf 93468823470106) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359031))) (node (node (node (lf 13758603403) (lf 981891931620196380) (lf 13758603403) (lf 13758603403)) (node (lf 97318524477583) (lf 9371864826031473524794) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139599) (lf 8707610878401625505806) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368015970476) (lf 1126010968657707046) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47830836387863) (lf 7600770212876601507868) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096552431766) (lf 1157518572252381198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 7453232284685629177876) (lf 1761367) (lf 1761367)) (node (lf 140754200232120) (lf 8781713136357328388164) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 52231030431771) (lf 9297978755151535980574) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 909817295487451172) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 1125993375397658646) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 10920940896786848227364) (lf 9150512896649229615148) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 118211393151111) (lf 17248600134) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 137453047595034) (lf 15638257863) (lf 15638257863)) (lf 3211591)))) (node (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 1342104577880981547) (lf 9150503890549486485550) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15638012103) (lf 137454524047464) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 945849391242362916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 87420906365067) (lf 8043483056850111528976) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288703017) (lf 8855365009061525962828) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 7453376396575170412558) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 8560181056392919564330) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893333) (lf 7527109337371195686940) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371881811994) (lf 1157516373631746068) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973286937) (lf 8707754996888236507156) (lf 5973286937) (lf 5973286937)) (node (lf 139105067180253) (lf 1126029662503141446) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270353) (lf 9150548917749667250206) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 1157554857747251238) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 14094090262) (lf 14967070879) (lf 14967070879)) (lf 3473695))) (node (node (node (lf 11342585991) (lf 3506545) (lf 11342585991) (lf 11342585991)) (node (lf 33538124898341) (lf 9298239972726016966702) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478226456770) (lf 945837295137882126) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 111061680865316) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 8043618164838932889616) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 9372062995410194464846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 14094024718) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 8707908131370195288106) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102815008792731) (lf 9298140883638609985564) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107771) (lf 1157536164975558678) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 16778428436) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 16778870858) (lf 1056893) (lf 1056893))) (node (node (lf 125906229502117) (lf 9150404808059149271080) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 1157552658992398378) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 6272640667264605274138) (lf 1827025) (lf 1827025)) (lf 3506473))) (node (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 15906218149) (lf 9150512902146787754038) (lf 15906218149) (lf 15906218149)) (node (lf 13758980293) (lf 945840593672814606) (lf 13758980293) (lf 13758980293)) (node (lf 132507057823949) (lf 93469628776486) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190542357) (lf 7600842268271616311320) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 141303082745889) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531274456747122708) (lf 945838395052179476) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 991287) (lf 8560199085085080240196) (lf 991287) (lf 991287))) (node (node (lf 10537361557) (lf 8043564129339985739806) (lf 10537361557) (lf 10537361557)) (node (lf 9298010295745849426076) (lf 1157536165243994138) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810525) (lf 8560036930209727168534) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 16779149420) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 8855220876281263800364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 13154656324) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8781532969282489057306) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 13758734481) (lf 963877534318641198) (lf 13758734481) (lf 13758734481)) (node (lf 96218744414351) (lf 9150566947541339553850) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104534031) (lf 7305676343195658960910) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 1126027461332369446) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256777031044749778950) (lf 9150296715071022415900) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639541) (lf 1157533965415399438) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 7305676346494193844244) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 16778821700) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 86441664369572614550798358) (lf 7600896314765679738910) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 11007172644) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 8560172038198548529174) (lf 14832803997) (lf 14832803997)) (lf 3211543)) (node (node (lf 128104447402149) (lf 9372026947921477763116) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 1071967772794011722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 8781713113267584204826) (lf 15503777959) (lf 15503777959)) (lf 3342663)))) (node (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 163831125229611) (lf 8043708253324154880046) (lf 163831125229611) (lf 163831125229611)) (node (lf 14564270277) (lf 137454792482924) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063144) (lf 7453367401470543560740) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198713999) (lf 7822131135164449013776) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 9371927886321861476428) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 8781541969884674048014) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017742) (lf 1126008769902854186) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14564139161) (lf 8855274910680699322396) (lf 14564139161) (lf 14564139161)) (node (lf 138001394393243) (lf 909815645347594260) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 8560199058696801173524) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 1044950575827714122) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 9298140884738121613342) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 11141128230) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 129752439291926) (lf 17114587343) (lf 17114587343)) (lf 3227941))) (node (node (node (lf 13490266247) (lf 3408249) (lf 13490266247) (lf 13490266247)) (node (lf 97318390292645) (lf 9372080992216517935150) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 7231799294908138962958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 14094204964) (lf 1941613) (lf 1941613))) (node (node (lf 1225023082331373585) (lf 9371873810140984098832) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1523892) (lf 9150666042126304673878) (lf 1523892) (lf 1523892)) (node (lf 16174948557) (lf 1126027459721756686) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 8781713122063677227050) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073868939) (lf 6862945487022662680606) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 1157552657650221078) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 84672461881366) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 137454524448872) (lf 2105597) (lf 2105597))) (node (node (lf 125356406571173) (lf 9371846801737359360040) (lf 125356406571173) (lf 125356406571173)) (node (lf 1459208065542299652) (lf 11409825834) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810641) (lf 91269800181786) (lf 1810641) (lf 1810641)) (lf 3244331))) (node (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 9150548930943806783542) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 7453223274187839537166) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 8707745999584586399782) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136316053) (lf 7896134288639582126104) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 1157506477624295438) (lf 4228309015) (lf 4228309015)) (node (lf 121510330785941) (lf 84672327663636) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040471) (lf 1126010970670972996) (lf 1040471) (lf 1040471))) (node (node (lf 12684861589) (lf 7600869293167915466782) (lf 12684861589) (lf 12684861589)) (node (lf 8523341883) (lf 141304022646810) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 7231889371298733047830) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 1035923583082487942) (lf 9371765739143089799212) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757849094) (lf 1157536168196784198) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15906709733) (lf 8707755000186771390490) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 112161729937546) (lf 918844288233209928) (lf 112161729937546) (lf 112161729937546)) (node (lf 131403384971407) (lf 7600977402648716738632) (lf 131403384971407) (lf 131403384971407)) (node (lf 61029271330831) (lf 8707628892800135020558) (lf 61029271330831) (lf 61029271330831)) (node (lf 1648379043718479918) (lf 130853024677926) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 100615985488007) (lf 8043537106642709839900) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 141301338193934) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 8781415872393642328084) (lf 118211661586583) (lf 118211661586583)) (node (lf 138004481663163) (lf 8781560015069509140550) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 105014032031887) (lf 9150422816960100646942) (lf 105014032031887) (lf 105014032031887)) (node (lf 516157) (lf 765703206922960934) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 8781541974282720559126) (lf 6376087639) (lf 6376087639)) (lf 3408153)) (node (node (lf 128105521160359) (lf 7896026214343152943150) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 137452510781514) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 1126030759061995546) (lf 66528037642281) (lf 66528037642281)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p34756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c36850758ad615b41ea507388661272838c8cf010e235a837c7d9071541b61b882c0a0d71ab433f5067896e419c2e743d3875a0f4a3ebc7d7071541a61b9836d0581419e205849ca0cb127425186330d41418e02a807aa0c31d8c40e4b178eba21020a8cb1702a1417e183905d86020af242fc6330bb9203e429880e90331d8440c85b090bb16d424e480d903620323ebc7d710be21723bbc84d0eed1e2e41d878aa0b717841e9505984ea08c282bc5f70bb9415619282e90581414e30d86f2a0a318ac336504f868a0afa5bdcb7b16fa0eaa826c3c509cd412e31c85dca093177c2ee504786960aac1d550458bce17a4235418583320612821c62b0bb9410623983da962f1e541c587610fb92c5658a8b17075540fe5bf8b81075540f63189024a0771cfc2bc8722a07311042175037888210b281ac2d301c52d062168b41043940ce2f285dca0630dac198502f88e63b22816c19906da06123b3c767109a1ffa815c095205340843f850279ece1ffa812c5f30bb9404e1a09012a04702543d4902190761da280fc2c1057e0dd480ec2ff05dd406e1d8863b087d1d2e3f7874b0ffe10b280cc63920311f4642f87d0a0130ecc8045019865608c280bc6310bb91d3e3b4874f0f5207221f9c3af07e5405616d8ff8a0271cdc2b4838b02aa1f64808c8530f21403e39d86b7201b0e2c41988350fb5402e12b81bea0131384266500790a620ba802c3ad081a0fca801c057048a01ea800cb41085d3ffe7d287bc9ffb3e947fdc7bd04353fe618882c08f571eac3bdc8290ef53f86131826715dd1d1e0e087430e7e1cf42e085b9074e0e543a386310e021c0c1958fe10d3e1a8414380a1014e124c2a683b300153fde7e583da8feb20443fa4ff59f5610c27f9cfe5043d1d363a680029fd3098410f4fc980a63f227f1c02101593f863a386310e7e1cf47f185ed1fc21c0c18887430e8230547f486a504ba3fcc10f87bd0e961e9c3f781cd03923fd47fb86010dc22b2a7fbcfe11fc61d1c318873f0e7a1c0c18887431fd21a9412e8ff3043e1ef43a587ef0f4e073437183dc9feb1b7430183dc9fe71d1c318873f0e7a1c0c1958bc09fe31e6c3d24fef9f521e2a7f4cfe90b721d1c2f985cb093a3fb62ec8f7c9fd700a47bc4f9d8e861d047ce47c380be3dea3acc7590f853fa63a386310e7e1cf47f3c7010a86302a7f1cfe30e8d3f963e0875580061d4e3aa87529fc31d1c00f8fe11fc717cc5f74fe1803e1d1c318873f0e7a1c0c19583110e0214b40e08743074e0e5434f86a108da09741438493092e2f7c5d68fdf88623f765a0821e9fb73e541ed4fd98eb21eba7ebc7af07be3f563ac87f68f13059c09980950f123f4e42687669fa3172c2dc8543093a3f3e27f803102193f3600f87430e82187430f83fd03ca0f6c0e48fcb8fea20443d64fc987663dea7e3c7430e8218043018a649f3b18043018abe900320ec40047478e7e1cf43a38f9d0e013f1600881ae9f8700443dfc7bf03561d3c3cf47a38eb21e8a7cecf9d18153ec63a1873f1f613f061d8845707a93efe02c845701013ef60d78fbb8f361eea7dbc7430e7e3eda7c0c0031f0206ba7dcc02300153ede123866a9f6b007c0e54fb384c6086a7d8c4550cd13ebe00b826703993e763a3873f0e7a150c381832b1f393eb620083da90970364592479b90961e6a7d5c00310023ea641d874c9f3b3e746124fa78182008402980ae9f4b3d9c0e44f9d862214b47ce4fa38dca28f27d0c6dd156d3e7e00881aa9f3b2f047ce83b31ebe2ff43e08755100a10c423c8b0b1403014c5004f9d97de2f047af8bfd0f8211c47c4ca31086127663a1873f1f1227627b8cf91077d2d063e08a3190222012500c02d00151f8e5bc81e918291d1e39f873d0c5618dc31c8f710e0a2ff42e085b90a9a14b40e08395074e0a242ed85d70ba61d0c3a08a311772306c1318a0108621ff43ff87470e961f8c3d388250cfe0b0416d81cd038e0004009801b003e07945a08be70c3e13fc60884cb07f21804268840f07822f4a500c1c10e861cf41d1839508da11e42388b0317ce00b41fd84ff16820bbc1708a010cee2812518ca3117813e6e2388f9988623e5e1ef8f959eea1ffa7c9c42f07863e463fe8f8f90961f8a518cbfd03820e541d38289146230927c6c2db058128c62e085b90a9a14b451882c09f1708cc10d4a3184c63e2c3a588250f4e176c2eb81c107460e5416d81cd0026005c00f82ef1462086c3e08755100a10c42368f8d09fe0fea518c5db0bae1d0439f8f8d09fe0fec23686810cfe190c51886d914753e367bf8af69f171ef43ff821b085e3e263a1873f0c8a191c51b49d993b219044eb4f718c7218dc31586ff17fa174c18885d70e821d0c5e08c2504c63d7c7c587bd03ca1d2c30f87a7104a302c7b881cd002e3e227b8c2e1183a2d1c60a8f710d5a2fbc238867e9f17098c7af87bd0e961e9c0e4801b003e302c5f78f71168d3e267bf8b0a9f0f006c17081ca9f0b00a40054f83835a000c7c0c79b10961d127bfc5db1efb014c7bdc02100153de6029800a9eef111c1e14f75909a1fba7b9c83b0f7d02d602980b49ee3176c7b7c4ff099d3db67af8f6b839a3da63de8f67909a1e9a7b2c47107bd3d8e5a18263165d3d863a1873d04f21a827afc263043d3d7600f81cc9eb7172c2e383e10849) (ReplayFast.packedGroup 6 0x11c00588b911ba0154029806d05420bf48468b5d161624ac809816b131120263c888530efd1ace2ff8c1482a71cfc3a1866f049618fc39e8aa30e66172c2dc83a7072a17ec2ef8669213618ac3168153125601cc45c8197054212cc35c88370ec21dcc05d8085051a128450c808b1535054e39e873f15521ccc2e085b9073a0e540c9856906821c5442c87610f2a054c09183310aa229bc0948a9e8ce71d7c419466f8ce6174c33746b180d20132313c3a7073a015c12d46258e861d0460a8b790416143e31385d10c4913c612b866a852b00dc00541758e7a1d0c533873f14d605d44ef8643215630720bac73d02ea294c855873d0e86299c39f8a6b0c821d04534847514a217f4608856509e2236417e850f0a2a12bc39983a7072a1acc35c86b1052a0a7c1508675140a26e445a820101820a3a359c1950b8e170441788310eb61d744048781089604541da90b482eb1cf43a08a6909e2236417e819508ea294428a874314ce12bc03c8077122622d415086b30eda1dbc3b8875b0eba1d7c3c887810fb6205c0ba811289e3143c39e874114d2296c43c80df01ba290448982f709e121e639e874314ce1cfc53590ab183a19045298a5b10f2429c8584a5b8e7a1d0c53390ab0e7e29ac4ef86431839296610581ba89e31cf43a18a670e8229a423a8a510bfa145439f8a6b0e6643042788641116a01dc5294971a14e002a287c73d0e86299c3a08a6908ea29442fe88790a1e416c60a450f8e7e1cf4535874114d2296c3a18a6708ea29442fe90ab10f2172c2e0897114a611ac02c8c1d0c86277c03b8079116a244c28782fb05fa26e446c803b001525c632083b717a513c639f873d14d60d042b4874314ce12cc15081970e8229a439983a909e1143e39f873d14d60d042b4874314ce12cc15081970e8229a439983a90a2213c6373883f10821d6c3ae87910ede20540a980bb0b62048c0b68085211a25c223ac73d0e86299c3a08a690a1e17fc4dc85fb0e7e29ac39990c9219a011c02288d9116a065428c84b32166294c2b28641017e1db43b787710ee61d6c3ae875f0ec220243c08817106e112c22481130b621ad41da847514b23d6c2788a62a1671cf43a18a670e8229a428785ff1372011445a804711b200fc86690c90e7a1d0c53384b30e8229a428c819510f202fc3b6876f0ee21d6c3ae875f0f221e043ed8817022605d4489806f001505d6075873f0e7a29ac39985b907520e542b483410b62054c1c58175024606244b8450f8e7a1d0c533873f14d6143c321864113be294c86590b3218e01dc03c88b51226065c150856906821acc3b6875b0f2242dc0aa50cb8e7a1d048668a68a1671cf43a08a6914b6144439f8a6b0e661b9c420875d0ede1d0c533850f0c82294c32189df21921ace03b88b5032e42ca287d0ab0e7a1d04534874314ce1ccc608841721921acc418875d108243342878a5b0a221b9a287c73d0e8229a485590cd1822105c210874314ce432435988310eba1ecc5e98be707fa1344865850f0a32236402389b903da07bc00f801121a70f74868c3c1219f3e3c3f650cd85f60bf44dc804711b1432e8558c11082e1cf43a18a6721921acc418875d10821d0453487330dcd1ace39e874314ce1ccc2e585b90d721acc25384b30cea296445a80c10945432614f82a11372011445a50c7a1561cf43a18a670e7e29ac1e28a530c82108460850b78b8e170485ac0d109d942ce25980bea15742cc85585df182942ae855873d0e8229a43a1873f0b8e170433490b7216a144428a8a5b209a2942862c2a109661ae2861c33b0e2942d63a1873f215619a4335873d216a42cc31f873d0e8229a43a18a670e7e29ac399856906821c54860885107120bec17e875b1372236441786b9008e12bc52850c1868215a43738715107e203e429885089af14442b086e709ae203c41f50bf80220f0c3f587a3035d42f67f881caa1771e843f4c8110fd142de39e90ab216621e485b85dca173065408a877f0eb61e440aa50b7982a17c45d08fd5185542d603c8912a1671cf43a18a670e8229a42fe8a510bfe26e42fd90ab0c7e21e439983a707460e741ca82c1057a42cc2e885e704220b64022803f008e078c06888b5001623640cb82a10966089c17e8519022a1e043ae876f106202f435a80850cea0a32859c7430e7e19ac334803f216301c400550af8ec61e1a856c1b1042142ae31686290c5e30947bf90aa8d4f0b6415e46a58d4e175c35250ab8e7a1d0c53385cb0b720e9c1ca8675051a1284502867b14b142a619482c0a14f171c1d483a30046048215dc22105754296030800aa1470cb416050a19772306c1318b96a13f2fc42388c28a13b016c0a4509b8e861cfc3148668a1330cb40a050978be60fea7eac73f0e7a1c042a387468f5f1ebc7ea83dca12b0e9c1ca8033005a0a1a849c3a7072a00bc0148286a12313fc1fd508f80b6002a09dc36d0276062a379c6170de52416847833706662412847c901067e248a1fdc3af07f541962dc873d20c942361ca85b90315422e18482bc8cc319842ee508980aa01fa843c15705b142160e782eea0a71d04829508383360d1c1b483aaa1030c2418182bca0ff17a40de507d8bc606f283dc08b0112232a833c3ad096e164c83a90670b9e10cc29183d48da31d0c26086d0a0f3183430985dca0ef)) (q (ReplayFast.packedGroup 6 0xd042b483a9211a268c075874115961ccc2e085b916ba2c2c093816b158e15443a387111742213c176876502ea1f3c17982e281f71cfc39e874303d62b3201ac7430e7a1cfc56688870e822b2c2e383a90746048406881a3001600ec01e80fb006a00844e7850f058e268c46082fb15aa2cfc580829d02e2059c8098b5902ae24ea0d1c3a90746171c09080d10e7e1cf43a18acd0b720e54029818d1346068c14bc93b03d701bc03681510cde27dc3238c1c8347064402980570e7e1cf43a18acd0e822b2c39983a7072a15a41a088b90f221d6c3d887d90e2a27dc3b089cf05f60a5c1c5836306c20d7451c817514fa0a1c0e082b903d6068c52347618e7a1d0c02380411522230414c89708e2b1cfc39e8743159a15a40c888b90f2a1d8442c87910eb61db41a0805300ae1ccc1d3839d072a01a403888c102a212b405f8293053a28e44e7828703ea096c31f871492e312c40c9876d017d1e1640d878492572e245d6826317d5244e02f891291bb1d0c39e85f505061a8246ccbe517ea11c460948b986820552440c3ad08ce2102429c2f70dcd0cee30e803f0c3d0b1e3a1873d058e17f419d42c78e861cf41638a9090a31d0c3a0873f0bbe18742eb866a902b16c43c0884310291d7e3af877081f716e41d4839501f600840c6484b80ca002a420c5e507a920fe033804a907b015484646278c4e002a26bc11702150b16034800a82a71d0c39f873d02a60b14566433b8c06273a163c5ff137d0b1632289f882a71d0c39e86410c8e27da0a8c2c502a61cf43a18aa30e7e2aa441e864313d6189c4408741154e002c0a882fb10a227020a8c7430e7a2a8c39f8aa9107a190c4f5883f00e622e425982a1032e135c0ab80d102a217ec3a08aa70e6616e41d4839506762a7428882c70dce2d745228841108e036c3ae876111ba1dbc3c28111017603ac0b38189131120fe16281530e7a1d0c551873f155220f432189eb0c4e220400581510e8201f43e6c0370072143a26bc4d7058a054c39e874315461cfc554883d0c8627ac31388810b8e17041d1839d05b225c42758a4511ba212c54e44d7858a054c39e874315461cfc554883d0c8627ac313839d074e096c0a885fb11021d0455387330b820ea41d1800b09ae17841ea84e1214e0b6446e8a45057e146417e8329058e058c06a892a89af0b140a9873d0e862a8c39f8aa9107a190c4f586271102002c0a88741154e171c2e087cd1382143c17d84d7153a13b419d803900f90cee06881510bf61d0439e8aa70e7e2aa4399833a8f9b0b140a9873d0e862a8c39f8aa9107a190c4f586271102002c0a885fb0e822a9c39985c70b82214426b8a9d09da034401b807d0677037407088dd148a1464163c33b058e1b9c3e68853107d135e16281530e7a1d0c551873f155220f432189eb0c4e220400581510bf61d04553873307460e7426b80d1214e0b6446e80d9148921463a0873d154e0bf401d88dc907b054c60e47d188420f423b1d0bb03590cfe3a187410be2080430f431580ba3dea164c7630ee9054639e82c502a60b2431388810016008c010873d0e7e2aa41ce8153074e0b14164825b02a21d04553874315460cfc4e085ff0c4e2204005885116b20ca4537833712e2237428c82fb04261ccc2dc83a9072a06344c4835d0dce0c543e8883c90a31d0439e8aa70e862a8c19f89c10bfe16e41d4839510a1054616287410e7a2a9c3a18aa3067e27042ff81530592189c44085b907520e54005815110a3048c011802110a1054616281530592189c39e8881073a0e9c00580d10e822a9c3a18aa3067e27042ff8ad5053e0bec12d873f15521ccc2dc83a9072a2d640ab8329125601f45378141068205441ac809902ea03fc0c64851967e0624580816713111f160b38b00867f0b141d382c9074608440128153058a189c39e888100150b260a9873d0e822a9c39f8aa90e862a8c4f58643182217f42ff8a85138201143a1873d154622e425981530e7e2aa44f5864315ae0cfc14d873310a10b160a9873d0e822a9c39f8aa90e862a8c16289c10bfe0b244f581bb0c86178c60842c9859206dc12287410e7a2a9c3a18aa3058a27042ff8c1513be187c2f688d885931d0439e8aa70e862a8c16289c10bfe06f42f18c14858b068439e8741154e1cfc554874315461ccc1648a850a2a12bc2fe87c513d606c4522833b05ee1b9c162883e8f8b0a6c321833f047a1ae480387c48593068439e873f15521d0c55180451172065c15084b3017e1db43ad87c5059229140d889eb0c860cfc11e42c98e7a011c46e804511721cf42e083a9073a0b2406880d51256058c02a8a50858b1d6c3e682c494a31cf4440803f00150b263a0873d154e146417b873f15520cec3a18aa309660a840cb81a10e6616e41d4839505921f343ad876d0efe1f6405d8111071602140758171031a2622520c5190229286631a8f60908b211437349df8bc61d0c3a085f103ee187a4dcc05b122700ac00548d9984a2f0439e83a7072a0a245d08263143122d61df8879a17606aa0a9c73f0e8618fc39e8741154e2aa4551873302a621e4522833b182a2b642fe85ff150a270402288b9054212cc428c0bf0eda1d6c428870e90f31cfc3a1866f04ae054c39e88810e822a9c5548aa307520e8c1ce8c1515b20b642fe85ff01a22a144e0803f008a) (ReplayFast.packedGroup 6 0x17bc0f544d58bd211ec1e844ab8e7e1cf43a08acf006a105c02286b313a505ce01a84b30542065c0f683d70e7e1cf43a08acf017e1dd43b887e1106a20743fd878302e62a542fe8515080905ce0f6803d0e7e1cf43a08acf006a1ccc1d485c70b8216e41ca840f082e13b455e8511164a2c2c60a8bd90bfe13544e985b1008e238c27482fd02e6044a253c0590015111622b82f780b201f20f6c03d0e7e1cf43a08acf111200d41d485cb0b8e17041ce81ed0bf617f42ff8a9513a60a7c2128047008a238c46182fd0a3212cc3b080d105ee213c0b142f781a21cfc39e83a3073a24f406b80d5157a29241e282d90362020a0f6c2f7053e305421080750e7a1cfc25388c3032e07b440d8773017d07b639e873f094e230c17b8c15084201d414f8741159e00d439987b7106e1adc33a8445038208044e982fb03d9129e01e873f0e7a222425384ab058a27e2255c73d0e7e2aa401a8743046619143378c1c894f1cfc39e888908f701ac005440781ae158c85c40758e7e1cf43a08acf006a171c2e085ad0b5612cc25588c315520114021807700ea274c47189f9127a0bec19e90b901ae260a14fc0350e7e1cf414f82a113a6011446142f7982a230439e873f080e238c08b8741159e2a5428a8035095e1d0c39983a3073a143c100820b00820b644618a4905420bdc22286750d6e20cc41a8844888b172c2dc83a7072a129a203c73f0e7a1d0401e88890e86043c428873f0e7a1d04567873305fa2a5428a88c101d606540898035095e1e1c3f087fb080a207444483a90b9616e41ca8b01080e16c4222847b134a2ae40c5849d00c63ee2222cb010e7e1cf42e585c70b7216342c4858502da2ae45628ac916b212742a28502880f00d439f873d152a12bc3a08acf0a2a03ac0ca82fd02261e1c3f087fb080e043c01e88890096002c0358059155211145fa48c18e7e1cf41d485b9072a06344d288c111c623ec4708b3e91f71cf439f88c1007a22243a1874110a3143c100804b0016172c1d387430e7e1cf42dc839500d601a402c80571552214424e828702a628fc35290a091831cfc39e85b9072a0ea40c689a5032200d454a84af007a22243a187410e66230428782010416010446182a1001623ec05e8773103620dc4b8863f218925c6573803d0e7e1cf4444800b0c4e27e4581823900ae2bba47dc73f0e7a172c2dc83a7072a02240438ab9147e1274032828691831cfc39e85b9072a0ea40c689a5007a22242e58b0117ca2cfc0b38b590016018c47d403d8e7e1cf43a08acf006a171c2dc803d152a17f4013802312e22f944608b3e91c31cfc39e85c70b7223824c1c0d109da2af24b8c73f0e7a16e41ca83a9004606344d28191004a009c01a8741159e00f454a85fd095e1d0c39985cb074e1f3428788c300760a8447189710d6e19d4253c4a3051e129a4b8c73f0e7a1d0456782fd0a2a00d42fe84af0b8e16e44198837106a206c3c187f902261014460c4f3118124961478a3e91f72fd424e84731571129e39f873d157200d451f867b124900f625388fb0cea0f9401a873d0e7e00e446184b30542065c3a08acf0e660ea42e385b9072a008c01f803d031a274c47189a50bfe0bec28c86b7106620d43c188e10225129e39e873f094e2ae2492c73f0e7a2ae43a18a3f0d4a022c58344a7924a00d4253873d0e7e00e446182a1032e1d045678733075216e41ca8023007e06344e989a50bfe022435b80bd127720dc49cc81b0ee5249639f873d006a0e9c1ca86750cf628fc012828e91f7172c2dc83e509451f363a187410f9902ee15084b3017505ce0c681731349238607788c18a162b12274c73d0e7e238c44483a90b8e17041ce884f02c624f406b8abd09d213fc00587cf020d1f1639f873d0f9e015402989a50f8a2d6245cc23916e5221e27f810690130ebc20783d08fb3103c02747918c761772171c2e31272249409588fa85c70b8c4c1812714f51e061d78f6e8ebb04ac5af475ba01a1ae2171c129024a268214bc5f30d3d03ee0e18b9280db132428340678dba05d201ac73f0e7a1d0c5668741159600d447081950a320bf40338a4700da1f6439e874305c6221c07d800a82e306542b480d5117101b63a1873d006a238440489a30e7e2b340338a4705c6221c005805300aa0a5c0a580d501c62c440b38ade80cf019c39e874305c6221c005873d0e8620244d185c107520e74029805500b22c2c0b18b5d02ce24ec0b88b4680cf0b8c39e87410e862b2c01a88e105fa14640ca873f159a221c0688971001604543bf87810eb61d743c8876f117224ec036806700de27dc4608151053212b405f47b58f0620d43da49718e7e1cf43a18acd0ad2158449d80e11575213e02a800a907b210c3c0480985c61d0c39e88870f9e002a3ecc93b0ad2035445c880902211f3e1d4805310791ec62f0861c8f2b1d0c39e85cb20ca1a923b6c7430e7a0e9c1ca81d1050e0a3c31a869e8ecb0bf428c8761832a045405f87158f02210c3b742e38e7a1d0c01a88e100460b8c016802b168e1d0c39e85c70b720e8c1ca850b05de2b04078817485c71cf43a185b900460e541d4818d134600d447082e3158203bc5a342e38b72171c013850a83d7178c30e4035806a008c01a87430e7a221c005805300aa016407d81711275068e1328b9a82e31cfc39e8743159a))) (q (q (ReplayFast.packedGroup 6 0x1b4c55849d598561cf42eb873f0e060cb43a38ba093a711b412e86a493930cb43a349a193923e7454642c78e821cf401a82c71342180454949ab8e861d044d549d18bfe180450849ad946a26b43018a0e939f17642a284ce939b1d0439e8035158617fc4e649ab945e26ac2ff8a2c938f007427989b4936f3e340e649b587be1fbe00187ef109a1d224d8c7430e8226c47e38a4d0bfe293a4d8c7430e8226d44db85fd1361271609f85d91f7127062ec89bb827e002a4d9ca5d134b26cc2ff8a5e934727144e385fd137526863a0873d058e27423bac7410e7a1dd24c7c7430e82288c51085fd14151dd63ba898f0db61b644ff498f8e7a1d043ba81750dba28ca4c4c7ff0d022096426882492e311b421849599fae0732470c5fd139520162eb85d10e861cfc334866b088208cc5a047cf983611c45f347b78bb217441e8413f80b225c409f87470e7a175c39f870306220e9c4708085072a015c402828d0f9e1edc3a18741124a2fe45c682650be217dc10f8bf517be1ef400c847d109a288451187ef0bfa0f6a456c677115a02244ac498393ae19dc4ea497180b21f3c600493d80b21542402c8e1010a015c02c87c48f9f01541d388e1010a0e5402b84270f8a0a3449e87b70bae17443a187410e7e1cf43ae87470e061c04188852d12e210c440288110f82087410f823304ca19ac60d87cf0c8600f43698ab492e311e42398b9b0bee2faa3aec3a7010a0e54146839d06621d744b88a0704ca30a24b8c47918511d7621385c10b7215441d48085211a30a41328479108a1d7450f493d80ae109c02989258b9616e43e284a08f4f213416087a705b6073247dc401077d238e0fa81ba91c3014c58548c38d5a11c455848c1862214b445ed0010439222633e867b006921e633c88bc90a70cac38148518112022c4ab48458e861cf44c9898f0cf2254209fc5d70e7e1cf4381813f0e0120ce16980e88ff705443a1873f152e1ee633b89e50c862a623dbc7b70b9616e41d383a3073a0e5402c805317622bbc3e28bbd09420a3423c87fb17721f3c35687b9176d1f3e3e787430e7e28844c78ab3010e22f40358069152e191c4f647fb8bae17443a1873f0ff3119c33447c58bae172c2dc87c48f6f175c2e585b900b2014c3db87c58f6217cc24e47b780a62bbc02c8bb10f8a2edc5d487430e7a172c2e385b9074e0e545de84a1051a11e43db8bad084a10043e8ca0b151619e454347b7874e0e541d1839d0bee1eda3e2c3a707460e741ca87b98be21ede81f80550e8e2f123dac167002a1da604a80031f521da23d8c7430e7a0e9c1ca86a50d3e17d414347af8cfe10b4518882a8f0f165439847838b36140a3baca031f4628ba10ccf6904311dce08e80e68ee30bac160836d02091d9625a90728d6f12f42b685ce8d671cec35b46278aea1c7a312c023021916b61a087128b1317843e8456381fa0c0c17d45158bca0f42288c51d0b3212dc2e744e98c521aa226ac029015512be0cb856702a910160c9833d02a90ede0018fef02590bee2908120818b0084062820300990a7e6098263172500f601e80530e7e1cf4444829f00150bce3d781ca853f008401e429b84ee08c20f6c2ed057907ae3a187410bde05ce20687b080df21e41e0403d83da00f420b806e82a7015c005407585da0432037c03d02e607b439f873d0e822b3c01a85c70b820e8c1ce806f05b2305452485ff13a6103c0238b2509da238c06c8abc80df00f439f873d0e822b3c01a8c150bfe274c0f6840f0e7a1cfc02288c301a20a7c03a874109aa2b3a01ec0350e7e1cf43a08acf152a17f460a80350e7e1cf454a84af0e822b3c28a81ed07ae17f420287f91036211c0b9873307460e7401e82d910a6292201ec7410e8607b42f7861d0bbe1cfc39e850f006a2a542578acf0a2a0f5c2fe84050ff2206c41b87dd03d61cfc39e85b9072a0ea40c689a5032205cc01e8741159e222401a873307460804005862705de27e4535829b05e60d8435c838b02a60cf4554806f127907ae3a0874303da17bc30e85e10e7e1cf4444803d07f2171c2e084ff09ce045c072883f001505ce0b980d103421cfc39e8741159e00d40f5829f076e011402189d311c617fc17d81ef032a14643da8114876f07ac0f6840f00ea0a7c0b980d10e7e1cf43a08acf006a230c1db85ff13a61356023876511c512ae2f38fb6876f1cf439f88c3032e07ac0f6840f00ea0a7c0b980d103421d0456780350e660edc33a86b7106620e441a87e10f061ee40f789d3008e238c17e8a4083df0bec0f743b783da07ac20b8b0102e600f439f873d11120ea42dc83a7072a0edc0fa85f703be01241468117031a2cfc4d28167214a2d621dbcc1316021cfc39e83a7072a12ac5c941eb83da0f5c01e873f0e7a1d0456780350e660e9c1ca8a95095e17f428a84050ff2206c41b81eb16020edc461804d054207d435b8b930cea12ae1338924876f07b40f5873f0e7a2a5401e8889095613541db44ab83da00f439f873d1112172c2dc84ab00160fd41fc80590be612821dbc0350e7e1cf43a08acf0bfa171c2e08bd109ce0edc55e44ab83da07ac01a873f0e7a1d045678a950bfa00f444484ff00161f1459f43b78e7e1cf444483b708f62aa20f5c7430e8207aa0b9c1a103da1cfc39e8741159e00d40b988c309562a542fe862483d7) (ReplayFast.packedGroup 6 0x11d627983de83ab172c2e383c9084904fe36e82c680cf019c09f85d913aa075400543f1975a2edc2008ba887d7264c04388be81f71d0439e80fb1f4205d207dc6d90dca295a033c9b307d603ec2eb80670bde2e4c7ea8c1880cf019c07d8805010a04fc2ec85d70e7e1cf42e585b90c06128c3d8847507e2151c38043f1900a02141d38395050e068c25585b90b96201404284a307e21f123d8c80500ce180c0d185b90b96021425183a7072a0a1c1ce87b1139a0cc416082db0f8a20145f8847d18511f164e88ba512b22fc23d8c80500ce180c0d180fb0bae1cfc39e84ab18561c0c3808fd5062214b45c08fdf1719180e1f58067100a02142f687c5139a30621f5c5fb074e0e540338805010a0a1c09f85d90bae180c3d881a307d617e2301c3a7072a019c4028085050e249430185f307c6068c4d34603939a180c07d85b90b8e272c4e74603872a019c09f85d907460e74198894505810ea65f586ad17cd019e4d98805010a0e541d38067051e17b44528b930be61a6c4ee83a90c0522ae4b680891165229607d85d71faa20140428395074e019c14785ed114a30621d4c3a3072a27141d482ef215122961ca83a3114a0ca452248a5900a02141ca83a700ce0a3c34d80fb0bae3f541d485f30c07271445246018e86268c30086030bfe2a1a300c7430e822ac43008a88914b0b1c2e385b907460e5428582ef0dbb1b7447043a981f617cc2f6813f0bb2175c2e585c70b8216e421289c50a16133c2658551078a10ea033c0fb0bae019c1d485ef11561dd445283e71faa269c5c948ab87460e541778031138122962f7877507ce269c60c44758a8a10fa1f8c7410e7a289c36d8a228753019c1d183951342171c2dc89cb0ee9019e03385ef0b72172c40280850bda128c09f85d7046217641d48329211a0fc45cd89ab169e21140b38fb916550fc640289dd00ce17b41338c2880cf27745d2813f08ea17641d1839500ce0bbc018800a80cf04fc2eb822d01f60ea4402808504620ca484685f304ce304c1f889dd0bb21d042e085b913f2133c4558551087601dc45286d900cd27e62f980fb07ce13fc4d882e1168522ae1d48805010a04fc2eb82310652423407d89dd0bb217042dc84cf115610ec2a843f1827e17641f8800a939b03ec2eb89ad8e7e1cf42a1870088eb27745d289dd18320ea44028085027e175c1188329211a17641d18395135a11d44a2cfb905dd11d623a82c70dbb1b944d844758bb2201409f8741001600e445286d90dba11d2452c8a5038625b404388b2914b251404388a4935b16e42e389ad1397271428549ad8e820e8c1ca89cd138a0bbc4d681c30db6272a4fbc7430e8226a451185ff144127463a0873d144e1b6451143eb934e0fac00540fb827e03ec2ec89bf804e002a07dc0fb136704fc2ec895d804a002a457c8af01122572455c805027e175c11688ab00ee22844c58087117526be4fc8aae9143022c04688a0934f1d044d349a38e861d044d149ad8e861d044d949ab971211f45cd48ab8e861d0439e8a1d145a28cc51789550cee022460988ab135617f40228a0c895712ac4df8bea934f26b44e889af0bfa269a4dec7430e7e28843218a248347068c13082671779068e0d18b8081f7271407d48e18e8223844de40fb81f6171c2dc850307460e5417783a7072a201404282870eea2e441308bc093d70f7c4f2cf750f7922c622e8668895711e423e8bde81f703ec2eb85c70b72140c09f88b1095627944f58245045d27ae2e88221057206fa4f2c805010a0ea41608329211a1892255c8b113ba03ec2e385b90a060e8c1ca82ef095527762eb89a58e7e1cf442944ab93ca175c25582c10e861cfc11089eb13ba29745308643184122c62eb80fb027e0914116454f9162021c4b440fb8b722014042813f0bae17041d383a3072a03ec12e828f0d36291c117832b0652153c80d89a107522014042908d0b720e9c1d185ed0422171c281862513ca20144d28b93167e2fd41708be508e625624d2c741139a27dc4f589a4948f0e8c1ca80fb044229164d082c09483052407f800a93d72e941708b4a81f703ec1d183951343271417748e18e8226847ce88e081f716e409f90190b8e140c402877501f6099c5d240fb827e40642eb8231065203ec2f68c08937f11cc5fc40fb8b8e16e42818775100a02143a1873d0b9617e4352849d027e17642eb85b90b82153c21e8a45074e0e8c108800b01f626c460140fb81f6008c5208741058e1b6c37289ea81f71d0439e8a47058e03ec4df4a458b96171c21283c51489291e36d86e5151d29162e88fc0937b268454785ff137929065c982e1167d201640285d7147f1cfc39e8853185528e62238bd0943f0f7c33f88270fe128463a1873d0fa1282e00f8ff71eb9280e4ff87f0904f20ec41349ad8e861d044d6475380061d4c3d64959803e25624ffc83b104e1a024e4c4f3168526ee55b8a230cf22ac2402cc2b100a2bbc4dd873d0bae1cfc38183a707460e741ca89c9207d201661589d50be217d42fb89bb100927e652a86db155927de3a18741157e1b6c52e49eb9f3a272a4f2cbe309e62cea4d0c7431341275e5fa88d91fbd26ee2ec802b1375201639e85d70e7e1c042e585b916022c1c2518af7100a2bec2a18afe900b1cf42eb873f0e060c443a1874108e2201458186ad006a)) (q (ReplayFast.packedGroup 6 0x6843f18ba10066077c1d787430e7e1104337873d074e0e547bc824b051a435e314869ea1ab18b421d50d1860a1bc2866c56b0aa1432e01981e2a1930ddc0c550c78a46146c1f94af395e22bcc2e750c58a8e1332861c7ef07b543061fe86209edb0afc15e831105b63db259fc47108592cf659f8b3d075542ee407906ea16f111c1e190b3885e134429684cca1630b4c15f50ab89a2132a853c5ed0bb942462a384ce953708cc54d508d8766213a83dc3b3211d41d63a8878d025d41ce1a582a3075541c62f983f69f431c24381856f1f4141967f2821aa0c312fc83b505b859e0c9a823c527024140ee15786cc83ef17c40fb4a478032291a81cc01b0395406e25c83f683ef07dc0ef47d78fae1c3a547c233151d2b5656a8806a02717441fb500d8436401e3ac882ca00317bc1fb4ff7884228327f7c52d099d3f3627f8a2d07f212dc1fc84cf082a2eb27e3c74d169e20045264fbb899a132c27a8bac9f6f121c5664fb18e0e1c0c1ba87869f531c2438083490e453e8e0e7850e9f430d3c3914f9d860a1bba7b7cf6f00f93e66243841107ed2f4e26684cb079e14ec5e94a4788e6291a7cbc441079d291e52383da9ee314b481c4f6f86a2096a7b0c12b01293d6e2f0840d07a12a9e55383c29cbb137c2664a4d87fa2932676c52d181f13bc2674c03861e1bba5e9c51d0a152eb6299853b0b9d2e060068cec96bf1c1c391838d0e612d7672e826119152d66061807a969f2a9c1df4b4b82b205025a3c4bf0d992cee19689a0965712e43664b118be209c4581c1fb03bd2bfe18889a095cf050c0cd815b0b9d03f607e804e95bf1b743e04abd80662af256ccf7108592b5e170801b03992b563ac821a959f103c1e94acd88120fda565c5ef081a0fda564c26504352af62f78abc8f331e641c54ac78a5a10c2562c261002e0732561cf6b04352b0600f83dc957b10341fc4abb8c4218741878ab98a3e1bba55bcfbb04352abe1d685e10bb92aa608b804e954f3e3c0014aa38a5a10ba54fc26104352a761a7903a953707940dd4a9583ea06e2549c01908e63e5c2164327863a0afa18fc31f064e0eaa547c31104392a362fa827103e2077a545c46507a92a261b9818c950f00741ee4a8589722a12526ca4d07ed2a16159907694fb07940d44a7b89de11b41fd4a6f8e9a000c7b9879b14d708740d7884d86222132534c28303bd299e17682c094c70bb48514a618436297e0f2825d03bd297602a8a5b875a002a52bc11701c9294e40c886494a317a41ea4a4f875e213a526c46d0859292619682be8e970064239874b07b9291e2168a4587fa11041e84a3f8e923dd41ee4835803220d24d0c05502ae051a41dc3af107524ae2078027009522b60648048909b0b0c15f483b8062213a41ac47307bd20a635a88238ce61f7240fc67d11591d76109875c903b1cdc86045138cea268223ac01d08e9101e2898406903741ec838481180ce3f321f8c80507e116b639b85ac8fc31ce486147d5900a24aa3b6c0670ed91bce3a086f28e4b0c1c82346e78e721b9a0aac19302a91c3e39a87248173065c05c46b98e6e1c3a05fc197017d065639d86b8822b065408a4111832a0442089c19502251c4639b87108e1b1cdc38647138e6e1c4a35ac73b0d691f2e3f087ca8f33206c3cc47578faa1d5a3bec7d50ef91e3e408878e901720d440547c7906a1f1a3c6c8290f19205e41d88229027213440f45b1903a16c23eec8170b611f6e40985b087171f741c547458fb60e2a001c74500051d5e3ab80028e931d240014a338e86019c39e869e83230eb47bc4177832205da05ec197017905e60c881788ecb164c3b247878e7a1e1a313c73f0c4d0bee0ce82fa8a2b0eb428a4841875a210205dc197017528be39d90c4945b00c4848479580ce1e5250cc3ad20e904ee0cc813a941b0eb482d41638336058a1e8c3ad07a110ee1d8843a831b06640c6418983320622367c7430d9d1b363a186cc8d971d0c36546c98e861b221e7c3ad079d0f561d683d489970ecc26543cd875a0f321fcc3af07f10fd61d783f487ef0ebc1fb44cd87661332267c3b3099d10de1d88436887f0ec421f4121833a048221cc3b1087110f61d8843c93f318b47d847238e7e1c8a398c73d0e611bc63a086f08ddf1d0437746ed8e821bb2375c7410dd5061e0cc8186831706640c5472f8e7a1cba396c73d0e591cae39e872a8e431cfc390471f8e7e1c7a38ec73f0e391c6e39f871a9347015c4d14589875a16222b1c19d0ac52776032901a93ab20145d648438bea286226bc02309ad1ece42187b293a31aac23686a28fbf0e2c2d890610fbd273e1c587e10fbd27360bd80ac9397014c060807e938b05ec84e44a5800206aa24fc26704ca3942148c4a50b6e127a145c28b07220a4243cc08710f1270607d88890ee926ce02b8fb885e7007c179429b80ba0a6a4d7c061065208c24d2c639134903ee07d87410e7a26ba03ac02f00e926ae00c8f98934718bc125822e934312ac2388afa92db3e5421847518ea2000a4a2c2770056078a492c1e90351201640285d3147d22fe86883da916700441e048a583960b6c15e479187621e42402c8050c7230aa402c80507661f12402c8050c72303a402c9a5181d1f1603385dc8f63008c42743bd88020ef23b5d02303991b76408876a8c0710043f68f8f0779) (q (ReplayFast.packedGroup 6 0xfc42ea85e7013e40e414682890f8b00ac7bc409f8ff2088c1fe89f901b2172c2dc83a70746127404f909b014e084402643f181b209745fa8a2b213640e43fc822313f20fc446c847108022f541d687c50c56427a1f8c0d904ba1d0c39f83f121e219ac5e48668a1e328ac84d80d9074e0e54402903921df3dfc14643f18ff2088c1fe83f121db119c28a509b93f2172c2dc849b093a18a446e4a2b900a1fe411180d904ba1d0c39f83a7072a0a243149039213619ac236844104662b5423383f08ff3088c1fe80670e861d042ef861c84471d0c39f82230bca28ac3fc4bc9888208cc56a42238446305487680d904ba019c3a187410e7e0e9c1ca85df0c3e0794877833f0512082c3149039213619ac236844104662f2445a8b6310222db25e4c33f179220445c250ef8e821d0c03385df082e187245ac011116943b63a1873f0c5e43b42ef824b0cd543b61118c14a067019c81950e98766436a86bc46d12b1088e1118c2aa073019c3a1873d21ad088e87485fb04453f4659782ed1fa1088e39e873f0c561c0438189f90b8216e481c873d0e7e18ac380852d0e060c4406c825d00ce0ecc86d8b79134a17745e085e5043e3f7c5ec87c10f7611b43f4879b1466088c61290eb88e22fba874c9f917f9439e16d90e385860af286cc7030e0240e6196854c9fcf18a42ee4ad595aa10b2278c7430e7e179c27842238e861cfc00883bf0882088c337823303553f8631785dc93ef27dc35a4fd5982610045f54fc382ce0252592c1e51f3d27ee1d38395005a00cc14740d981b227e631688b18e7e1cf47f38c2a90f307a481c484584ce005c0e44513804e0fe21f5c62f0496015c11640d98e7a1cfc615862b0e0217042dc80d90a9a222428940d981b230ac3158fd51741036639e873f185618ac38087031162144c1d790d900ce1d0c2e585c10b720e5401990cb03be213c2a682ed0572002c0c4805309420fdc1fd8b0b008e011426480e707d6207c592884510f2235c4fc80d913f522be7e1821c91130ebc02a89be87d71cf41f588af144d0fae39e888907d51f6e40787da971b00b45274a379f121f024ddca3d0e861d0439e89ba945718ac6154a298cee28da50dc061065e08c24fcc7430e7a28ac514867714351f8e5e0826516151abe3a981ca8a27144c86c87e30d5e177c5f58b8d17362f7c58385cb0b7227e25efc80509562f7a57bc47908e22bda575c805074e0e8c1ce839517e22bac577903f17bf068c4084aeb940e20445d24a0784ca098c5754513940e1abc2ef87e30b9643642dc849b100a3e9c5ef8fe10a262fd64ea8bf518552f7e35785df171a172c86c85b90fc6126c7d38a07100a0e9c1d1839d072a40fc575826517ea2e925c6c6af0bbe0cfa503c5cb21b216e43f1849b100a2ec450382651f4e2bea503c7e30d5e2f7c2ef85cb21b216e424d8513067e2e324edc9e50435263e01581908a2720447d3851293071d0c39e89828ebb082c30f46af80ce276c1d685e50bba1f8c357862b18011abe86c86af100a2ef44ed83ad0b9616e43f1849b131e00145038b07109e17943a1873f21da1d72503c98f000a06444ed498f8d5e281c010898e93ef19cc431498fa1b2304c2e585b90fc6126c4028b07095600940d1898f007e27da503ca5b13b527e624d8fa68d5f276c357888908e2436484f89d50bca2fd2357c9db0bca0eb403390430d5d1cce0fa8a108d5f1abc2e590d90b721f8c24d880521d11abe4ed85cb21b216e43f1849b21c627e4402863f0e861d0439f873d0e66289c5108a25144643ac4fb86af007e011402388a911ae065c17e90e721de281c19b835f139e216c35c50ef875a0e741ca884f066143b631587f8a1d7276c2f2880521d9438e4ed85e50fc6172c86c85b9093620141fe90e308e243ac4c790ed976e2fd460c50eb8b9643642dc87e30936276c40290e721d32f141328fa7161d439e2f283ad00ce410a871c9db0bca0eb4033904317e12fd63a1873f0c5619a433584410466439c10d4a3d91121d0c3a0873d146a19dc51e49db8b9643642dc87e30936171c21288b113f2276c579cbf517be10045e649db9162276c2388c150b8e172c21290d90b721f8c24d898f1f4e2bca4edc5c70b96109486c85b90fc6126c4588be521c6276c4c750e78e7e1cf43e08a31085e14b43804af38b8e172c21290d90b721f8c24d88b113f20fc42e0826521c62bcc2008b00a1cb2fc45ed84011831276e23c89daa1c7171c2e5842521b216e43f1849b116227e41f8826513b73e9c57b48b1a1b230923f1c8b10fc643824c1c9f31306276a4f9c8890e861cf44f6867913e54386316805908ba10ea508c02503bd269e4d388890c0127e63a1873d142222245078677142522c631687430e7e177c45847e38b72172c86c84a313f2438487185e700be0ec43f150e3876218b43e249f98bca27e2870d0e10b8e172c21285b921b2128c060804ca1c3172c2dc90d90042128a86dc5e70bb9436603387430e7a18a435047e3874e0e8c4ae821084470ebc0d0806703ca1f8c5d0803303be436411180a10015088e033803303be09743a1873f088219bc1d3839521b62ff4245828d0446437286fc2d9057d43761d7800aa1b711b43a1873f088219bc119873d0b9616e421384a10c52210c5e0821b0f8228c4218852d0e0230aa86cc1e500ce) (ReplayFast.packedGroup 6 0x1c04381852d062226945e08239146e0872300c9fb0c02269c0168190934f27ec2f08c2513ae11e423686011602103c4d349fb813e29944fd85ea93cf08e44f34a8380220efa4fdc6010e861d0420b850e934f019c1fb89fb134d275e4d68bfc8c03309430089ad21d62ff2323c805176211c44ea464596e211c45b6460194ca0e741d3809f100a096c4d685cb0b72126c5d48c250e861cfc2e0860113e22acc3568645153211ac2f08a828c0329941ce83a7013e201412d89ad0b9616e424d8ba9184a17044eb86470ff611ac1e385e10c022a0e45c8bb693af1cf439f85d315061c0c18887010a5a29941ce83a7013e201412d89ad0b9616e424d8ba9184a1d0c2e089f313da1ab432087fb08d617844eb8bb6950726b4600909f14ca0e741d3809f100a096c4d685cb0b72126c6128a83166e27ca541ca65073a0e9c04f880504b626b42e585b909362ea43a1873f166e2f144f889ed0c822b52540c03303c1299604f8c1d135a2ff42f18c25182a299422385e917b1299635680350b9626b42e090450e861d043698aa0947b01540ab80809453110404148b9813e22e4608403d807a1d0c39f8a29144928ee01a8641007926b64d68c0a942b008483d49ad8ba626b46154789802a1e224f7cadf012926c6032822e91c3019411848c380b2115c21d47e384b601ea0d1c441085a1ffc41281a30fc641aa0d1c5cb0b82027c23583a7072a0a342dc84a1073a068c2f085e9176e2dcc12d82391305068e2e585c1013e11ac22083a7072a0a342dc84a100ce1d0c3a081a3137a09945db81eb0c3a27541fe87ae8347172c2e0809f08d611041d38395051a16e425083a3073a260c12d81a315aa2edc0f589df13aa2f7c81f41a3834609944ef8bb690ff181461547af88e600643a5cfdb08590ea61d68f7a858f2ff45d488050142172c2dc8bef058e21fc24d8c250d5a11c457987ae858f172c5fe880517822fbc1d48ba90e861cfc2dc874b0936309435684711566191c163900d20d51d2e2e585b90e9628ac24e487f97de172c2dc874b08da127421687ff1eea0f6c00f8ba115f623723a5c0670e861cf457d869e87532ff45d480a10bf6027c3a085cb0b8e1704235842507522f6422381510db22a0a1d4c0a11752172c2e0809f08d62ff41d483b317de2f64223874b1efa2c2a1d4c5c70b9617ec21285b917de2f64223887f15021d2c2828feb16150b1e04f8067074e0e7412e89f304b61ccc7d38a06814323842e580a10b7226c403388c307661774318849b142a0ea427784cf0dfe151c1608747058e2fac5cd82ed13910b1e40283fd074e0e544dd8289039e1b7c16348e18b9602842dc89b100ce230c1d985dd0c62126c4028a15074e0e5451e8bf8875302842e585b91362019c46183b30bba18c424d8a150bf61d0c3a085c707522afc558850b11c22fac7ea8a3a91c31d043a18035100a0e9c1ca89bb11c20a221d4c5cb014216e44d8806711860ecc2ee86310936201450a83fd013e1d042e383a7072a0ea42008a3b155a142c4f78a3da1de26ea4f7c73f0e822ad404f8c1b17aa190c1e88fb900e227ba51dc4ab08e22c1c5158bd4918726c40508a15146a18c42e585b90936230c5f94a358e7e1cf42e085b921b1230e04f8c0517c61d0c3a088c3181126c60508a1507fa17ec87289b1075a20145e28bf11802027c61080670e861d0439f85cb0b7217747bf863d093a1e54587825d08e62b545588643156902860508c2a9363027c610844107a213c23fcc03307f1028630280a0844709140dd40a1814230245d480a1075e28541fe80670e861d042e585c70b721ab41118035094200b41fc8b570ff2141c470c2ed0dc229923fcc6ad0e861d041d38395051228d45c882631769181603383af202d028603383af20962f045fe83fd01421fe447081e507fa285403383af20962ea40508a3b147a17743188c250d5a18144108a31085a110422383d117b1238603383a3072a0b1c37086df136223841f784ff03be0bba51ec0670e861cf42368a3d07ee1a940168033179b068c5834a3b8e861d0439f8a3b146a190432187f908da2b52050c067075e412c84a80a107ed2ea604f8c1c96cf110440484f096af019c8254b37813e0e9c1d1839d072a30845bd82391789028600580a10bb92bee3188c2a8143172c2dc8695014212824fcc02513f12bce12e8fa70fc528ae0108190942b17f4369803493f307d402749d3874e084c1ca82890e862f645d08c25088e098c50a47f980ce0fc2278cc01088e2f6a1f8c02707ed088e03383f1137503663a1873d0436274c218409f900a27e404f873f0e7a30043158703013e27e4600862b0ff2088c1fe80d904ba019c39f873d0b8216e4196870116ae15341d990db0bba2dc42f28af3179a28ac84a801108da0fe400584ff00a62cdc3da8afa813f201484d8bc5013e019c11183fd01b2201484a83f914563de424b909b15de18a423683af13f2097439f873d0b8216e481984f117522d9c0088701109e2d442a687b509fe2cba819c09f1ef218a41d79032a137027c06c8a2b1ef218a42368bc984ba1cfc39e8bc918553f767ee842ca07307a40e44f79813e03644fd8a2b0b9627e42dc84a1014243725fac2ed02092f2638087030a5a0c447ef4a2b84460ff406c806720720fc64fd83f6813f03641d38395100a))))) (q (q (q (ReplayFast.packedGroup 6 0x187c4028bfd074e0e8c1ce8395007d029e0538047058e2e4c02382c70b9616e424d849d007a019c14181e317fa2f9423683a707460e741ca80fb085a1ffc7ba82ed09e103ee04f8c11007a2ff4223819117a1029e02382c7014e2e4c0ba81a301f607421f2cc13013e30445db83a7072a2c0414682650f9d0cfe3188a3283a3027c02382c7182220145db8bfd0e86172c2e385c108d610945e8844702a22b5454b8a7f04ba19e47ea8fa70f2903ee0d18175013e011c1638c11100a2edc01e8bfd0e861cfc1d3839d01f6096c4f889ed0c822b5412e89f303221e5460941a3808e0b1c5f28bfd0e861cf446c84730d4a0a0c58040fb808e0b1c402803d00ce0e9c1ca8733032203ec1464175808e0b1c4028bb70466238c45c40fb946618c460c40a7900a2ff402380670e861d041d383a3073a0e5430f803f807e40fc10580a681b311c43a540a7813e2e5c023874300ce1d0430e83fd0c3e07945b1823908421fec5c2403f808e0cfa01ecbfd008e027c03387430e820e9c1d1839d072a001401e803f004e201416389d5177240fc5db802b0c3e277c3e68aef03a2096c2398795177a068c03f403f808e019c3a18741014e187c30e80d9006200b41f283e90f9a1db41d1839503820bbc3a1873d0d4a16e40c680fb0eea27045a18b0705c200fc2a740d9808e1d0c0338741014e18741fe861f03ca00f440289d501b200a4597813f89e6269a06cc03d13aa20143a0874300ce011c053861f0382172c2dc849d0eda2bbc3ca8bde814f00f40238027100a0b1c5db403f82ea1d0436c88aa807b009c012803f0466084c009804700ce1d0c3a083a7072a0b1c01e802901b2097414480a7043628cc31887bd1ece04fc5c48be50c3e07940e4413f8466086c3de8f67074e0e8c1ce8395027e2e4c59e82e11eb904fe119821b0f7a3d9c009804700ce1d0c3a0861f03ca07245d240d9807a00a402382c7004a00fc119801300ce1d0c39e8647027e1a843528631014a026c06c87f117e2004c02380670e861d043ea861d07fa0f6a3eac3a707460e741ca84f188ea2cf206cc39d007e08cc5fe8005008e17047b98801043a036421683110a5a110484e84f107aa01f40b180e1057d04fe3238bfd008e0b1c09f80670e861d0439f873d0b9616e424d87cf053e1f5430f861d03ca0ff44d283db0fe23dcc400821d08620c442968705174926961098f6304c626b23e7c7430e7e0cec5124647808e0b1c5fe80670e861d0439e846d0d4a236430f861d03ca0ff43238b890faa3ff2323c471139104fe04f87430e7a30445f3813f08da1a943e7413f808e1d0c033809f172e084c39e881121421a843188c20807b009401f823317fa084c0098047013e019c3a187410b9616e41d38395050e12743ca89d304361ef43e08f751ece28c409f861f0c3a07941fe89a5007a2bdc19d83db17cd0cee56a8641144104fe02382c717fa027c5f28b01182223645238a39085900fe023809f0b9616e43238021007e00cc163849d067606ec4ef81d1160230443ca84ab182609944de403f8042191c109804700ce1d0c3a0873d074e0e8c1ca8287139a13bc4eb803f0c3e22e4163803105de1dd409f89d307ca1a9201fc04700ce1d0c3a083a7074600fc10849d7804e011c0dd89cd058e0e9c1d1839d072a008c1058b3d09e62f924e6c9cd0677191c02380670e861d0401382c7067622e201fc03f0c39274e1098a071799273601380470376084c01083a7072a0a1c5fe809f058e1e541058b0118222f9414f89d9152527265cd8b43135b27244d3c2e105e526960e48b9a8c8f00840138bfd0426011c03387430e820e9c1d1839d072a0b1c323879504ba0a1c0e890930436187c59e87bd16022f947ba847308e9260e023860491bb016c4e647b98c72286a3c4ca79024a24da322c0610291011e02389d68c2708e45374047900a011a0eac5d5137d011e02381d489e3027c2788c20808f174c39e80670e86011c34f846d17921a820eac1d50baa213c2e987430e7a019c02386a10d3e26b42e585b9212a029c24e41d583aa2f12300c4eb079d075639e873f0ba61c0c18887010a5a1d0c03380470d42097434f846d135a17042dc83a707460e741ca87470a9a26945a8903f11ba062c57787891fa1011e53286450c02184c01f89a70ba6027c033873f0e7a17041d383a3073a0e541088045008e201412d87b903aa260c4e5808321120a340b181e301ce0ae43818b36930719144d6839d074e027c402825b134e272c323c64718491ee604f86450c02184c3dc47fb888e22d23dcc40f0bd5191e2e585b9074e0e54250828d130519164d68bfd0c0226b404f85cb0b820e9c1ce89d30bc2178c235880504b630943228005006e01fa322c9d30bc60e741d3809f100a096c5d485cb135a17042f0846b00ce27ec223864507ee172c4d685b90942014c4fa464582a21d0c39f85cb0b72126c3fd87b90c8a279c32349fb93f6274a4fac5d50015274e4e98c1493d31d0439f8aa50c8627a24e9c9f50b9626b42e090450bd2027c6128a99183a1ab44e9880517812a664fa81f50c0127d660a8b79074e309404f87430e820e7460e8c2b0d5a269401a825b15321b4c4fa4a99813e307411c8bc093f717845ec49a7935a027c2e585c1078e11aa300c9ad17fa18045d48a650ba61cfc39e8b791856) (ReplayFast.packedGroup 6 0x2e165c582e116692df615e834305812de62ef90a696e7006423989b496e311f47d64b6d800e002415882a5015d19e615282a90cf11c5615084b30d65143617e851902261c5405e45098a1a16d42844b678a3a140a5b1c3af076212dc24e4b5796ae0b045a8d02d06da062c27e8b5096af0dcc081818b16a3165c26747b788ae1eda5a1c5230a360fe259ec5f70066154c2a8859309f60fea12ac5b30b7e1282127c255049e0e5259bc24d04a60e52597c3750b361cc2587c34f0c4d2c2e02f848d08752c1e1fd86a30d4a18c439f4b018da2406c83b4afb855222ac50b884294d300ac2fa8a6895ef18cc249843a95e710f425d8aef8b26128a575c45d04ae01fa0fbc1f5004a178c2f881f7037a238c0f0837105fe00d2573c7f107b52afe38e87230b6615bc3988708956b0dec2d1818a956708b40028ab19562077a3bac5f50ee92ac62e881ba955b165437e872c954b18ec1b8836911c12a862cf872495331a7c35482a920ed29462f48a51087a0f4429185930ad612dc1ce43e98b220fa254bc59d219128ee1228223146628ec0df4a8584ba08b2532c005045e08b40dd81bf14720d0c5324a3b868628ea53fc635045929ee31d89b1045a29961b58a3b854a0e5251cc207037528d610381bc946709141118307037d288626784cd0a36142a50dc59d0315210e0198842942f130436749fb83ea27ea503c02b0bea0a0c0f146b78ae60e7216bc2d70d6d27ee0dd834b037927d601983fa93e7019421d49f191c607d42e881e093db12d425049e9804a07f40ed49e78bee432a4f1c5930b32133a4efc543099d276611883450459275e13482b3055e077c002822c93ab080450849d38c6a17d435443e98a3a0fa24e6c479086127261168369060226b24e0c231135a08b2081c373020626f62ce818c937711e43b3c4310ece02524d8c63b136126b615583450729237e01588de934f0f8424e494b833e0674012894a934b06640ce8bf4930706640cd83290281252e0fa8048928f067c0cc88de91cb066c0ce903491bf09dc05548d983360674072488d833e06640ce88df111a022446848b997ba2e2c09f8b3491630d3c32d862714a115e62bc871e915712e434782a90d9d21fe200860707b61fd441048438bee0fda408c5d70ba219c433584bf0d9d20162f284e107aa0f4c26584cd083e16441f447fb89821b223eac59d030d1f3e07c83df0efb1df43fb47cd8a361e562cc839c8eeb1a843548a8503bd1db62a1843c8ec7111c216475d86da165c09e818880df0044037435186a2058a036c51b00d91d1e1a5904e861f0c3c82947438ad21d0640787128e7f166c392473d816602bc2ce810306e6016c0c4472586ea1cb2372c45521a91b6632686850d991ade0af80e28277167409d46798bb2175430f46478a861332302c057045a0dac11745cf8bda1aec35145cb8ada15cc26645c78d7619b22e0c0151fa61ddc04a8a7b01f116e63159048806b00d4839454f806a3f32288c03515cd13c601a8fba895700d45d6431f806a0c7a1f4c0350d6d0f9601a8510875700d483343a7806a1c921d1c03521050e7601a85ce872b00d41d5433f8d9e1b24154833b848608b214fc6e50d0100d601a8c2b0c6e22c20f5c01907b5068e220846d0875029e3c4899e8143049c491406788da0f6a023c011007f1d8c1e0403d88ae162201ac0a117fa2ea401e8447088200fc1d7804700ce18142ee880917aa3dfc01a40a1807a2ea401f804716cd027e1b3870e807b30ac01e803f008e1814612403d8b96170404f80a108d600f46158191006b19d401a803f075e011c03385cb0b720e9c1ca84a11376412c14640a197fa2ea405380350e861d04550873f154a190c0508c2b053e011c01f86050346309433b867915a9068e3a187411542029c1d38395177a1ab433c8bb7142e277c14440a1806a00fc023809f0e82172c2e083a7073a0cec23581eb067e096c0d18c19166e028420789e28347172c2e0809f067611ac01f803d00ce0e8c1fb803d0b9616e40d143a3807e172c2e0809f0676103c23541a38322068c250433f807e0ebc01e8152867700d45d4803f008e027c03387430e821cfc1d3839d15422a944f4864304b60a7c5be833b0c3e18740f581e507fa22d45ed433b873a0e9c04f8ba9006a1d0c3a08aa113d2096c14f8b7d0e7e2a94321803f008e20245ed8c1901421ab445a8c2903d2210c5d242c79252261c0928a6c853f00fc1d7804716ad0746472894b0252251a0d1c983007d00d6369803482eb13242a641518112021c56a40fb8182012a01ac03f0b96170404f8ba9014e11ac0f58035008e305443f86ad1849029e51d8150807f011c163829f007e0744023874300ce1d043ae403f814e00fc0e0880517fa011c3a1873d0b9616e41d38395093a0a1c35280fb02ea068c5758bbc853f029c60c41d1814e011c1638c19100a0e741d3809f04b6011c03387430e82172c2e0861d084211ac4e540a7814e00fc0e0880517fa011c2e585b9093a0cfc07d8175034627545ef8aee834720140e083a7072a0a1c023809f0e861cfc4e98811144228945f38643067505d65fe8af709562c1a07dc805007e07041d38395050e172c2dc849d008e0b1c5fe809f176e304446c829f137a0f92053c03f0e8e016c01e800b20f6176c51a403f808e1d0c0338741014e)) (q (ReplayFast.packedGroup 6 0x1ece0cc819b0f120b8c0f7819f02de161446385cd074a067436690770cea17ec3878861162e1ecc4908c2b1247185402847b385fa14643734789833e066c0b78127112606642e683a50f12247c36686d90d16241c058808716111e260b785c907421e243d986ef12411ece0cf819b024e224c483808709660a8439d8585118e063c28c87b30b19219e2dd83930e611e260b785bb07261cc40cf819b024e224c2c288c70d3a246404487b30f12162c49047898a321e223d9c19b0736170c2ae872312451e260cf819b112612cc150873b031e16362d882c9017907be0cf819b02de049c44988c703320e0c1b3816b02d20d8c1b082e3120e243c36c8693123e2484259850c82df06640cd81ef12f605bc53a858d06ce0d8c17186d9141116360cd81ef123a06644bd85cd074a05bc53a86cd126e1e241a085690cea067446d858b14ee146417e892f033e22dc0c7858d05c6163c387886510ce20644e784a9052629c43478a088b1b17341d286cd033e22dc0cc897b031e1b643458a0914e20a4c2c684a90fbd027e2c7809e82df06740f788db0b1629dc497819b123a067c45b819912f6063c1cd85c312861eca088c16f09660a843ef838b029e24e43c280bb02ce04420b7c2a102dd250e15082fd0682250c0b7c16f02da0e2c49c80ba92870d042b484b30542146417e87df0b6205ac16480ba925f07bc0cc897b03360e6c2e187370f6521460cc897b06c21a4c52547b38e461e222b0c939125d07be0cc88d30ac204940f78519133a162e2e483a10ddd0d660cc83590d2625aa0f7c1990ac204940cf88a3066a234c1d0818f03360e6c2c58943053a0be452982e310a2266c39d84b31f9a0d644b58693133a17fc3b080bf01a203543b789630f6607bc0d082d89f9b0be414e8fad87162b4649c80be90a3067c0cc88a3031e17341d286cd0d161b644c680b112ae12a4428835b15a21e62529c8d305f2067c0cc812511460a7419a818f0b9a0e9439a835f139e0e2c4338939017e16a4259870f133619d4366458b8332158409288d30b160bc417e896b133a1a4e2e48f9c8b17158409281990336162c1ad835906be255c4b582e3039e24dc49386930b760e4c383872c924f16ec1d28393124d24de1cd85c30e45249e39782890c721c1a36cc5cd074a1a34366458b8ac20494493819f0332228c0c7819b073617342e183a5126e0a6414982a103a2255c4cd86d90d9a24d433a868f0d1a26144c682e30e1212c42c587210e1e3d8c52949378ac204940c78927066a273c42d839b0b861c8c2b08335024a06647b18711133d24d62e683a50c3241da497c4b1017d249e0cc873b0e72266c615899c8e1718dc2ee456183360e6c2e185610e4624da2b0c199033623cc1ae819f112e234c2e6870b066e3eb449a82fd0a323f3438285610bf6249c14c82930542240c48589330d1a40ea493c51905fa1cdc0c78fd08ac31c2c17e85191f9a1c1439b819b033e225c2dd818f0b9a0e941c9907712660a8425989cf0ac2403c35cc6750e61158642d870b0e0a1ae40cd83a50b9a41dc49985fd124e216c0cc8641058e1c442e485bb033617342e183930ac224bc1e2873108d6109402c848b17b13f3639b819b033e225c0cc88f30b76063c2e683a50726307c39682e30b1e3f342fd907712660a8435687d69f9b066c39b819f112e063c7e6893305423f464e788490dcd3f360cc819b11e6163c2e683a50d9a19d438788611f772c5c3734fad8e1617241d08fad0e0a1bc40cd819911e6186e0cf819d1f763f3430d80489f9b067c0ce804a9f7700840118b0d02ce2d227d6c70b0b760e4c398872d0c621c1a7bfc19f0332226c150897c924306640cd897f024e2482050c19903360282466c19f0332226c25984a912fa1a2c4bb48c78332066c0ce88c7024e23327bcc935024a26727b1c1250ad2267a469c199033606744698125119130ae2e683a50c2e41da3ccc0bd0ebe1d120bcc0ed05e21e640bc40a181422602614c5bb0b9a017403284a0984b2ff400f87f707b51f8e1d2839b0336067c3f14c2186f21a643984c1d8ae2058a1a8c57106a1306e18d82be98330c6415f4c1584ee077a609c6350d4519fe132867e9823004422549f38c7627ca605c30b0de1302622a843c980b18d413f82309803425c1f4907097fb007c3ab476788f2099c3b34bf987f212dc1fd4bf59f7a08725f9c62b0e1127be4f7821e97e310f425a843e97df0b3c15f48b184ae179c80584670cda22c43384513881e144a5f5c807086109ee2d1872c84d709ec135839497cf0afc5f2c2ff058110e622b843894cb18bc2f38a6497c718dc7d44bdf88160f4a3e6c4b50b96133c3e684cc97b713645064bd98c6610fa5eac6e50b2610f25e8c02d01592f362f7840d0bc218825e4c5cd0b8611ac5e04bc5851202aa5e0c19f033601f25dec19f033a2e940254bb9833e06641d28393016202b40158288976f06640ce88cf01e2262a5dac02901592ec60cf81991fc52eb60cf819d00912ea60cf8199005a12340564ba5804e17240cf85cd033a10945cb805097430ff40254b9b9fe206aa443c199033a221a5cbc3a1074a00941084b938b9216ec2fb850a8d4f0e841cd86a6807f035c06a803e97230c1c17f81e082eb0b4c83e40b38ad616440ba40b1816200140594b8986360e521f8c41707e1) (q (ReplayFast.packedGroup 6 0xfe0cc89370176049419a88d302de18fc0cd865d0cb607444c3823d080a112c608803e82d7169c0428199126e02ec092887302de18fc2dd819b0b9a0e4c33a847f131a128425184270c5a0f841f189950b0e0b8c39787070cc211244c34111831e02ec19a906f01aa067c0cc8937024a1e6445140d5833e066449b80bb024a228c19a816f0c7e066c25684b3058e24cc32d8743014d02ee0ce88db02e2259428c873901aa0ce40cf88b7033225ec49b818f017629d415084b3022205ac0b4850c817706644bd89370b76066c1c980bb06ce0d8c1718a0901af1a3439840bb833a236c0b889650a321ce406a8339033e22dc0b7863f031e066c2e683a5070a17ec36780bb139e035c42d80830cb6029c2b487128177067446d817112ca146439c8339033e22dc0cc897b126e05bc31f818f03360a6414989e1141202ec32f868d014e29b417185690e2612b42c787da870b1ce431f881d0dce29e4424865d139e0a644f0417181aa0ce40cf88b7033a05bc31f85c90742063c4288adb0de217ec3ad8a750de6248a06ac19d11b60bf406a896481af02ec0538569033e22dc0cc897b02de18fc2dd85cd01ae29d432f8a6d095a05c43af880b017a112404280870112109c5048a710d1e12820b8c19f116e05bc05d80a701ae29d432f8a6d0672067446d83a107361e4c257817101a2290c12b82d881af1cdc19c819f116e067446d819912f624dc0b7863f0b920e840c7894312ca1bc442885fb145e20e44e780d585e21a4c48740bb8672067c45b819d11b605bc1cd85c30cba1944333871f0cc629d453682a10966159c05d879302aa034406b8a73070a035452143858b861724275819f116e067446d887d02de0e841cd82d9048e1c242ee8a530fba21844b2901f01d6143205dc19f116e12cc150816f0c7e16ec2e6875f101619cc05d84490d6a021423c84270cea12845384339926e05bc1c28387067a0ce40a6834113c2290c53c865d14ea067c45b84b3033a236c0b7863f0b9202fc3b089390a3220dc4b281950bf6302a3adc2a109661d6a4cdc19b033e225c48e893702de0a6415089030cba24ca386c55d0e19208e2598823145d24ce0cc819b126604944cd4965926e259453b4a538b923e7416040a7926e06640cd80a694970974115499d848e08aa4b2c19903363de2487c9370332066c5258965024e243a4ccc059087926060b7862b0e0e1c242dd83930cc217d439846618c5619824b7c62b16f1258e2f68aae926f06640cd814516b524be31486bb0bda1a8246ac62916f121962498bd88d1317341d283930d121b3c2f8828890c70a8435a4861833225ec1d28393010a02240438a7114121a6c1464829854212cc41447dd87660b042ee84cf05da2e4a3ebc62d00b2117421e47b38b9a170c1d883ad08d51e262208bc08e2b066c0cf84450b9217340ce8ba9004203ec024820b084905be0cd8199028a05bc5ad461588f2099456a45178332067446a896f01e226620f7c5c9033e066c2e68059088a10fc245842482df066c0b781ef0256066409485c307361c8c47c855d0c2a067c447851711ea12cc150873b031e190c388c7dd0db31d7c05f4643833606640ce88c50a32186e2c588f68c2b05bc0cd81990b760e4c2c182e30e62066c0b781ef025204ac0cc839b0b86185419b872311f118560f7816f025604a40cc819b0b060b8c2c088ef0d3a239c1ad819d118a162c47b82fd033e223c28b88f509660a8439d818f1f59145e0b781ef025204ac0cc819b0b9a0e9436685170b061604171868b11dd145e0b781ef025604a428b861b0332066c49b88f9066e157439b818f103221643884517833206740cd88c50a2e1464475861511ed186e0f7819902de04ac094819b0b9a0e94366893711f20cdc39b8675033e223c0ce88c5031e16a425484b111de23ac39a868f0c2a0b8c47388f706be0a4c17e87d683df05bc0cf8199031e066c1cd85cd0b860e9446381ef11d2226c30d858b12420bf432185a9096612a44be89770d9a1cd434787230cea0b8c4a780a106ca0a4c1a087d68c8705bc2c589210332066c32186d305c5190e30d816f118e162c49085190332066c0f788e90abe063c32185b10592067c44d878912ee1c5436c894f0526022c05e4715833207bc30d816f118e162c4908519033623a42af818f0c8616c40cf871511351e2630d816f118e162c49085190332066c0f788e90abe063c32185b1033e226c39a87159efe1c3e16480be8c8705bc2c589210332066c0f788710736170c1d2852f0b0225dc39a897d0e1e219c348869d0d2e1c543908c1f17fe305c050864311c217fc0e885dd127e06cc12d47158736170c38a470f83de06640b7858112ee1cd42dd83930e1e1cc238ac7230e0d1c3e2fd81ef1efe06644be819f113619d438a883712721c3a39ac5cd074a1a2c366461b833207bc1cd85c30e6e186a30ac5cd074a185483b470f8332067c05f889a8c371c8c4c041ef8736170c39181ef033e066c0b7812711261ecc48f84b303321e2417187350b0a231c0c780a10e0a157460f8c270d5a305c30d892105fa146440c88470dcd07be0cf819b02de049c44987b3123e12cc15081990f120b8c39a81ef0b0a231c2e483a1031e0e6c2e186750e1e218c43286730d6617ec43087210142157440c85190de22482430c6310e11) (ReplayFast.packedGroup 6 0x17242e180bd0ede24e441e8837022a28bc06885fd09da0f1448a40b9833e066c01f8937014e049c44980d5123e12cc1508585013e231c17e85190e72063c05c40d5833600fc49b80a7024e161404f88c70a321ce40b7818f02f2044447e80d50b62206416490af10b205a4089890082d305e40cd88c705fa146431f83a10736197405087e1121a06c416c80d10229044e0cf819b11260a6405f40d5807e24dc05381270336044447e819f1126027c46382fd0e7205bc0cc84ad095212c448b8919122a197c30c890102d60a64171836701a904460b78937007e027c46382fd0a321ce4093819b033e224c0c788c70b0a05e408884ad122e196c050865f120a0a7431f80d50e2605a442a883d022505e60cd855d0ab6028432d891682230a7405cc0b90b1903560cf819b112618fc0c785ab095a245c32f865b120a02844e7885b0e25029e04f8937007e231c17e851902de17240cf81990336170c44d88e90abe029c06a84ad096625d44be865f03a20cf420390b908ce42d44bc40a78332029c49f819f1136027c01f893702de16ec1c98111095a12cc466897512fa1cbc325865b0e0d04464638199033e226c14e819b11d2157c28c87390c7e16ec0c783930e1e20e42d8858112ee04444be868b0e6104462ff8a2e814f0664438819f113624dc0b7819b0b9a0e940538f7f05320a4c0e8894f0cbe25d425680d502221a3436740a7807e06640cd88e90abe067c44d809f126e231c17e85190e7205bc31f818f014e0b8c2c1817912e6065406a84ad096612a44ba897d12ee197c32d88ab03a202844a7833d0e260d9485d40d5926e00fc0cc819b05c6160c474855f013e231c28c873902de18fc0c7839b0b86206442c85ad01aa02820cac199033e226c0c785fb0c3206520bcc4b10e21029e01f8199033623a42af8871033e226c04f8937118e146439c816f0c7e063c05381790bf604440cac82312f904462dd8393022105e60cc819f1136063c2e683a502f225f436788cd0e2105e631f85bb031e0e4c0b6c6b91051029e0cc8937007e05bc31f85bb072616a42c08977014e05ac4be87310332067c44d867510c61c3c41c416b8b9a0e9434586ce814f06642d488710c7e16ec1c985fb014e06544be81118d76182c2dc872e814f06640cd88e90abe21c431f85bb0736170c1c9882f101e16b4050871f12de1cc204fc937007e027c0948199024e162c4bf409f807e24dc2c581990336248409588f6807f24dc2e483a1033e066c01f891d112e027c14e82a111fe24cc05386f312c9029e01f809f0336067c44b829d11fe0a4c4858389033223cc0ce88c907420e4c28c80a7022603ac07690851221029e01f809f1336029c0cd819f112e0a64481816f126e247415089330cbe24a42b283870c7e1d043bf40b982ce05b440a8112813f05bc0cd803f10de027c05c8085033223cc0cf8897010e242c044892d0222035e2dd85cd074a0e4c34e8c210e5e0a3425086610c5630a421e40bb8736170c38f40b98b920e8405d819b033e00fc44b80b9017a24e404f891d033223cc1ae819d119205bc2e485bb0742063c1c9873905fa14341c580eb01da03bc19989111262240c17785070ca2198c3ee409f8172066c01f819f112e027c05e819b007e247405383370e6e0664479835d033a23242e483a1031e24e406b838a813f06640cd803f11e6067c44b816f074a0e4c04280871216027c4d1828c813f00fc0cd819911e6067c44b8089125a021c485893702d60b8c05c891d02de18fc33a868f013e27dc499416b8336066449b80a702d61594163803f11e6067c44b886f0b760e4c17c892d02f2021c485869d124e26043974179807e066c053816b0332169c48e83370e6e02e4479835d033a23240cf8897031e05e217cc19b007e029c0b581990b4e247419b8737017223cc1ae819d1192067c44b818f011205e60bc89110d26259417e879882d7029c0cd803f123a0cdc39b819911e60d740ce88c902de18fc2e483a1031e1c4c42d89cf01af0bf405dc6ef12c902e60cd803f123a0664479835d033a23240cf8897126e05bc31f85c9031e16bc2d584ad09660b1c499865f0cb6029c482871310b6273c17c82f105fa23fc48889650c2e434201fc93702de18fc0cf81990176234c09288a302d60ce401f838106b60d644b2851901ae029c7b185ad10aa215c42d883d0ebe0454387811301a612a43da80b881af24dc05d88d3024a05ac19c803f06b2259428c819903360d7c171835b12ae0c4c0cf88a3066a05bc31f85bb031e173406b893309660e140e88667130e159c20288371272203440c80bd089211dc0428427131a1a742504405833e066445184b30b760e4c35c8862870b12cc11d836395a21f2206bc5bb0726035a19cc19f033224dc05d812502de066c39d87371266267c32d865d010505c634687070e5d05ae0cf8199126e02ec09288a3054224cc0b7819b0532074432c864d0526255c43989a30d12177201fc9370176234c01f85190b16259201fc199126e02ec09288d3007e0bc417e896b0d262592088c16f0736170c06acbf30e3d00fe0cf8199126e02ec09288a3066a234c0c78745139e41bc1c587c7101619cc42d90110f0a158406a8fcd022200fc3ef814f022900fe49b80bb024a06644c2833502de18fc2d3816b0d6a24cc01f8713014d)))) (q (q (ReplayFast.packedGroup 6 0x1a36200868c8de708e47c046f18336067c03d46eb85ca0772373c51b09d91b4e00e87548d7b07940d646b986960d0c4d846b5902e1e7a359c2d906562f9234ec37100691a4e2e985d1090e1af434f86f50cdd1a4623180cb00fd1a3600e8a3e8d0f08040658423009904e609c86868d17104c025468986d21a22330c5d10cc11a261b589e68d0f0d1c0b143498df60d22330c4f51686132a1a4c3490e3d197621f8bf10f2919662d985b509d9195e2df85c509d9195601281e08ca3174c2e8869f0caa1c02327c597030d19162e985d10d7e09c4351464388e2320230dc0252119185e18181208c03132c30084ce82c30ddc0c640e989be0584074460b890e1af42864609833a066c07145cf87c2173c1f0850f09721a3c36646018ad613b220ac4f5082a0b222ffc345010517f612e81dc8b9f0aa428745b18ade1c6a12cc27913b1094612c8251072916be13c81de8917122c21f8c01087516b613190388b570cac4d145a98062105427c83f88b4f15ac2b9843c8b1b1494375458b88022b022c3c0590906114421d458589ee132a2c1c32b057d16061198a84870b150c1c2857f8f9a10fa2b3c56b07391596013841707f1158619482be8abb00c41fc455b87d210fa2acc24104da08b22aac2631ed9065e0cb875a8aa70da45c4454f803a1f3a28fc5ef0a9d144602a85108a1b17cc58344af80ca29ea256c36b147512a6528843a82e317b40b8416b896a05aa05ec2a1017911fe22a8bd488ef00645b844498c5e267221cc02b1829101e3168c08880b10745ed43f1848e29921e4c05908710e2602c8aea870f18a42e7406d8b2201b21c2c6370ed90e0e01289f0870301744a3437f80ba237a1b2c27913a50d7600f81c886b30ca4322433d8be63e6219cc0270fb103562f380d4866f017460243138062221a187c05f17510bf62fb89f485f317bc1f842e38bce402a13dc37b04f50b262fb87f883ef252c0fb42c780c2260a14ec529061d0a4e28f8f9c84770dbc55641ef8c7623820e8c5e907a10656186812082f30ebc82b41718d76187a0b7c401150505b65c882bc82d716fc2e284b70c0105a623e826712b104ee18c826a817b12cc05e893b10c504a62aa85b30aa50456002811709ae04ec082411389e60f72088c56f0e3d035e151828681ab095c0dd40bb993632ec2388ca681730a941b881cf050d029e01387648143175c2e8844d07a212dc21d409f807e06640cd88f3014e06640ce819b118a190c04f80a111f21cdc2ae819f111e23bc254818f0b02162c47b82fd1032211c2e683a5017223d483b85fb0dcd02e60cc819b0c86028447c8737033e223c47784a9031e16c416482a1017d029e0cc819b11e600fc04f80a111f2157430d81990336219c0ce88c505fa19d40cf888f007e23cc04f873511ea12cc1508643014e1acc7dd8830814f06640cd88f3007e027c05088f910ce1a4434b886b0bba19d439a88f50e76190c0cf888f031e17342e185fb0bfa23ac05388f10afe20a432088ed078e07bc23540a78b9217341f084250f060f2426640a18736170c37b8720813f06640cd819f111e21ac04f84ad096612a425888ed11ea23bc47586570c9605ac30485dc813f06640cd80a111f218fc433809f01aa20bc407870c813f219c33a81990336028447c855d0e6e18fc321819f111e063c4778581013e20a447a40a18dee02ea04fc19b033218a443586870bba066c0cf86590cae020a01fc5bb0332066c1c9816f0c7e24dc01f80a1025204ac05c82e3013e169c2d4858111de029c47c83370e26215c33980d50e5e18ac38340d58336067c0cc888f0cea1a2c43188f4814f06640cd893701720b8c01f80a1025604a40b7809f0b0223bc053819f10d602ec31586610bba198c04140a78b760e4c34b8730813f06640cd893701720b8c04f803f014204a40ce812b118a14640cf888f0e7205bc31f85bb031e0e4c06a837f06b6239c06b80a711f21c4c42c8819095a12cc47688f50c9605c2053c16f013e1ce449b803f014204a40958199033a066c462851901aa0dfc05c82e306b6239c06b80a70f960c4c1c1819f111e18fc2dd818f072608ec08881d081af06640cd886b0736170c2ae855b11f223b443386990cc21c7a06ac199033624dc05c82e3013e00fc0508129033a04ac4628519033e223c39c816f0c7e16ec1c980d51072035c0e883330532029c2d5855d0ab623e4476865b11ea1ae435a40a790b618fc0cc818f033616c438980a711f1035e0cd819f0332223c0c780d70b6212b425988ed0cbe23d206bc1990336044a06ac09f126e00fc0508129033206740cd812b118a0bf40cf888f0e7205bc0c780d703a20354089c55d0ab623e433388ec81ab24dc0cd8199007e0284095818f013e1ce4094819f111e067446282fd01ae074405c82e30a3205bc31f85bb0726035447c81118cba05b447a40d786660a644e740d5813e24dc01f80a1025206640ce819b0256231417e8519033e223c39c816f0c7e063c19b8713139e21641508299103223d40e884ad0cbe23b205cc6d3013d029e0cd819f0332223c25684b311da196c47a40a182de24dc01f80b90aba028405381270336156c48b864f0736170c38f85591236067c44980d5123e21b404f88c70c7e044404280870112241c48c80d70e1104460cf819b112612cc15082fd0a32) (ReplayFast.packedGroup 6 0x2e262b984ea96f30b2c15e45078b32141a5b8c1d305792d6e56881e306ee0e5258bcaad02412c2e2948f9c960f16542674b01899e133428d85990a151c7638e87230a6615d42664aeb8a16180256dc52509952b460f082a503c52ace3158fb0956300cc13881df056614323c3c7310f0e166c2674aad8a42149c2654a85882601324fac52713e92a0e1568ab094f721042124a598bc6296253cc51b0aea0e7249ec0551279061e1b9810b030d29de1a7871e94eb008c0824a738bce06ea09ac135031529c6152804894db17442eb86688e8b0dc43a24a6586d20bba530c5e90375294e02b82450451294600b8754949b17dc4174a4380b23ee251dc2b9099e13340708145028e016c0814a1f802210046124911802e24423b0c26303911a7617f87610d3a4062504c5d300ae1c3c60c4a01857a0afc18083a293f70c4415f49f78bde1772067c0cf041a108c02849f581be04824f8c6390e1109b613e826c93c318ec032832120b1274e0178104939f1b9c26649838b4e260a4e5c0650c7608b23e9c2e5005e26ac15e46738ce61f4a4e4c2c1203a0afa4dfcc631a9a059c6d949ab85ce0c2408249a58d521a942f69076933f05041b982c0930b07c44c2485181562144057499d8aee058a4c2c23f130a174c0dd499b805e0bb40ed499581b6058a4c6c32900c208a24c3c32106561cb24c2c23f04d22aca4a1c5df1285189e336866906a6189a2bfc5d70afe10f24c1c51b0cb926061e983d507d213324bfc59307391ade1e983d10a361ada4bec411203618724bdce8d04ce393a4bcd03b0c4105d6105817491fb059404a40a5814a05223edc5e31d751cee00c87da8deb146c37a41978e76065a28fc0310a3d0a4e2fb82928e170ec4385482f804a23f240cc819105d1a2e013868a870b18dc1c2471580b21c524bbc3b320951cde2fa87368d0f009434342598c6a09623b0c6390ec105c62ef81708ab3015c2ac447f8c5a11fa07dc02101f5205e03188168b5317bc2d445878c66161a2b2c5ef0ac925d601789a492e7055c0a0496f812a14b418881650291212e1d8884a92d70ebc500448b80b2122a4b2c2790bea077a136c26d0729255e1598b008eeb1cfc3ba48b58012412a246c3fd11690e060158381091919562f882010ca9253e1d789be928f082c0de478580ba08ba246c05d0f090c3e02f848d005a0c3a489c3b11225250e35d861c927f005c6204921803e3dd47b383db12420d7240bc637102d1af616186bc92770b84562483182ce099c4184219837a06fc0f282330432072249bc62305661b32499c62d0c661b32498c2db120d1f2e3d087ad0f9524b610580d492533e943a449278b361caa491c6bb0c4124860f290c0923f098465a491d86f61cc248dc2b104212466119866c922f1d4c7d749159ece3eba488c7531589243e00b87568b83059c2e0413382ce04ca486c2571395242e39887008c9319240d547cb83d21f2a47ac7eb100e23d2483c01502ce24064808750920b0b6c084430f87ee0c3c1fd4887802a059c443875092031dec07c48fd929623f22adc2630eaa1eb43e08900861f0c3c246855b1615240e131890184362a6c0e448ff848a06fa47ec9fb0e6607d447181e1037a0a8c1b88b91072923d622388f491f32e4401a48f786de1cc2245c633091523d652683be91e711e446448f19ebe006c7f248ed9dfa177c77d48eb83d2005c45147e1802e1f82474c0171fca3fa2409c8130c0d2386133809491bf09843da48db87fa13441e0446988c611a2469c8b71019233611c821a919309943da48c79d82177c75d48c59986177c65e48b7888e134a45ac441150522ae132821e91471d4c42244d38fd228c45268a828807100c26983c0913700543aa45818b023e7a3f0c7550fc1225e060807c91270054132906485270a4c2b2488f802a2d3a443c78d026521f61b8828690e700543ab47fb8d961fec15a82b3009921c623987c917d521be1b6818890db11cc4d5486b89de20d23e6c7cd0bc217947a6486788e61ed242cc8590bce177c72148639c6e178c79548619b3e177c6cd485b9cf6177c73a48599c8e178c7a648579e56177c798482382ce208a42ace3f0bce3d0a428c5a10311212675685e11d11211e6f985df1bf120fe79e85df1e8520f60f48b9b207120e61579076906f148c29380fa9063006481583da905f343c0068e24905311f413387b4904713cc07c481d8022003c67048198022003c67548178a9210fa40ac23917e9203e05b804c901b08e43d087c114c23e7a3fcc4010fee1fac1ed81a302dd1f863e08a9e8fbb11f44da47db84ca11f450f47d984722a7a3e7c0190ea91f3677885df1dd91f2e0d5858120711f2600c87568f8f030403d42d5840e0b540dc47998ba6174454c479583d23ed23c2c5d30ba209dc4a2843913920a6a3c1c1e500911ad6025804907fa079445a46498d6a1922033cf7500cd1dfe271876f883e0f3a3b6cf0f0bbe3c523b0c32b045d06560ca804c8ebf073c3adc73500911d1615383948e870794534474185ca078a39cc1e919751cde13c81e28e6b0484295804c8e5f01ec03f857b02c511a6234839c8b9f164c866429380660be41008a1103c20a4c2e7472182ae0392389c2af056a01fa388c5d306420b041b882308e1f0c641a5822e8e1b0d2c12d46f5800a148428e883f01c9)) (q (ReplayFast.packedGroup 6 0xe940ce8baf207e2eac5768473129a2274445807d08821ebc549842d07fa13bc07787ff165a3d9c08482db1f6a0794028494d8332067440d8473003e067c0cd819d00fa11043d78a93085a0ff43ff8f670096014401181e5165a03c40e545118046012a10bc06f04ae16ec2e681c509362ee41d28393051208cc0cf819b179201f41d684410016085c288483b97b62bd430a8be88a230e941c982890b76173424d8baf00462f9210bc21717d22fdc5ec8b04842f16ec2e6849b042e18545ed8af4842f06640ce8bdd17162be423e82670fc2235c4a88b9b01da3ee459a41c5833e06641d28393038a00b40298ae11789071641d819f033a07144958bc8838b1444329821700de08cc4a681e5036606c446082bd17762e6458282db002e2a7c13087bd1ece07124a6c005175923061d7903c9077095c0374511907608cc2e485bb033e06640cd85cd00aa25ac03e851102822bb44608af8907708cc2e485bb033e06640cd85cd10762e2c5bf805500fa2534288483b90762da41d0839305de428c5a44b6987260e8417790a304662f0c598ca9f164b1ef44fecf67127525360a088c188822302453c9fd114e02244a64af18c52436a570c19f0332125c5e847838f062b8210bcb2500a608cc10b802715e12c961198217004e0e941c986750512067c0cc80ab15e32bb4574878315c20c4c57e478384c6086c3de8f67033e067400d87830ec1207e31590da8c9b01bc86d85dd0bd22f2210bc5cd0cea0ebc03783a5042e207c367903b0bde193486d4217846606640ce80310626041416d8af1057e0c440388b8f002e07343d48f73042e2eca58dc5bb0b861534196854a95e301bc513c19f033a28160d88048903f0e4c2dd86750e6201c42e6808509420e9414485c907420bbc40f8a2713fa1b6c3778a2280e30e841cd83a507262c6a037c23307360e9412d807115e201ba40fc3a107260bbc0cf819908f2207c5c28a0496370994133903e92cf06645db896695e3067c0cd807d00a60eb402a86530c5617942ee800521da0ff41d083a5033a103c2108049042217d46118b0915e211f453e8bdc95e32bc40f58bec95e31fc47b98af115922eba578c7f110023dcc218852d007e0c4410e8bbe94fb11c423c8af4946f06740259079009102ce51b821a80df01c40cf819b00fa2efc119839b016600145bb83a1033e066c0ce806f09a2039416c804903ca3e7c3cf89fb9ee627ec10e406f846602cc0028b77033e0674037804a907b098441e406f833e06741fe878300dd199600c9040816701c41d2839b04b608cc2e4819f0b8606745b48ba717820014004805500a6194c57880b3007e0c4410e87bb0f362f3c26684ed0c120b0c53e8048816718ac5b486650bbe02cc3f08a6f170600544ba8b30816714b45e58b690b920e840cf819b0b9a0e940ce800d1636012c024860901ca10940f28211058602cc0d482fd0f4211b47c446658b920e840cf85cd074a0674025804920f22dd410846538b76170c2a88b6a80e30e941cd825b0466110421a86530cca01c423385c9033e17340ce8b25004a012c024820116eb05e42124b2597962e9c592800700422e940138af1178e23545ec4b2597060e840cf83a5033a012c02483fd0422105c5e3801f0f5e1d2c5788b2188da2ec23e1c5bb0332066c2e1814302820cbc2a5470b802e00545944435886a1c2c03283b1046611043e1800b002600440cf819d169e000c1fe879b164a0142586c47d07bd1f0e21a824516ed1c560cf819917691c2e21a83b50b9a170c125846a8d6b17b4251469787621f0a21fc26106b910d61da823300e21ad412b8bc90f6610d45ba843f0d2e23941da8bc90a861c54005801317862c9c00787550f822e8c54f8b0c8d2f0ed45e4871517aa2ecc590800f17d510fe1da825717922dac38a8fb9087e16ec1d085cd0b860e4c005802709462f8c34b82ef17521c2a5b5c03f0b9216ec0cc839b0b9a0e4c5b54beb971e1f8457e4bd58b92066c2e1819d09ce03925decb8f1766301c4788b38975306dc15e4b7592961ad221ac5c90b7606641cd85cd072610d431b803f16d7144419846b58d6a11041cd83a504b611745ea46b5876a08cc22085bb0b9a170c213846b04ae092c32986650cbe01c45d481790d6a2d945b58bbd16ea2b9424e847315aa09742fa86a2977b16ec0cf81990b9a00ac05580ad0506126a35acbbd000e1ad25dec179076a17242e685dd0be22ef25d4c5c30b9a0ed4213807108d6197c33286530496095c22085bb07262fac5d480d7180a12741d79024980b0ed42e485cd070e1a8c2f98bbd884a2ef25d4c071176211042e685c3076a109c2358257049601c4119846d1802097456a8ba916c930060cf819917ff00840554bf39f5610b25f5c4270b76067c0cc85cd074a0e4c1448beb17e302ac058802d09352fae213823317522dd65b28b750c2a2b925d4c3b5046616ec2e6839317521ad40138021174a035c24e838717cb2f945f48af50c2a2eaa5f2c3a103320e6c1d28393033a2f6c5dd903f15da2cb423c82671526235c077895097b72f645828ae904c611c456a4bd988e6185456a826117312f561198b6f175e004435a802500422e2c3f08af88d6b067c0ce86b49753067c0ce80230d692e6e0008ac289cb138c272839c928f178c4a34b9386de0cc217dc30d05f5) (q (ReplayFast.packedGroup 6 0x182402981270f06000416d831104c23dac7f4478395ca003456e41278e9e014c0a88199007e0674002810505b6041c277897506221e0c18981270a211e0e5d988e915f91d3e215873d80de1bc238ac3b31f711c2e215806f02a200fc0cf8199033617342e1819d14ea0ae40df9045010514465d5851115e903ce2f6901680e301c407944a78762129a320c19f0332229a0a8c15108570ec452141518b7606640cd85c302a215342a58055213105464ba8199033a0c4c3208bdd171605440cc8975062619045ee8b8b175e01bc0ce8af90e1613bc38a810505b62b143d687f515820ff4215471580de1c52385c199033a1cf2320c31300de14b40cc819d0c822eac385874f15d91c2e1c983a1073625d41d2903f06262eac0cc819d02a11906320831317d919063858199033a19040a8c029020a0b6c08384ef00a600a40cf819909aa0544056470b92ea2e72320c313033201bc4ba852d033a19043858b870e9f21b4277873d820e1c5600286f08e1714b40cf819b0df228a421746f98ffe201c7b3869b8eb21a5656290151fd1190603786408c9b003c3ab464186262bd44ba8ae9033206743788005020e041427782db024d14465c3818f831e3fa2258c0110359127e2f2867081df03bc5c5442b833e067428842278c72089c13c8fb086b701bc04142f58336067427080e4843311cc41a8f950855071622a851483671d3c04941b1881a283205fc1e507fa0bca037c06f129602fa043c5bb0b9a12740cf8199074a0e4c146838b010d03b62dd85cd093a06641c5888d14aa03b44c54087931622ec0438a1c81af17d457840bf81ae01bc0e280bf000a06740cf804903620bd415f831103660d6c5998bab170e006c10c826100a62bd21adc1c5017e001406b819d033e012417a804b07fa079459c813f171d0bd62e485bb03320674281810681df11cc57440d781de02fc0e280d705b60bd40298ae881af02fc0028199033a041402980d685eb0e84002819907260674177810717da13bc093c19f033a01240cf819d03ca2e8417940ef817e00140ce806f033e0bd405f806f024e07140428005033a066406b810709de041416d85d10466067c15c81bd03ca012c1fe8b9d05e6085c5d540d7838a16ec2e6849d0726035c093806f11ca03bc2eb85c9074a142c4e484cf0476095c4d240ef817e071411980ee81e709845dd40ef800a03cc0cc819d01de041c1ad84ef17162dfc5cc8b87106a01c44ed40ef833e06642dd85cd09360e941c9828901620014079838b0e1603bc24f84b104c209945cc44b1800a067c0ce821b0f7a3dd45d081ea893f0e941c98289033606745f4849f163a2ccc48488d701a6224a1c5c38b17ba29f45f4438b88e611f45fb40ef874a0e4c14485bb0b9a126c0cc819b033a2ebc5dd8bab165a2c6423980711212235c4a880d301de26d21adc199033a041408382db09de085c5dd81691755085e54f818f9ed22b12079c19f033216ec2e6849b074a0e4c14480b115ea2c145768af915d229f413180f306b5049e03780bf000a067c0ce8127140a0af2093c0bf024e085c0c783a1072602fc002819d0332041c177435b960a1e0c57642178b76170c318893d16d5063e05f8005211a067c05f8005074a0e4c14485bb0b9a071424d873d09de0b6c093800900de08cc329881f06b60ae410b818f175e2f745c58bf704c211f44ac435b833e067417aca05057d085e1d2839305120b6c2e982b90df206f40f2818f042e2dfc5cc8b87172a20ec53e873b00e219045124217802e072c3d687a90fea3dcc41a8a9f1755063e57a8b0515da2ba400f8554824f01bc05f8009000a17740d98bac817f07142e485bb033e06640ce8217017e049c01484d50e2a1a5434d8107031e140a093c127038a2e1c5bf80bf04662ca400e84f304be0c4410e87bd1eea2c841ef425f87262722093c1c5017e085c03782330726097c5d58b330036049c329863111ca2c7417a87c1043a0c444e442f5833e06643aa800f178e00845d883ad01561a6c3264127838a097c0938bab046606640cd814102860c4429682f484bf02fc010825e85eb1e2445e425f803e02fc10b806f033e066405580ad04ba1a6c34a825f007e0c4432685d507662ecc513821884bf16ec2e1825f031e153212fc1990336050458d818f876619320a8c25d21ad049e05f819f0332049c12e8bfe824f02fc0e28bdd17162ebc7c587bd1ece0d740f2819f033a008402440f39ff6007c0cc819d1eea3d9c1ef8f5d09de241205fc0bf15f2222c5c582610466086c05f8af911162e2c13081c517ba00641c980d70f7a3dd47b38ac506ba07940cf8199033a014402483fd00460f7459a80f101e6232a05fc88b038a16ec2e6849d0726035c03780bf161104960cc819b028102fe119819f0332066c05f8473170e2a7c13087c11462049444c88910f1210bc296812702862d4a092c26108e606640cd819d1036022447387e101a6239458e40bf8466049444a878916822b542168151066a0d6c130825f0ffe2e1c7ba8199033a206c0f58ad3033e06640c7819d07fa12c405f8051127206c41c582f512bd22560cc819b1212021c47741258466067c0cc819b1152227444a82610f1204923f7c7ef03d504960cc819b16820c4409281411699222e0e285bb0b9a12741c980d70742067c0cc819b0736) (ReplayFast.packedGroup 6 0xfc2544035807e00d21bfc03f0a3d0d6e01f84f0868300fc255431f807e0c7a17ac03f07c90b1e01f83aa853b00fc1d3425f807e0e72112c03f07290886200822100020f047c88430844310044b683da833f00fc2e883fb0b262fe426586610acd0676204844d08760f440029012833719c41578a16829f017c432413f94c241fc2f181d107a6197c287852506161bba092c8271ee611f4132867f04361aac48c406f80321fba023c03f081e13fc1fa83f90ba204941e987810b9612d426c897e807f011c0cd819f088a00fc02a807b058e01ba093c5ef200904962e883e307a103be2f28fe681db1d344008970807f03b409285bb0b8600fc2a885c9024e142c2678c0c807f03b4092803f11320d6c220814f01de2bd400e87570fee04fa0ccc473085903be01f8899002a04940cc87490eee21cc40387f70b761724093850b01de2f742178fef17c103be44c8015033e0674411811308ea0b841fe80ef004a012a0ccc12511322d4c5aa8ae309e62a4a0a7c05306fe1cf209fc89909e62fec41a8b08824b0674023819f125503b6023819b033e1112069c5ef0b71027e002804a810f1154316866880e3015c4ae403f807e015c04f8047075a257201fc12501da00fc188809f00e2011c0cd819f088a0d6c23383ad1132049c2e485bb033a1f8c329800500a604fc15c86090f0624ac024804b0a16074c1e390170716021c27980d2827f01c4023819b033e11141ad84670fc600140ce813f05ea236440d804a827f01c4353412580e2011c0cd819f088a0d6c2338055058e1f8a076c09f008e066c0cf844506b6049c2e485bb0b8606742a6892b004a0a7204fc07107420e6c04f90df024a027c195807107420e6c1d28393164e00345bd409f824a015c378809f010a01c4023819b033e11141ad8899024e17242dd85c3033a0bd409f854d007e08940a7892b0a0a039440d825f0656258c78584f301d9049603880470336067c222835b08ce1f8c0028071008e0e840cf83a5033a01243e48210813f01c402381250332027a09fc13f008d066603880470336067c222835b08ce014c3f1827f180104fe17a87c2824b01c4023819b033e11141ad84670b76170c09f80530de21f8c1bf8199044200fc0928550833316ec0cf81990b9a2fc209fc071008e027e3c182f515f901c6023819b033e111444c819d200617a403781bb0de20794002805300e224ac4a5804b15ea2ba41fe813e80e3011c0cd819f088a400c03786f100a6418c2dd85cd074a0e4c038894b050e027c2508899074206641cd83a507262e2c5a6903f173211e40b3826512a101c61d28393008e066c0cf8445200601bc378805303820a1c44c81270b760e842e682ef013e128403882e10c810bde23c842c813f027c0cf819b2006011c222806f0de2418c32980050bd20d6c1d681270b9216ec0ce86310bba17cc14ec50b00960f14265409f808e066c0cf8445200601bc83186f100a617a40dd81e51132049c2e485c311ca13ac1e983fd05ee027c4a588b9053a2bf40b3847316a50a76023819b033e1114801806f0bd2170c47285c909d60f4c1fe894b03761bc402982f7024e079445c8b9d00020a743ff8f751ece0f6c0e48bab04c22bd214ec0470336067c222903706b5034e023819b033e111403786f100a60d6c2208bab17ba2fa457a82651fb9027e023819f03361114801806f20c620ec2dd85c30a9a00fc15c8899024e17242f481bb0de2014c47284eb07a60bdc28285cd093a259c21a839b06b6119c3918517053a24d418883a50726252c14386a5173a027c1a0856901a613cc170851081a706640ce88d112d2265c06982f10a3242e221ac0470336067c22290030bd201bc37880530b8623942e484eb07a60bdc1c58afc85ef103c023425f833e06740288b970095011e02388e717ad011e2e685c9033e170c17b819d17ae222c002804b00ae015421a889508d6194c31587cb084a0ff40298127008e223c822881f1296230427683e704be132c18888e917ae003c59148e9824e2ef2447cbd705ee110444c888f00222d3c00a8b08911f2f5c17b844111322c4c572800f111d011e0cf819d17ae222c002804b009207941fe819b11ca182407282c309a2011c5bb42f7833e066c17b835a8f4f006c47882630e920c443d348e780b2222a46bc3111fe5232e421828686b70d6c02b8bc0917b17c42dc48bb80be2bda1adc19f03360d6a454c6292049229e7de8a9e913b00540b390749117222c5e04899824e2d1244ac0090de1224e1d78635204922461888bf4911b177c7f0488b886a1bc241dc19b033e11142f481bf200601ba40dc5c90b8641323efc24714e51f2e0cf8a368f93067c0ce842100951ece3aa87ca8f131384265437f833e06641bf83a10726049c177874f86560b020a7c2b90c1105360a7814d0fbd1c2e22081d0824f049c0cf819b00ae01f4378824b0f663ee2189c63512c505463e487f6824f1c2c2158151007e06640ce89750e9e001408282db057218240298127175e2dbc5c58b1f15f2003448841278e9e014c0a88199007e067400281050572182408384ef12ea1c2c1d0839b074a0e4c0938b61162a2ba40068b73170e0c4c5c741278e9e054401f8199033a001408282b90c121c2c093878916ca003458c47898e161d3c0a8803f0332067400281050572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x430a596c0dd183a0e5c8234b298682133a2cbc54104bd1226244825e8317165c1b6813d031523de2cd88f6964f1c1c2ca870292a70dac01a437b855e1b3a03cc29d00120dbc1bd80790281022e2b6859104bd0226044808b12a52c8e554853d04bd29ae40387590ffa1e6c11c8a6a8b7b164428585bd0aa11c3e31a82ff05721c3c136823096431d3c1f4c3e90b052c7e0308329135e225411748e98eae28fc3f588e88b53099c2d44b1d8c6e150c21b4b1b88f23d844e64a7b8bca1154372847f07aa0f4425b84a893eb43b423382e304ae035420d841f14f60114041834d01c226721c4c30913e907ae1198a588347068c0f5429580b2035414a8388963308941e28b15840606e21c9c5e713460e4c1f5481d903a2e047014b13865207ba292c5250f7d02be13f805d045a01dc057402d805a41c2584c02100a603044284b058fd61e8c3f28f6715fb3ed487384b0953f098454f80171ffd2be601985f703bd04fe1058421027d2bde0ab906295cf17bc20685e10c3a14940d849bd89e60b840b44507881a141a092c47d003218b40e2845507fa0494573470b87fa1c2a3dcc117013d0dde1328ac9200e41aa051c3b300c20cbc3dc800b0292028c1bb89bc85030a043544af585660842576c02f05da078a543c8fb219e2a1a574c7e710022cfa572c2f507a12b8e31b843695c3113412f4a7994f242c20f1c1e305790676240819c95bb100451f4a8788022a1a089c01d02252b5e2f085c895ab0b441934ad382ae038a560c05f07092aa626784cd154b13ec540c4dd04bd29f62f48a7985a606fe0df82bc86a301f41a8807e94e71e1c3804a5582060522521c01b0ead28e620088e90b15159e242843a8a0f17841fc83f70ace17844b6416187f2141c1fb40a98b4202a40b044ab897e12aa51bc8e907b91c5602c8714944f13dc08d810a944b045c53a451d8a3a132a50ecfc108ae016450bc5d308750f9626b811707ca194c5b383d2941b00a40c84609892a1822482c0270a2624141fb4a05869a0c9a484c57304bd1f7e15f82bd06220b6c0c747d58faa133a1d3c3a70fbe24240054163810619c4844816293ef014c5ac49e585c215a24edc225078a08140dd49c1876603ca4d6c2ef03e208924cbc47d119126267678dd31ae2321c4798ec693072fbc112494d85ca2de242ec989139913562e2885c863f1fd45188a4684e708044a640c380a605ec0618225063e2d2a061c05304e6030c26a4981899e25fe26583fb17f2164c2b58b4304bd0cee317833a92eb164c25a825e8a5314a4377496d8b3212aa4b4c5e10aca3fdc40482f90a3615cc2cc856704bd259e1d789f692bf01641c241bf86d206fc0de83010729253601283ad084216244a5c04d00d6257249ec26f03b5149e58b85270c2e422a49cc4670b1124d61c68399050d248e19581ef857e07bc16049058b3224122c2c4db0b091f5e564847d13ca07aa22ec7d721c2164c22e81c50bca05ac42085231432097a0f7c2ff03de26c455280348e8b0ae47d841d783ae07643a249198bee2a02484c5db0baa08bc11681bf14720a943c1490587a20f4c25a84a891f3008c55448ef8046045c47748f1a17a06b2477c04f0092130c212418d828606340a348e989de42ac1e0410182020522473c4470f5d0efe0f484b08347068c1df44698a8a11a426748d989fe23620cfc19f099d1dd613c87750e6d11a62e9854500c611a2472d02f191523662678031033d0f9608b80230ba20f940f648d18b261d941e784b7093a22e6265853105e92266267846988d2133244ac2bf17ce00d2447c06121460fa42b0488b85660c0411245378c6e14da07fc0ff15112196192870906ea0b0241dc0050101206e1c68399051920162c984a08fdf11e400a8ff486f30de439647e389ba13323e5c4370ba60f523e4c36907291f0e1598619142d1efe20e8a0c831b0db40c645ff868e17fa3d5ce971d321ab474d41e383c62b445c882c10f070d0c1b582248e8b0dc425743e597220bb416883e502091cf637285e5080e0b1c0e246f189b2097a35bc5d30bae2aea1c5c45707151a9e23882631fbd1a761cc838d045e08a431a828e836711f413381b28d1317b42ef89228cbb12dc12f45038b3a140a329c59d14ea1422320c41104bd1826243825e830f061c0c545378a6e10f22e7c0111eed03d600d80f48b9b37e411c8dce8b93138401f45c38a8e428c51d8a4885fb17dc17e8bf90b26097a2ddc069009116a600b8ad702ce408a2bfc5ef006228b43c084ff06fe16a42c9851917f214d412f457d8b2e16742674569803607343d580f886ab045c08341fd83f207f411241638afa0d540b14567896a154e20c83d08a3f16641e884b50955146626585cf099d145e3df821c8a230ecc2dc42c5804e0ebc52c820b058a141620b8027009913c628d8502807f00fc265435d9fae0d72272c2c1057a1a241a18224807f00fc4c044af807e23e2256c03f0e8909b601f826c895700fc35b44a9807e1392245c03f14f111a601f8982886b00fc32e43f1807e15fa1f4c03f0d390f9601f8b5a87c700fc2344385807e0e121e3c03f0915094601f8250827700fc09d43c5807e2cda1d5c03f0aa5093e01f824e874f00fc1f8426b807e09aa1d2c03f07d10e8601f8804873b00fc4e0439b807e12ba1cac03f13590e4e01f84ac8717) (ReplayFast.packedGroup 6 0x28b401682c1057e272455882ff006608944ea833d20b617aa016c4870be618c437e832b052e1aa426086c3005a232a1e9c40907a52e761858ab8959b10240138acf079e174425a8acc96bf3ea447b8b5e8c3b17bc20685e10c392c7620d825e8cbb114c26e8b1d0cba0f42570c2e10ad1114e2298ae09733122c3834b978bde1442090c6172116048255dc5df0bde1b1455d4b958b22166421b4b8f82ce35c22b3c05f0acd2e2e3f1825e9713117c20d8514970f0ff487645538bca10145c2845f0aa52e1612f834109fa133a5b2c6b30e9e2d3e1a7874496672cfc7ca8f6495a3201c56842fd8bee132c17e84ce8d373f6434d43f180c615141f849578c32255a22cc539169d113e22c844f04bd0f1e01383c693f70b8448347e7a0c220e41cc872e83e707c40f982248ebf0b943af43c3878642fc3f382c313f52a8e7e290bf0f4213445188aa309992a7632d8a9c962b0f4c5c483d08ad3059c1308568960b174c7d04a2d8ba60c9416082bf06ea3e824f1c8d909fe28b44bb87910a3122e638b85ea8b4f174c4f1849b0b4e22e426645a78b4e148c12f486f8afa21ba57ec5d30ba21a84609859f0e592ade11f8b149543241c67688869473417c5b249eb935a06e20d4c239035122be11c88ae93cf09a44eec319044906be11c8ab7035d0bf601982fc927b1744013841307ee12ec0264497892e19ba478c2bf0582272417f838d05b123be29c85310de2132a303c011035a3e7c30382c304661aac15f83490cdd22ce3fa87e911660f7219dc33b0449231e0328898918b174c1938700916713bc85588b2826b00645994097822e008c3dc804f0562025c108838f060e04d407148a583d2004457e8b050fee28e2430c1e900360b84478485b85821c1c3828631165d21661c68399063a2dbc38286310f0d0c9e38e834f064d215e0fc893c8e7f0e74190829a87f71cfc55083fa908f0b4460d483f803211f44f588aa8f9b13cc2a747b58b0a23ba3b6c24304550c3e3ab8807086233b44da40f581ea215c18788c50f6a1db400c847310b21f340088ff50a5a0c3c46287b50eda006407a885708e621643e68011136a13bc267883e8f6b009c18788c5170e1ed442d88590f9a00443aa87a1108e09744f38af9123a07940fc81ad05860ba45bb8f52908f1f3418788c510b200442ea884f108e1d243da885b0ba205b45c182db0b8221823dac30f118a21643e6801103aa015c463858184c23fcc18882c105b624421c0c0b701050c3e2ea8f7c83470044001c0030e921e6c7b381ad0586229207acb85118e2dfc5c288c700ca03d40ea876c81eb2e1446380f5003e006442d8381118903d62ea80f51efa231207ac847170a231c032830f0fd61fdc42c87cd002217542e98b8b03460ff47dc886101ea11b44ee81c38a5a221c18881ee81eb0044001879b01ea16043da40f58e923f4c3a8877b03ca059c3da8091038602dc07a810f00a12e2e5c288c700ca17544ae885a970b2e0442d88590f9a00442ea8f7d00b20754462876d11af005c13087cf0f5a3d7416d88d705812e0601284a6861f174c2e88b8b118a0c3c3b68b8110b6007c5c24b818ba617445c588c5061e1db40158b8110c200745c24b8b970a2e1e0098015002e21845c0885a95fb3f643d18afc970b21643e680110ead2e0e0178b8185da29d25bfc5d300c21c4458f4b7b80222d863a6875710022b463f590b694ff11841e74a758ba2078a4c3c521011525ce18387829297010453a475d861200d22e3c025075a107c4a583ce866f0e445b0427f8c52177c2e3414f80ca053c45d8493066e09fc3ae8a7f00ee02c24b6c1fd142124a602a89729203098449444e58ba6261c115829d057d0f7e23c82651fbd023600a890117fa1fdc1ef808d0ea63d720b6c03315a205b427249058bee24144b64b7988fa11d25bbc327057a0b941124b7588e211d25b7c2c10e0e0afc1a782ff04492dae56a8225059a0b9c15e4b698b4e148c248c49104bd2d96106822487f3102c27a83f8891f123c12f4b61856221425adc26115bf233456f8b59802a3f0a5aac0151aad2d4e00d80171885119623283ce966f059c6c5437784720dda49bc47906ed0db61b680aa8c3b24dc30e497b92f62cdc634497b92f609841328e60969f14c412f49a78b32269a2b5c2a3054e1cba17ec56b16860bf20dfc1bf057d25b601985f70a26103c5a7896d07ed2d3e0b58acc904700744114917802e245a057c635015d028e2a380a293eb24e44fa49ad860226b242ec47910b920f600b883c8367007c0d94b0f855642b2482c40f12090bf601982fc933f0c8c4cf4ab18bea2ac23b3c0170ecd1f0e2f487c2852b0ec414a4a278046289a49ec02b12790d560118354810f17940434047804e011a4eac5f31f6d250e2f689428f930c645f74403801e100a24bc3010f9100b624b802c92eb15b44ba43498ade0d2248ec5f113a9168e2d1891c8ab318d42ac47c3a1da119c12b80d505c61f0c8288b0e969b0aac7b74b0f94c217a442081d1161e19bc33886290f85212e013884a96970af406f81049217219448545078bde141a5a4c63b11852d1614582a70c0a0a3a2aec5f30ab9029e01080a6968316642cd86a8967316642cd869e966f2cdc6484995869a265259bc26318e90d7600f835c966b00443f04489815a12642444b3388e6)) (q (ReplayFast.packedGroup 6 0x41544b58c59139a14b4384831d12d912c601986610c561f042588af904ba087c1888709127a0d02258c7c10f42079425882c3057e0c44455896b18b1234e01988d287870f0c7004853897612821e1cded1b66376428886631bca0f0c272c9770c720c9c590832b0e9e41545dd8853000a089c59384e49667372c69c844709e600745994bbf92ee18e41938b210e9e41545dd8853044e139627285ae977b37dc45a8dcc977718e419385830e8a1d3a1e1c51107852ee600686d2958f10041ed88bf0fe213444008ac7099926ae4d582d8976f11cc5d9c6f90861129611c84a4971711841e84ae799da20d24dbc311136d1c4602b855914121c4411245cf8b9e37ea3ddcddf116a37121dfc79b077d12960f482631f661ef43dd8f670f36129481c4a1f88e2287a52bc85b099d214e193885287d30fa43a745cf916a173a331c6631b7d1b163628a568b3b23e42ce4a8b88821622331c6631c01022e5d284e10a3e144c0138acd0cc213ec0458b8a8b3b289426b859d012d295e2709009099616f427e85510ae2295a362cba509c240242e584cb09f61542325caaf081a178432586c515162ac41e64173979a05cc5738c0297630eb42f28fe081df0eb407748af80ae2c8228fc0270a26103c28f83f68cc722bc6d986631bda278c1d68df303d22ec44d98bae976317346e78a9f15673df462c48af8cc636cc4578dec8ec3098c3b08f69119922be2f083ad0a22172480b897712d2337c6f085cd1bfa373c006801f04c622bc44843d387a60d6a4f1c3ad0bca410a457c2db158512361198689091a09fa0ccc44703312186119822a8cc7198c700484d876623546f18bb31bfd1e561198fc48cc7198c6ec427d84fa25da331cde510c222bc3ca884d0bd621844578de50b561e5213ec32b0c72278c13e89c915660dc4331822a909b25dc6f647959b660b6c3ca85eb1b7e21346f688b51b9d1e566df862b05b62ec46f68df31bc2007c200879511661eb25d8cbb71bda177400888d91be62ec469f4bb7876637b25d8c01b0ea621e245ac239088e00445d8484d9bd237c46e588b50766405c3d287a91bee1e6c7b98263077e213410f48b59bd237c46e583b3202e21e45db897f1a7909f65908005065625dc31c897f0cc2272413e88650c160d021f4c8b507d122be4578dd894d7007c00d8dd306fe34ea457cded1bca21846d988af0786015c1f443c38022373c6fc844714d608e41e14bb79bbe37dc5d9c47104c625667ae895913ff1ea436f89fe8b9f372c6e28dcd003e111c59f8b330ffa13bc7c785cf09952ec653583c3a1660f0a5d7c977065628b44e44aa385863e0a430c8611b7e37645518db3057a0b0c6f68de11be6007c20083bf11661e82551cdd91b6622bc008874f1b9e1734448c2bd05820b0c44845cf89a2173a457c5111bd921864308db91baa0ebc3a782c112fe370c1888d3b05c2063c7be8c5490c32ebc6f28bb11b6621846de8dbb088e1d3c15e8db7058608e4551486180221d3c5d988611bce37a40f48ff9115d218615e82c112fe0b0c1888bf5047237c44308d3c9767438c5d94bb58bd625da5d8cdbf1b6600443158bb0976737246e3886112fe34e25d8c3af1be637b42ee88d91a7e438c4304baf9bca37645d88baf1bf2111c6d982391bda0af41618aa297631d3c6e74baf875e16e254bc105152e042a458c7c30c5222c2585c689161605c253eca7d216114062078500975b01ac3dc4bab8192083402448f98f722e9c47c45018f7223e42808ba785620c041084501929e135c5128501012d254e0fa80250706254c0ed40cf89ee2e145b58117019d2c7602e8b2095cb416c112497f89fe00c44bf8780950319648664a17857a0afc1b482ef06020c0c0274a0386822aa2484cf6508e2280a3f1c02704be182420990708fab1004473441f883e2c720cac19500951e1625a890883f708940fd82ee8e37032401281f9009106062008134817702ec0c08f2908e63c320c0c47d08f23bea046c2e1011902b60c080ac8cdb007c7eb8fb48c9f193c3ea4627830e041a2d8ccfb001a385a2d3ca750bb9130e1238784893f385c6a187811c25123e38d85b10fc5120e316849e833b1024313819c8337066c53644378c6610dc241848e886b13040e242f58f12138417a83ce822317943168087080e044433643c980b213742d384e107922a041a884c30976285c1e843c989b21374267843507920bd4313c5d307a1169e2a28469099e2b941e44491879e0f5425b85a6890b18b43134353890a1242088c35302212e96270840f079d1476291851c9747016439e45b58b6616d42754ba18a621f8a5a1c4dd08b2097c5ca84ce8edf13643b7440b8816202401383cf0ba22d0a558c4dd154a2ca4591851907e52a2e26c840b079d088e2f482228abb157440287808de315cc37848dd80522372540c4d908b11ab665986ad19611f9e669816719b90ad683082b50fcd1496292861c8f9712f421241dd84f20772240c023009d114e28d8a80873713d427d845309020e6c2e987ca890313d42408aa508b213323e5c4fb09ea114c3e5840907a11f2e27d84f508a62a9422c87ca8737067422c8436872b07bc82f831906420e541cd42fb89ea13fc27d840f08ca097c53f80cb09c20bec49541d188c20742232c4dd08c9232e26e8a8a8d8708e454f433d890e) (q (ReplayFast.packedGroup 6 0x3f4c33f8197012502be0a78029015d02962a4881700be0ec419680a5211d124e0318549102e18dc24988ba92770b8448b48bb865a22ec2cf87089177428c1968a8902911da600b82610ed1124e03185490762428c1968a40815f124c05788ba8eff1d543d6873d84c626dc7f945b9888a38fa29bc0170b01111634b844489770b84279866c888b248c39e85b914160704091895f12762d9c07584451dc2322c7448b5d03d210fc3d687a90dba3dcc5ac88cd08da4384771444580b218dc22b88c314f6266429b877f0a7e107c12f84bb08892d9e4af805916d22edc5b38a7b172208e454f8b9496d3257c5b4493b92be16e402c8a0b003e18dc0088bb10eaa2ff43d687f9196224ec7564bb18022257c02c863717691cf650585b91762016431b895f177a00342d88c371a12098439e842b118634ac66b846d15bd2ef64af8a0b177a2ccc65b4bbd92be282c2dc8b69172a007c4808bb783d210ac6c84bb18022016400f863712be2ec45db875517fa1f043fc8cb104c2237c466846d21c23ce25dbc01100b22ed600f842b1b222ff43fc4bb199f63ab432687f88b7318dc16385b912be3b9a59ac2610ae611f434ac6dd16b116e650583b112be1a5459a85ed0022007c2dc8bb10eaa1eb449d861319652ec65998c7a966b1a542f6895f076216e45b48b9104722cd45cac42b18892e462158d928d2b257c008869512be01641d88b691722004400f87550ae52e467dc8d9496d310ac6b24b67885635d234ac69518f61e9c65a46958f9e20a41a8c7ad0f821a54758409b80b2115c46189990322026c1a84b4d801a33d25a2c325058115ce3e087ad04c63d7c80a8f5c879717942a18a2d118a277c32387870a360f2a229c44d0ae611542294a738c6e150c32e8a7288a7150c4ef84530b362f8a599c4f313f52cb63e087ad0d2929ce193886514e52c0e48b8ac51d7113e65a2822c8237009c27c811b0c4d23de4fd8d5e8e031c0447b8706907b08e441e4afd83d21b0a222c457079e0164222807f165a2d3402842c788ae230c4cc85e1058e0f4257dcb6700a11ede00b800383d2000a050c0a10f6d2ba60f48ab28f6f17443db845711860b1c4cc40a180b217443db8fc1118602845b44a0b950e282a559c017120119762a184cf099a146c31b8455172a1972543c027094d29ae11c87e09417257c78443cb8796137421b4a0392ae37b24ebcdd30be6375a4accf7d18ad246e0138047159e103c26c8527032a0ce482f891a92af0efc70045cd8b9a0efc6fa4909869e0b621dfc3c3077e2c8400285d902a50efe1df8db30b9a0f0c2ec85d11bca24246f98dcf12ae37646df85c90bea37f401f84d909ba2acc238837719be37e400689c717122e1469f49578bb207a45598473176e09842968c0f06b924261df8db30b9a0f0c2ec8de5002237cc4848dbf0bea37f42388ac700322aca484c0110bb2007c563847315650efe6f083c30bee36fc1e183bf1bb21744567880909b2118450143bf878617346d985f31b9e37cc6fe81e912d631643ef884505860efc3d2484d959a0d6a3bac0350461173670088af0b99173e5b285828b9b37941e185cf0be236fc2f685ef1b6637846e78dfd003e11c4131890914162b0c1fe90ed0b99173e6f283c30eea37bc6da8ddb0be237042f68dff0bda17bc2e78957003e374413189091099255e2f78de28eeb1dd41e185ed1bd617c46dd8de512ae007c2388dc704c624244ac49578bde3772484c6e30dc224223bacde50786275c4ab85ed0bde17c46dc8dd71ba6370c62a8a6b0ee9255e54385ed12ae37f400885f11b7e11c400f830e950f17b42f785f11b5236ac6d68db118a2007c3bac69b176e1fdc3ba49d79fda0f0a445c4cb111613324abc5ef1bc1234e4eb8afc87870f0c70045c789e62dca272c6ef1f3a0c2c15e43c38b8e198c1e18bb109ca37b23a5c4410e9522e627084cb2012222e277852d1f35208635d866a8b8f38041e186631042222c2e38dec916700344e345c793c62bb46d98dcf1a7e173400e85c719be003453745c7a0aa13848048ad5099614ec0fe85c70a15222e6f088218cc60f0c5768ded009f00cc0f182fd07f2022c207861705f6013a3ddc02b04de2c0a0b7cae902dd1dd66768f648e8711c4187473799da3fd2349c4710d173d942d7cced08610f0e1e18dec859300cc34586350b5e1cdc13c82c912ae0fec350468b8c6a1dd21e1c3c31c01182e065868a89a70b4407487e2896314cc72e43c3878612c45da84d28c0f00545b044d389620f0c6f283b30cc62bb42698db30bd6405c6ec87bb00222ef45998471116a37c469e801d158d134e6d98dd91b9e234c6fc44b18cc612c4113c62b16420cac2c1874f20aa00145c8822703be09a614e822a844f09a41138719044912c66ec83c30cc6379425884d28227100408944d395da36cc0088df31bc234fc200801d09e6434c4598ac7150e13443d0882108e211cc22084cd1bfa31643a1860689630f0c3318de5076618ac2ee8db30066169c6e784b105ca415417e84fb0066198412883e309a609c45bb822505721c6442d86930681134e17e84fb07c60b9482a825100662be4305835b0682122c42c888b0cdd12c61d9862b0bba0bf401985a705ca415427d8661165e37f42588a3109a611041288bc1039e2bec33788b9178724f412f4bc18c56) (ReplayFast.packedGroup 6 0x3dcc283821f16363bca283cd5f1d1a11e45ac45059d163bac6bb84790d2a2cb2281c0111db90bee01381c11032011c48d8661033e048417d8338888b009c0e085070afe2e5c20b82f90aca17bc23684f509f611142588ad5142e0e1412f8b9d0a0a25f45168a38888b00340088cf519a22d6c6864421826a0034008810d024602940e08421088a140c2588ed109c20e842e49009099622ec516852d0a76107c1e784410eca15240f485531392142c2c2c6fd0b8a1e622a9c42f0ffe1be47b388451d35152627084b1201214ec20f83cf088214b474b86f9085d140e00b8d1519ee34143f381e904c22cb454f88df0dba08cc31585e508ce023c05b8162888b0ecc0e08fb91a3612c42ce8585170a106c768442182462d5c1d981c10842111456b8e851ae209840b3850311aa3b3459288cc8a073b1c148828b1d9e11e44a8444599ee34146888cd304c2178449c89c11a2e346423c8ade8843033c68281cd8b121084202846508c22e120a7c5830c72236421188c116c904d609a80170b061d3c19586390e923d9c16d82c30ec2073209ac135021a053c013801702462d5c0018445002e1d247b388d91f9e230416d8b02830f009c0c34385804e0e12280cfaf204e2732222c0170eaa111400b87491ece27ec17084ef1606067c4604445965a359a0c3c78109fe045c211853b030d0e161c288c0884713fc1aa43858cc2067c27d87e2829f04d400b875500062cb474b4135821a02940a78ad70bc2270409a82c78c72173a09ac5e1138216242e5844112d2005c09a87570e9a201c7b982c705ee0e12163c0170bc21d541d98553165a0b1c10d8d60826b0ecc09a414f821a029445780170eae053c211857f172e0be42b2846d09de12ec2228ad111ed12ee00b8548888b27ec6b4443f960a0afa211c0170eae1d347b984450eaa108c21f444595a21f64742443f965a3a62211c0170eae20b43aa83b30bbe0b1c13384790d021b8448b420d84be14144f680cb041a012c56a8a1704b6036c041412b9fe604ac7fa435189620ecc7dc8585170a108c06587b8843711e42d440cf8962008c067414f915e053a067c1170ee2033c1aa414f802e0ecc3a68f73026a15fc5cb82f90aca11b4277814f0fb211120a7c9fb1ac504d62fd80171d2609843a687551ee6053c46688ec821b32dc4578501014a04344808f25026a17b41a882610166086c130847300021fd436e8835012a04ac371818e86a311cc1d683d7038216c475681e9097635947dc85030b3a0b6c1fe8fb51f96199209ac0a5021a140448083d703820a2c148813484371eb43e0843f034a086a09ac0a51e4a11cc1eb8001038204d42fc83510b3202cc1308b2d0fbe1b7416680950dda04ac51186d7031d16667588ead04ce26f43db8d6486a3003400085b11a5207a44f18598826b11cc2f08589063e110421687ff026a0d42280c10d120223f441285011e12009c207894f0be6228a412c00d0b62344c4b488251a522bf469548fd814a0434480890f0002248428088fd1b2a3c1c75882e1104a098456182391e8123f623c85a91afa35944b488251b2212946c94501875a07047dc88fd0a023c22490c00d000216c46898969104a34a40f48598921f3be47918ea112d2209478f84a51e4124060088ee6816711cc13080b28a070eb47dc84d7144a1bd428148fd8b1210845d640b3816610c40d287ff1ece10fa475c7030ade1c8a46fcd1515fa345a45dcefb1d262bf477e48a38a261bd40b048619dde25a4789484981a624e47674825881e43b23b4c0d312723b1a086c10d196d1a262ce8fb88a9309847fa876902563fca086c549021a1a223dbc1e9003e40e41ae87ad09de1b7447e83548d13007c3aa8003165a22bc756410d8a9202940868f248bdb18c44b1429f91aa24bc1c3872709aa2d8c2728942826b099c2398f751ece209441a829f1f5d043600f8bfd0e921d54403882d1ece1edc5968b7308e62124086863112c63abc0cc8e88821b177c09a83fd16e613bc7b3847302462ccc42485ed0d7623543448921000e079412e82611f6a24bc6b282db156a0432424cb2d1d62099c14f8916891b07942464817848208923fccca90c2631e21e6c5e507991ede31c832b0e9e0afc16d82c31eba1d8612e81a28a9332dc05285490ec222bc00b87550f6e1f0479c87d91d591d8645787f91092205a2cccd2b0ec234b2282c2f90aca14142cc88529093005c3aa8b2d002e1d5c2f785fb1d5e218475888c11092009c47a4861802e1d247e9826708f2228c04981e5016e141240bcf2114d63a823fccf0514d63a522a4c5490b5614dc3db8eac8a9318ac2ef89670b5615222dcc11700461dc45d58b6a8a9314dc74a444591be36221c2cf130fb23a6a1b0c5f301dd0b1e0798b2d1d35053e0798eff122e2cb416d814e83cf09b411541a390c23e02069c3af01a5065e0f481a2829f1d3c74940a592be065c0a785b9014a36ba0cbc14f0b72124c6d7414f829e02940a78ac1088a053c04283b112b1053e02c8385088a053c2498c56829f065c0a784930c6e37545d182c71bd22bf46f3414f8926065c02c8637150e37740088261002e0ec4487814f0e9a1fe46f58f731bce23544668de8832f124c4918dc682d305a480a883e829f1f8423e823904c6005c3f08769121e24043a488eb122e08dc1b0882d03ce)))) (q (q (ReplayFast.packedGroup 6 0x40452e80d31a55040602a90ed08ce21040408a3d0a46056c27540b3a1460b6c0e587ad146202cc6848b3b1ee228f2059ca4921460bfc0598d0681730c5c19690a3111e003405c8a5d19f6034e1af8b3a8173292485182ff111e00340088cf50167015456a815715ee267c06482248073029405f8a0321460b6c18b829f001a00440e680b901a602cc01c821704723ce201cd0a305b6085c119805514ba43b4233803900fd02ce00680111a1601544a78b3b1d9614b405940d3865a428c4478e8b07a633f205cc0a5017e280c14f8317039a428c16d80110172034c1308101075a178407985530bc22cb4518831f10c22a2c17b410184c2428c16d800d002207042a98a4921460bfc68680550b72055c4cf82ee81a7029405f8a0321460b6c18b832d111e0034000844501a611e4133876b0b62059449440d38bc20eb4079888f19fe16247fb8b3b08c2150425440b9814a02fc501829f062e073485182db111e004400081c10c56034c2ef810104c202e44f189630d360a2c1488b2d1586201c18f81a5109211e417b89a9088218341e840b9a146223c05c826101a618fc16d801100022b1459687a90dba3b941068ec88203029405f81011405111619690a3111e0034008844519e9073685182db111e003400880010a0a073475082610a0e154e11c8b9a8a0f0cb48518d2107a63b62282c32d21463b5c68f83d3967629741afc9290a8203fa0e6c88f06be0984315863f21460b6c19687691eba1eb43d486dd1ee6209c0e683d312c6341c222cb3b0b7224a42a08a8887a724e476d435f9d4624e47434355875a3ee214fc29f014a02fc5018317196d0a7e05f80a51406428c16d891102030c5c4478eb28173034c05c829e8147028c080800a862f42442a38a4921460cb42e1885b05fe0b6438c8326817302e4585420d9ee6209c0e6c47d11562b2433f80930d020d7c11b8a2f0ce60c5a09ac2db122d04368148b58819f097443340bf841a04d408680bf039a033c0088355014a32b400f83d70382324c27090090b9222e466385e5145a14ec2658bd30a1627243b2858486ab033c0088135021a073456b8c92839b04d410c80cf826a083400f83d3014a043409a820d019e007c3a181cd192617844e08cc6839b0434106801f16c21d0c09a8444819f007c1d988af06a902fe08681cd02462d5c258820d017e048c5ab80ce839b04d40e68219801a30e20e6c135041a007c1e9820d003e04d408682190a0a004400681cd186114163a185050a0e18c44b18c928a0f0734648450596c2111666183b311aa331a10cc0a5026a30d4006820d003e04341d9821906ab1d543d68c790ff21cf446a8caa841b08340068011026a04346508c390a0a324a106c355021a04d4091820d0a0e061c2224507826a3282202c01b00050836091810d16ae12c409a80a50382033c6508027070a105c17c8565172e17bc27d84f5175e08321aac10d026a0d5420280a5038232840138047081e246c2e8819f0cc20fdc27d819508ca18244294405814a17844e082c706a217844e08c9f039a101463b450380361d4c7c34355826a043409180a506aa321c2818c8d0006006c08d8c3e8a0707045cb85ef0afe323c61f8baf0036184c63a4355826a04341aa81231942046c222cc4d00360f4e0018cbc86ab0d5409a810d014a111445783d2888b22d46508b97198510163d38c4087a731dc0138b970bde15fc63f88f5148630f21aac135021a029464b835512d2011c6538b5300050d560528135021a009c1d9815302460d54653800316a6046e3c084ff0a6614ec265811b09d90d565cb857f16a61fe21a8c5ef0bc210341e984d902e62ac425f8f5a85f72d8407a4135915e04d210cc74f05b6160c161832b0c721d247c08f670466292c7ae4135826a04340918b5705f612c41aa8011080a11cc2cc8351017e11142709009099614b429d84ef0432107c7cb435188e62b5c1a884459abe059c27982e10a9d10161aa8011021a12c40918b57014a101405f8ea91dba13841d084cb09de2b846c38afd1b1110161d98ad706a23a1c6b98b351db6235476c83dd84722cc21aac10d0a920f7205fc3b303820d5405f868909fa107a1eec10d09620ecc05281c107ba402456b853b083e1a2420243dd824604345ab80a507ba02fc202c0170006154a05fc3d7076607041aa8fb9144a1ed4277859d05b602fa1eec35107ba101400b874d1ee6140a202c3b311aa11121eecb331ac50bee09a810d014a0bec008800d080a0f742cc8d0087bb005c6838cf91a3e098481c87ad0f521fd47b987d91a422e2487683fd0a3a16a41ee4405801a0044283859919ea1624202844108c22a4c2d4c4ef165116660598b2d0a5a1fd443584ce8a0f341c67c85e1039a270466a8b351a450bee0868135002e108417d8135002e02943a480031ece3a8c56282db057a2df428385539666361a283c123021a2d5c01189aa85f704d408682fb0a0e15262398017061d141e00b83b3014a1d347b9844511aa3aa4281c7d916663622222c0170eaa2cb46b188291d4d0bee0868135002e0bec210c473061d0bee0118123014a04345ab80170e923d9c7548ac505b60af45be89aa826b22bc09a8421014a043422282fb0a061416270884c8a0712c41c28123030e11140088017038225ec281850520721eb43d486dd1462) (ReplayFast.packedGroup 6 0x35045d788b51aa1130e2fd80d3172e109c1a884c5098513ae73c88f318dd131621385fb01a60d442f7837f172e131473d88b51cc513165d784ae89873824701860718b512be72a8e4f0c0e319a164c5f7059112ae2f7864a892b13645a1448f89fe1572246c0170ed507ee18081fa8823104455d44838b8a1492016c3250059044622a811088c321945b74337854a0cda226c3990ad50de62d98378888b179432e4417864e123a13ac27513cd105626c8aa4881b41545bb44058c5e130a1f7c45509050f961d9901687a718ec46343a9860e2c3a17bc4b7134d0676226819c83270a944b941398ae204e2014c1a1005105360c9814c852f0bb41f241258bca04920b9c5ef02e613ec20685e109563d6a0ffc5ef02e61874595839f0ddd06b62f7817282bb049c7ad84950de206c2069c15d01a606b473b41cf85b20d2c34e41afa1522c7c1b889ae835b17dc01981e305b60bf4576842709de3af40d483a90b9906a61d990a481a725a406941978c6a2dfc4b340e18652158485480e115120502069c15d01a6109c2bf85ef076631cc6ae8e651cb221cc4468ad11cf906367308d530fde31a2069c4270afe17bc01982fd03c613bc16d83fb035206340cb80d3052e1732069c0330bde078c1fd81a91c3a17bc01981e305d20bf427d84150afe018458f80d30c8207fa0d4c5ef0066078c20a81cf05f9065e2f784270766065c2e681a9190a223414941a98bde00cc0f182db05fa13bc213857f0766241c20b884304aa2cf426684d11ade06b46bd888d1b42111c7bb8f9105ed065e2f7803303c60ba417e810309f6105421381970352097c20881ff163e32120d4c53506b232120cbc1af0bde00cc0f182e905ca0bf427d8415084e15fc00a81971086128425c81a90a1e07940fd8aa3183506be2f7803303c60ba417e84fb084e15fc0d7819703ff210c25084b90d6d06be58f8d6e832f0bf427d841503fd05760ae8e7702ba383c213815d032e17341d981af11aa39f445a89691cc906be213857f1aba3a044798c72832f17bc0ae819708da06bc26789810a5a004c7fa41af82ba065c1f7908c832f109c2bf8445035e101427d84f50bde40040028196835f111427a85ef0426109c0d7840d155e0f4c55d863c835f06bc222c5ef0996133c1f985230a7a14d432041af884e15fc27a84fb080a400400280d304be2aec22282bd058606bc45a8e7c835f084c4bd81af1cbd111600280d304be139407f844505de0c8c49488f0888b084c1cf83970602096c28784c5168e4222202c4fb09ea07fe213857f03fd0a5e63289071a9d0576213815d0b9a17dc01981e305b60bf42778aed052e0ea66ce8907197d0de62b7848b09990a5e01985f703c60fec17e84f506f2073e27281cf07c20a5c3478fa2852f0f842fb8af9052e18443418178852f1adc35041cf806617dc1fb81cf0c1e18640bc868503bd073e01985f70a1a0a5c0e785d30c3d0de617e84fb084e0be41f08379094106b66d28907199105760d68e4505f217dc01981e305d20b9417e810309f613d421383e102ba0de655d8292835b17dc57681ad0752013c17e85f709ea2bb4109842706f20404304437985fa17dc01981e309f6095425089ed09720ba401985f7053e0de415f8a770cde12bc14e8af8875300cc2fb83a907ed0f4e591853515510ea62fb803303c60ba417282fd020613ec27a8aed0826097c29a8e5d099a15dc0a2831b075625b4153875e86f30b9418d83ab0e3e19bc15582a303bd0a7e2f5863d02f106b62fb803305fa13ec27a8aed035a0fdc0ffc4110202097a0d6c5f70066078c17482e505fa040c27d84f515da109c1f0815d1f3a06b20aec4a104be2c4429a83ab044a05740a241ad88da12e428781e503f60c6c60d82c3069a06b40a287a10a5a3e220c6c0330bee06320d4c6ef1f3a07fc48c4197832e1b04069825e832f1adc35183790d3d063655e8acb09f6128425c8172820301542d980d382b614d40c640c3805238fa05fc1350e9d00a601481a90072014c05f83a9120102fe08084051e7900a60d48d9701a6007c01c83d3053e02fc0618003001a28340148d0881870a7c05f801f032d02fe01c801f02023cec0618a0d1dc200440298b1d1d5a030401480bf046629ba14fc01f08e211140f4846104c616b44ff829e88c3111450f8039163a28347444445820200e458e8ead003e283477080110efd0f4e08080a51e3e00e4069801f141a065c76a40fb875e22a2014c0c11efa014c014811701f61dc402483fd16d60aac5b6807f08da1d2a1afc01f0ea90d7602d83a8865f1744567431f80220034683429f84c611c41ae40999252026457b420d801a004468440c3a146292417f82eb0185040608080391f9228ac4804101807228ac08041cd803e11c42b987f514621a2a080c10103530ecc7be8038820300e458e8ee701a6007c0808eb30c263d0a080c01f0eaa1eb4080801f0eaa3acc2b98f468203040416182bd05b63ed40f28b0a82031d5c3f58f81091a3e0a069c0d312d600e2069c0391f923c2205fc07b140a1cba05cc743190102ce5b08c7e81470cbc03083b30a8e028c8484039853e003400880a5017e280c851832d062e00e464983d3186d00e605280bf1406292485182db05860c5c196829f001a0044000803903d2072c3d2879b124a08cc05c81a90166)) (q (ReplayFast.packedGroup 6 0x5740a7842701da05ce27f80310996180432b8523091e0fd2076cda702f214dc1c982e101d9057653c82d3216223640ae414f817e013c0a780170eaa2cb40b985e91ded05ce4498ec4829f02fc0a7804e82bb0af41b482ef072e417c84081b9048a2b4c198414f875e17cc578815c81a71f8454d8ab2817f013c069802918c605cc02780d3062e2d5c0d6814f035a034c18b8b57084e013c1df802907ae11e425d80bf1a86127c7e7852d05b614020a7c427062e0efc0148d4b09fe00c40838aad1652053c2098e1907ea11b425d41ad809e109c0698317077e059c00b874d204206a43aa817300522cb44578e188353005c23c88e082e7034c027802918c6034c02785f312fe00a46a68427062e0efc0b984ef13f505ce2f983e5004e067a070c53d01c1049e161879481a7034c66540ed922e3b0a069c04f01a603b40938173008e06a46a7417382e6011c6d34127824e39320d4c2e1122e392a093c04f01a6049c7628ae91ea5065e2f5863d0bb9049e02780d301da049c2eb81af16ae05cc6d3818d89fe00c40838aad084618020b9c01705c21d5448b87ad10f23d42093c97f1b4e109c1d782e102f23f845bf895713f6290c27787eb122e14641f98ef481db034c02781271c9a17cc07780ed0be625fc2138172824f049c72641739b4e0b840b9412781a6049c02741738be614944ab8907154213bc1888981057e0b04002870e824f17cc4bf83af02e618fc07d80f51b4e07a409341738bd6177431a80ed9eae3d4c41e8ec481a7109c0698173035a12ac0764179802e3d5c5b08ef682e7034c213804f02e63d5c2b282f909f610442504173831a3bda069c04f01a605cc0bc418d802e2d820bcc0d31c4a0ebc46a801716c2391a0b9c4270afe05cc6bc83af11aa109c2bf804f002e2d846cf4173809e159427783af11aa109c2f781c102e627ec33181971de20f747474173875e23540aec0170319049e0ae8f8681db05cc0d6848301da049a0aec89b0f5903b625c81fe81a706b40d880d30d821052069c1ad0d820572027c0ed006617dc0f182e505d225fc0d4804f20b607cc0ef84ad149a034c3af404f83520d2407682fd09f613d42fb803303c6013c315817904fa07e449e834104be0de4485427d85ca0ba42068b4f0449034e01985f703c60ba417e84fb09ea2b5425881fd1785013e0d483af01da17dc149842714060d2401982fd09f625fc5df80d305ba09f4261804f192600cc2fb8c63190622dc1bf427d989a368c6a68d6d047224da069c0ed035217dc1d78293084e280c4bf80d3197a130c6cd41a981da00cc2fb81e305d206a413e80d505c60b3c0f9433d8556077a13ec0ed0bee25fc213827d067906a607685f712fe0bf401981e3069209f417482e503520a7c1b084f502421ccc38d828c86c30b4c8588a95068a0cc214fc9850f9208920d4c42701da17dc4bf81a912ae369c07685f70986332a0d4c0ed0692109c01980d30352297414f434981da00cc2fb81e305ca0ba406983af069218c480b850506b617ac1b083ab07320c74230853307090eae01985f703c60b9417482fd09ea089416c86450d7e09c415f84870c12077c1bc85cb092d0d862fb83af202e00cc0f182e505d20bf427a8ad509620894304864486b72a34572434981da00cc2fb81e304fa0b941748349151a0894167874715290d2621380ed0bee25fc19ec9571996130c6d342df844a09c44b642dd8bee25fc66184c31b3d09f630d80ec846b0b941748a8d0756260a0c6cb611ead03b6076818d008e398a0c6c27d031a08d47418d5b0c560cf213ec2351d060d440c6827d1ab50636741863906561d3c4e48371045621942968583046a1d141a780ed1776112433386b3174a063211ac67501da08d431f8360846b356c6388e8301da17cc1d79017029a28b44e483110526005472b8dbf15420b6c15e82c31cf61bcc73185e91c1905360a68bae81db03b474182dd0bae0bec5ab82351f9e13fc018878105d6175c17d8b57020e2ab4299853b04be132c268852d076a18045b580df0b060afc188834905be1b1c1f18a6c85bf3e4c2238e5518de0f7c73c423585ba175c0768e83046a0b7c6ad833d85f609f613e8dbe85f7151c848832d21462cbc38442df8b061d3c19582c3139221941b8852d045611241198c711ab600543f78f811c1508d66ad8e8306a203b45dd823518a6181c6de42dd875e3a0c149897f01da36fc6ad833d029a09f672b8c7111e639fa11ac0ed076a12bc275860718e105361d7829304fa1d3a076c2fb075e3a0c2f982930aba25fc31880ed09de00b4268806d10ca36fc4e4831106560d6c40f8d5b19e2395c6388b9f1c1a00540b38887120e21cc5378aa7076e14bc16f82dd0fd608d4221840302990d6e2f9833d92fe39ec5688d5b10e631c2016c5f312fe0ebc80b84cd06b600b419e881f11e103b61da84cf09962604300852d002603b486342fb875e3a0c2f9901712fe034c28382fa85270c5c848881f052515762628e828aa709944dd45258c6a06ba1f9c4cb11b60fca283cb5518d914161f289d5033e10541ad43619cc639fc1b08e7a898b12c41c24351a1220a4e2a3832d064e216a069c2c50bf6034c1a88b970525130e01982fd03c613bc498437f84721e843e081ab14be23321a8c5fb01a62e5c213835106fe17bc2618d531ab2) (q (ReplayFast.packedGroup 6 0x33947e7800f026900e60ae84ff05fa00b401c8e6b00523cd201cc15d09fe0bf40168039111205745ab8fcf05b613fc26584d105fa00c40168179002205cc28c83f507fa0f043f28f671f5e39ba0b9c15d030e05ca0aec889005a255c0ae8e3518be351c0cb8e0504ce059c70f82e113ca245c277800f19ca0fb471c41979c3e17dc261800f19ca38e456a84b1082105764ab815d005a065c01cc039195d065e0ae802d02f2004401681951e6a363c49d8e6e832b00b40c6c0291cd905e672d80291dbd05760168cad005a17dc17e84ef0066078c16d8edd0022241c6c6415592ee089c195843e82670f1c008831f098a3b7a090c5290c3d04766a380291aa900e6635803918bd02fe1a48bba813f10240e8408999b600346a7406d857a2df416c838f0661013e2fb803305fa078c4f183f9165e013c55488c508122e2a027c06d159a0d02016c02d008e103c04580bf06fe009c21385d1033e19841fb84fb10a60652016c027211a2d5c0c6802d0112013c013908d075e054c213809f021e04bc277811d026635ea08ec121023a324c0078c38824304846ec411d823a04ce0078d36823b04745708e8e825f133c54084ca8243003c66f411d99e6003c732410f804e17dc17e81e3129a07d439982e90ac60f140dc8049059e12b204fc04f01122062016c089004e42341d78153129e0374087905b0726027c2f988c115e200b45168527023a0b2c0da88ad0449047615e89ad0b7606e204fc027211a0ebc0a9808901ba043c1c9905b058a0a2c04f84cd099e1b9c32b865906f2242c42d85d30c560c940df86c9059608941e2820301920ada087c027009e109c501881d00520fcc076810f02360efa087c21b15c20f7427785f3130103b60bc83aa813f009c213809f0b8a13d428e880507e9027e090809e81bb009c2fb82fd03c62bb482a84f505ca185c38d840d044a0d3c42c809f8c160d02044c027211a0ebc0a980ed0112057485883610bee0da40f14089809e009c846842701da2d5c211895701ba02242f9898109ea13ec3f18e5d09be15c4074852d01ca0b34087812f009e332c01385f3130213d427d87e30b7e13bc000816701ee1de4810878b100204cc18882c113920fec1c88371013e25c417c409f804e0004108809f08da0f844078090813f17cc28684e920ed022606e80ed004e42345ab8423129e02240aa84cd099e397426d811d09f60f9c12f80cb013d05562138957009e14b40978ccb009e059c74187671dea0044725411d823a0e2415e8a65057d022606e8027211a2d5c211894f130213d427d8089099a39741d4825e8113009c4c084fb09de0ebc0a980dd051603b4213804f211a255c5ab842301a214b486685510aae15c412a80e505f20fdc0878043032e18fc6658089025f35ec0088d4c811300040b380f70ef21e2c4008133025e10bc218833508de05543c9880b08960eec044889e81bb009c2fb82fd03c613d427d82e905ca037426982de81bb009c2fb81e305ca0ba417e84fb09ea109c07683af02a6253c0eb84cd1cba097c20986870196210c0cb809f0f0a094406e808283af009c2fb81e305d20bf427d908d084e2cf486685cb0ae203a412a80e505a2210c021896d03ae020a076c027211a2d5c2118ad5096210441f684f509f6097c2098a1705a6009c8468b5708462b54258841107da13ec27a825f0826285c4a780cb013e0e2426680ed1ab600a46a643ed804e253c26584db16520ea620980cb142e037c04f40ed875217bc296804f004e42342138a0315aa12c42088b57084613d41f683e70682285c06582cd009a079457a8211098e0e4422089c9062210bc3ff88031ece1e340998f8701d90ea629d8ad5096210442628027211a2d5c21183af02a6253c213898109ea0d0420980cb142e0fdc04f804d132a27b404182ab07522e5c12d4411804e17dc17e81e320aa13d427d82e512da07f412f84ad1509100e3918704877f0efc008800f19990fce1978c5c87bb388c0078ce8877f35140068cd087572d347084385865e31740068c30865f00440078c2c82f300440078ce281db316c0088c6881171384197808a817f17cc013840f07f20fdc2328608809f02fc0bc804f09fe42441c9404f809e03b462641b18bd21722027c0bf02f203ac076804f03820e141d5834903610eae0278179070a2eec07681b1803606c21c2c0ed017e05e41d785f3009e006c57883e50bd2330c5b08c9283bf0b4c4f582bc8363331c3bf8c8282f303b4665414f8f5a1f0448140ed836203b405f804f0382053c0bc82dd06920e141338479002e1d5448b882b03bd0e1600b838482f303b41a8814f036202fc0278393177605e21c9cb5709fe00c446c80470f02041c2658a790a662ab427643858b0235aa0a7c04f017e053c17080170eaa1eb40e581e501a90d262c1874f06560b2c17783710891053e02780bf01da03ac0d88bbb029e0d242f4837f807e149c0d6414f86a2053c85843499276005c3aa8b2d1d7e2d8474642dd89fe00c43c090910a76189c55681ff008e18020ffc4ff2122061a0efc6e10d0106c607680bf009e07041d785f307ca2bc44bf8293145a2ebc4e4814f8622053c0bcc0170eaa2cb46b6414f85c2063c5508dce81db013c0a780ed008e05e46d341ad875e009c404847b125505e617089171eb103b602781c1017e) (ReplayFast.packedGroup 6 0x73e12e87d10cfa19ec5484197933a1332044ce3f0cea02240c5c02d1c6104b61948a668147045445780a281ff0ecc0a983292152158451d89290a7a03fa051ce4b01130454457834f0146062c1b08089022a04740cb8427039e255c2388c651c1e389c0968d4e839f0474000888b00c242a42b08381039d03c61d989b28113062c0518001069e045445c82c7014600041a7818b11720f5c1b084270522222c08a81970a4e0a4c0e78b5712ae11c40008c650112383c0b382670352233c246902101e21fc47b24293869e0ecc0388114832f0d3c1d989b30229062e1a78115032e04761d9807081470d3c08a818b01462c74491895705260adc3a18923163a317c1978e0510520472149c34f022a062c58e89230e9e0b6c176829305f61d2462f89151c09062e1a7818b06c20dfc1bc438181c228ea1bfc18b06c20d3c08a839316ae0dfc0fcc2ed0fa60b045be8321070207e41124393a1520bb41bf43619f920d3a0c5c19706c238e41a7811507a60e540f785450a5a062c18883811b6a31944438d4e8703266c3e9827486c3244c71c429d84ee06bc8548561131a175c174829d08710cbe58e8923065e0cac533836086ff0a4c17d41cf80c20ca42b08be7039d0de615b82fa833f067c3624361938e351a16ecb830b9207b417682c121522df45a882dc86b7100451b42c580ca0ecc4ae412d84ce04b41628b5886a711442b342fb88e2109c39b82fa833f138480488d116910536032862f080e11fc22a819f0a62053426c841d07990d3e71e81151c822c743a7888f12460cbc63082db14060d3c6a481670f990d3e176833b8186381a088c111086a128a197c47108fa317a17dc335136a11c462f4115822a39220b4c69b17661fdc5734115822a386a08dc5f115d9045671f816906a6045408d8317056e0bea162cfd307720cea08dc353022a05a471f82b7023631920e6c61b12ad046e1328471084e353c5bc87f120423dcc4008b590236255a08ac16906a638fc08a81cd1c1a0c5c5ab82f918c5086e00c8742831b17c4288411582d20d4c71f81151c1e0b14676821a822b0d4c0b48e3f031a00bc57682ed0be2389c72281150032319208ac40105820c4423883b3158e0f6c3f8800b1ee60454455832e82d338dc1a78e3f031a0d6c4af8697076631940b48d4f1b6a016459a895d1c1d05a61d980630a8a257426784ef02d220fc57f881c86b738fc4af83531c7e0d3c1b080630a8a0c5c26784ef06b631921b0cdb518ca265c6a7435b907e0c4452a82c086a73f2471f405f80be3e121a7c42b1c6d05061a6814086930bb40f687d316fa289416c42f985da01d416084ef05f10cfe70f895f1c4d0b161628e0e86771ffc59f433580321f7217eca3d151e26820ffc32320d906367248e1b1c7e07fc0c681cd1c19063671f82e1031a00746a6418d9c7e0b840ff818d14560bee2388d4d18c626fc5ba826520550b860f682ed17062df42e482d9071e0e7c4f4898f051907fe0ff8e36831b38fc0ff8a15062e063430d82e105f6133c296821b1c1d0bee14988b909de23c463182f9862220fa170c3ad0f610b763e982d8843711c421887ff1ece1a9c80a821a859300bc52e429785da045c14b84d70ca613c20b2c16509de01d2162c16918c9046e02a811a856f006400e8c3a8527006400f8c5a84ab2fcc52290c2844f016453d845c8437098c7ae406f88fa01ba0ffc1ff1c7d084623e867e83ff39340ebc3cb14e505e602c817880db01b416041d18652268a073caad09b60b3407341ad84da0cea0cfc065022210d419f4197832e38da0cec00f11d1065e0c78e0c832b11b4037418f814a39320c6c3171c71061e58e8e3882f3115c1e484911439028631d80a10f2105ce2fc85dc829b18b402f8353089e10ea09ac40111d104b623e88308237273423c826512de22aa048c4410e9a1e2c8108167110e04b4214814b0702024205fce0d0bce39ea045c0530ada15c444b404f8cae1332016c96b0059011e10181ba8073003c3aa402d950e00b46568039009e17a402381bf007e0e240d6404f80720b140168f37005a022c2f9897f1b1a013c0e0808b0be625fc1d7803915e20f9451689c90622053401682e1031e3aa2045c08b009e070401c802d075e0b740878de516ae02fc6c6816705c207041458ea904c215a427784cb0b1a1b544ad410f8526175c17d404f805a013c08d8e6f075e17cc01c8af10066078c164823505d20d84087411b805a0ebc02785f300722bc44608a2d1cda00cc4a6835a809f022c016804f1cda00e482d83af0bee00cc4a682fd03c6415440f8225165e26b457c82a3037606e415c843e809f13fc0ff9091023500e601c8135009e00b4656404f807204d40168e37007204d4016804f02bb00a479b404f807200b409a8e370072013c09ac19d073623bc267404f809e00b47378195009f00e4016804f011700b479b404f806617dc57683170a0a013c4ab84c31b19013e006808b009e33ba099c927160e1caa06ec54500c6226201cca87005a00e40998c5f1c7217cc06e8e0512fe351c18b8957029a385457084ef004e260206ec8c10be600cc17e81e320aa198427d82e505be134c06e4133805a32b401680391e6e063418b8957026617cc26185f312fe363201cc02d02ba00e471a8e1f1c7200b427f82fd1c0a317c18b818716ae))))) (q (q (q (ReplayFast.packedGroup 6 0x255c08e827302ce00540168ed31d3e154c479852d001a402468e425580660c5c5ab8127005a09544578275001a09646b88d05022e0bb44e94275824e00cc0168427062e2d5c12a88af04ea09641a4898884b300b41708d808257099423c812b04b109d60168d6105c23a1212ac427062e255c0b3801520aa1e1c12a825904e700b478c425988f209942a989ef0a5a0c4438287090c560c9a12ac195041b00b474e419b8ea21dec36f86e101f1065682a87870e9e160c0aa832b0c7209f40ec822b04863e820c0c57505da2d2c37340358e9e160c0aa832b0c72076401a416d805a0b846c14151805a360a093c033012200b45c08f02812300b44af8f00806700cc65b4035824e08aa019c033012217d40ca4033806613cc01a801116e62e047924091806600d45c0809102a23c9c008839303023cfa0a8c091006622bc7598d9702ca3d1a048c03317020eac01a801102a100ce7a5819b17023c9410682551e1217d45c08035075e00cc0b682db077200540088a6f0e923f1c11985c1042a024212ac2691d6508365c08f25115e3acc7848b81006a00441068a030066293a106c8f31e8d076e6d088d51b39071644782ad0e9d069613c806504b2278431985f505ca089446981aa82c318ec589816083373c242fb819595da365a0b0c02f05da07bc0f6827502c20c1c0ed4161825a0bb4017806513c209d41ce81da806b058401a8b811916066c2fa8195041a00941bf41958bea06545768d748337058401a8c8b17020f5c1488ee91dca0714106905515aa07f40cd8ee51daa11cc1eb80eb09e60eac28489c30fe2220c0d28f7300e22b2474441c59dca06540cdcd7505da05943a78e88832b171c76a41858bea0c7c092c02503a9021e13c8635135d01be5b983351db500d665b816100de2e0400680351e9617d401281d51a5d00d67a583d7052209cc012800d075a34bc14b8a5b15aa415428481fd109e01c45018185006a17945c489e30c5643b4233888107fa066c2548f2508e619943f88801086214b42d286f7057e11841c4871a806b0f5c284834f02ce13cc01a406f82c232dc1b0826f0752021c1b0806f0032179409281651e4611cc12a41258bca0a72037cb8700dd021e13983610752021c22a81c510820ff42ba841f032a01bc0928f4880df01bc758419588aa14fc0ca8ae286c332dc1b08b811e9617d401283ad0c622bb42d382db1b2e0e041dcc84f14050e06279890686c30ea41b08c7b196608e465a82730d5a00943fd83d7094e0a44652847107020f5c07584f30a122aaa1c0c38118890d8600c83a904e62e041b0847307720d3c5c18254869f35946c98d95069e364214ec29d1b2d0ee643987f707572de427988351e450ea61d68070853b21cc3fb8807148e0a74791439b85820b0c188881482cb099423e801914ce0c444f78165107d0e4e2f88aed1b3109d6176802f04ea0c2454b438185da22420d3cb73066a3a9a0b0c1611e1100d64a0898b034a069c4a4896100d20b3401a88a112a90dfe77481d5a0aa2b540f182e505bd05867738905170600cc2fb840f120a144c0ea816108161484035892a86f709d4160437985ca09d2134cb21000a41543188279065625941348582855b24c45014087810e10d4156435b8fd61fdc1ad43778dea142a1b0cea11e423c8c78f834f88fa0dda197c6d3188d0ace63f82b318790bee6608c49003a1d0a0b7cc7d190205bc63f42b3803a2dea158c7cb00990aae0f285fc853b13cc19a42778d5621fa0fdccbf11aa33120d5c3b10bea217a0c1c5d30b91054e6568743198d044e1d68152808b01140b140ef801a1d5205ec00d0e8502260448e2e813b17d41f2405d8eaa203202dc96b00b609dc02e90191e95016e04e80bd1e123d2c0c185f515da281c17482831b2e13cc0778e3f00b6044c79e409d9e123d2c05e862b065e0a744c7809d12023cf427981138d1a3b9a04ecf4b013a365a05eceb303f617d457685091e123d2c4898a6903ca281c17485f515da0a0c01586310cea021471f898f0556007402d81131dc613cc05e81ab15ba3ce20d5c5f5202e17ec07a4113850629a40158f4b0bea2bb450382e900b6244c0f282b10225016e02d820c822708e431881ab0f3a3dd408982fb1dcd044e78f81131da90ac6141891c855736146c982fb1ae907ee7598f09053a07ec489898f1dce3c947a38f4302de3cf204ed05514ce07b418e809c83f700ac7a590550be2099c57681e305ca089456a8d97131e34bc7738f43177220320c1c5f515da18c45348a0720aa099c35d85df03f6103438c834b0cd502f643b818305560ac4159887510d2221411c80bc8307103438682b910ea085443d409d85da00ac42b81fd044a076c18487d30216060c04e8afa867b07b435e899a865f00ac2f8826704fa078a0b7c44702dd016e02d8b0885f700442fa823905f6111c4e8864885f71d8c518880c855b0fbc1bd808684df17d4077405b80b600ac42781570bb2267c0f1884705ca0894137833d13ed0a761a78e2a8537017413b802b053a0bec19785d7053608b44ec832110a20ab411282e513d10cbe17d829d00ba09dc015894508721d041748337044a0c6415f834b04510bee02e827705da266c4a28b710bae0c1c39f42b781821d6a149c0c10091099e2f887ba8243048431041cf839e283c50986770fa1) (ReplayFast.packedGroup 6 0x2bb40308063805a21b42968a2116021c9c32888c480c3257c1348ea880bb0054019806f00ba048c18b806100c62bb417680e107e20b042778323012a0bb4160831116fa3cd441a87f11ee6087c12e81fd1335018e030803300ba0c5c03780150246018c6d2809509de133c29682651b1e1b7c42e409584ca11f400c873b02661fc481088270126025434084b30542163c1b381770db21e5a031c02d0a8a018c2678a2109de15f40a48311107e3692030c03300ba0c5c030812d019a3b0a070c2ed0582133c09e8074819b005423e803300ba0c5c03780cd00c204b408d801901c23a3c0088eab158e3af2070c2c900b9018603780150066017418b80cd01ee13bc6b784cf0a7a132c03080e1065242a42b0806117ce2a240a082d881ef35bc0818d8e819b03741f8863b15da35ba02ec03316ae01bc00a80f7024e0174086815080bb00540938a0301ee084c0198b5700de415402e8da302362bb41768b8303da299c03a87d313a613dc2eb8b7d09de0b84112802f0a5a14cc37d8341132a0334095801102f2069419e82a30552020c335844115263cba095c86d1db500be57685d700ea00bc13a405da0aa1e1c00c847d02ca0584008812b066a13bc26584d1117e10046c380250be2063402e8d8882c30584006818109de132c6bc84e119b106060068265003220fc09987f120423dcc4008b1b119a35cc66a83a11b11058600c812b1b19049e07b803300de00544af81271b4a00bc253412796ae043617c8da681ef00cc5ab806f002a03dc086812702a336940b08ef5002201d427782ed16fa0b0408d815102f300643ce87a31eea0d6c41a8f2882c30b741704127806600540378b5701ee0434093801102c20bb403a82c116fa13bc09987ed0f3605460a890310679058619a84ef099e14b44388d8e824f00cc00a806f16ae03dc08681271ade0b847484127806600540378b5701ee04340fc8da6821b006408681610022049c7538d6b08e6046c5638eb882c304340ca8d6b05c23a32086c019021a0044093816100ea13bc0d341618e86358a093c011006a1f3c3d0410d80320654086802f15da01d42eb82e11d0e222c0c084c90e0104366b18d5f117202f466740f780662d5c037895f01ee13bc03a810d024e35aa086c06f002a00cc5ab80f709de01d426584d10032257c23e810d002222fc2008d6f03de09546ce410d80de00cc5ab80f709de01d44af802d02f235ea07bc033002a01bc4af80f7021a3b0c093c1611b490436008895f02661fb43cd82c51ade0bb419e82c116fa40c207bc06f01ee3a3c0b08d7a81ef00cc07b82e11add03de0b08da680df00cc30d806f1702049c00a8033140613cc00880190e921ddc3ab87eb02ce0ed4075802d120e03dc16d82f1057a0b0416183111f02221c1db82370a5a157c26784cd1442134428d85b307820ffc85a90b880df00cc30d801509e600545c08a03024e00cc086806f038a003477a86c51a6907160868b731e6901be00a81271702280c08680eb006601bc00681c51db611cc41a877d04b1071601683b312ba34d4804853b06ee1e22037c0190c262dcc0378a3f170e3cba086c47d04ca0434099c019161900d682a87870069049e00a8033005a13cc093842708e620d414887f30ef6096409981c501d613cc14b4103a152040c4364297805a21b42968a210afa0d6476241c589e62d5c0e28a0284b300b414884f301d60c5c82a864f14061e1c0e2c1671046264c4c582db0db60af45ce8990824f049c5c080150022071479b4255923a0de432a41279702095476f803304aa049c5c0801509e63ccc2f285c91e6a349c006833484ab049c5c080150066071412a8e870b563b6212ac2550bca172412c41c589e607140d34259801a16ac67c425597763a92121c02d02f1085631685e508aa210424284350929049e00a803317023cdc01682910c7e03ac18b90550c9e280c3c38167024e2eec753412789e611f44c986e10a9d005601981270bea2bb401680151b01077638885dc839b16dc28540158066005409341a587360af200ac01502d9066e82f86ea82db00b478e40918bea0e540d281dc802b0c5c4af8957012217d4016816d002a00342fa802d004a075468d4015802a1d5453787c103360b6c15e82c105860c447c182ab043d066e11980150e9a4084439880702ce241c55084ef042a133c047852d016e2274217814b145105b61348e9c82a3004417687d306f60cf2093c19b02da0044019802d0486049c78d802d0766054417682c116fa0c440e6833d06d61ec419841cd8f3e3dcc4558e9e824f049c0cd8243006605b40168f1b0022109c01682970399040e29684cf02060d62121c11d0065066e0b68033005a049c2138291062e2d5c4ab9055076a00b4121819b04aa35fc74d802f15da2e0c53380750fa622d42eb84f709fa3c4c12883e30ce21bec0c084cc84ab0ed412a802f15da299c03a85d7062209641ef852d04eb13340c0870084b3090c1064255805a36020cdd0550f0e004401681671e32005423c819b1325090e82a8787002200b43a7832b0c7200d40aa89f104fa1e843d181d90a5a28c4568822b139a090c789416d84b20954019829d02da09d214ec255006600b4769803304aa096401682dd1b050a5e23c88c91d3d0966019861b04b109d60168ed284b300cc12a8127084e)) (q (ReplayFast.packedGroup 6 0x5c64c411d849e06ea061c8eb0e11010e0218029018617242f48a2b0095046e2718bde821b0164086410f84c6247a061c04314fa030a086c6370715040e2f4801f08e2053c3fa8a3107b61c2c59f40e5803e3ed40e482db04ba0df2021cf4b03620eb47be8f4b09c21334265810d0086164427083cf14fe11944c387210aa1010e0258f4b0b921794081810d09c2132c27785e10ba213342c8852d030600b41fe841b05ee0e9420f85350ae203a407282c305a2010c041823304b620e41c882a306621a8c16082db021e085c657811b193a326c2528c9e8237138426584ef0b92178400f82f311721ce2087ceab021e07a449282f30f3a1eac409410f98fa21b474b410d9e962e840c1845705ea230a081c3ad062a3d2c2e48b7f005a067a07cc01f003624fa04bc09711f2289207bc3870b3e24ba030c06108be106428a40f580420ada076c02d144103ae029889681c317d416f40cd929a0a7a065c457079102e60168b00812b008414940898766043a043c021106d00560d0801480b7016c0174081897e0ad203ac05709f1012e0258c6280e318bc038406b801e2942025c06b009600bc19d40718bca015c23389a304960f5404086710aee0d1c38f406b80963902030c4a90f7e097a025ce4d009622bc70d404b805e00b47188e4d009638dc0528e0c8097383401ac47302d100be01a802f005a012c051808880970184017804b1c9901860178c6300c200d2031c1c307a50186030802f0315018601780611c42028c2fa8aed067e351427980a31c4e018c1f24061805e018405185f515da3532030c02f01460184035807100ea2e0404a8e1480eb01ac03880a30bea109c04a85c701da00940ea8e1c80e3028c18b80871c3901ae05185f50c3601ac038800f004a2e0467281d51c7101c605185f5003201c41f2895f10e60d6c43140718426028c00c8e390c6636d443987490fee1ddc2fa8475104611b416d82c116fa2e4c140833080d7186c05185f5084e11cc1e18167004a078c16d87cc80c300bc05180611c2e09a47204061805e13cc05185f500c236bc035800f19ce00940ea8e4080d7006451f890708020b6c32a8e3a80c300bc27980611c6611cc41a886d15261fc429684411ee60bf4673800f138d018601784931c810176279886c806b00bc71f403393c6100a017c033002a01ac00a8ccb00c2005401785f515da3132017c033002a017482a806116ae00d40658c93195a22d4661862b189a0bb45c18a6700ea1f4c0178b7d09ee1bec11283410d8e118c334403580660054030805d16ae038405c80eb00e200d407b8349187900d606680f50e9e00d417687a315a2312207bc62b20aa1e1c07b40f5987a046c0b740b9988602e463c40eb987e02e463a40e18a86248c0178c3c819b00b463b8c4101730bb43a74061802a332c01980b900c2017400a80cd0bea0384092838481c3027400e87570c26324c1ad80f4819b00cc00a80cd0172018402e80e10022324a070c01d01d61d5c30980e1031a03e41ad8ca70e8632ea07ccc890e863242070c2fb195102e601980cd00ba005403880b9023a321205cc0e1003a03ac1d980b904d231d463c84f30d1a0acc46a8c7c817341543c380b880e3005401983b3002201c463a40b981f202e463c40f98c72160c3a7832b02aa0b0c0ec81a281ef1d3c195815504fa07643b640e1805a31dc4578ca2819b005466580cb92be00ca02ec05d002a332a02ec03300960172030c033002a01ba02ec0610426005402e803305c2313202ec033002a0174037801d195a331c0a988b9043101be0168ca080c300540198061019617d4576806f1879032e030801500660384065801500660b740668c4e81c3018400a80330196005401982dd1776313a065c2e11879018600a8033005a018413785e50b92032c0708c77190230bc23888b281c300cc00a80cd1995032e019806104de032c00a8c79195e03362f285c904de0b1a065c1d70429018603080150066012c665409584d20332035c317199501860308015006601ac00e8095001a032c64088b9185d032e00a80331776332a04ac01500d600cc6658bbb017101ae0198015005a31dc5dd8ca280c30054019805d18f22eec657405d802a00cc0eb8cca802b00cc30d8061006601742fa8aed002a0ecc03580950196038446a80f7002235e207bc0191af236346cd8473158d03862fa8aed019635e46c688b51b3d032e2fa8aed12be369a04ac06b006601742fa8aed0096369a035c03300ba00540358b811406032c27985f5012a00440b3802503c60b6c2a784731dbd02562fa8094819713cc04e85f515da02540318184812b241c16d8091804a078a035c05d0bea00540198b811406012c279816700321b1401281e305b6241c07c800d0ef61fcc41a8d26809709bc193863120aa17d457683b3004a07544ae81e305ca0b7c58b831d10b22c9c299841f009601ac065876f06810186030861b00650186019805d0bea2bb40308095012235bc066c5f515da00b413c8635019a16f42658519219a16541b240cd805a133c5a08a2081230254030805d0bea2bb40488d6e812b018402e801500662e04279806f012a3aac5b980111d2102567558b7310da003429690091a0501be2fa827903360ecc31a81dc80c300cc02e801500c209a42fa8aed1ad90186279809d0bea) (q (ReplayFast.packedGroup 6 0x1f42a2846901d206fc22d815b059620ec4cf83c480fb00cc01c84a7002601644af83b300763df4215807d05820afc16d82cf1996098459682170dba34dc6d382330e5e244405b800f011e059c6ec407d8066257c1d980391efa10ac01d821301da14e40a285c5094e004c02c8311027208ec041808108da029c41d807d0466094c05b80b10662032c1b48ba8810318cc0398059052a1e6421d81bf01020b3c16586a506d6019a065c03b1a6e332c00780d2816308743de8fd3192a0984049408381da0c4429683b31efa020c69b8da71996380400788868107084c0e0897b043e1ef46d389fd199501ce21583b31efa00e402c802d0bc6251c1058a590596093458b80ed0a7205142e2851d00a201dc03985dd0d6a10ea039c5d71266188201cc5e9019600fa019c3b3007600cc7be803900aa213c3d88101002603a4296854700e60354171825703ca080c1038037059e089403f83230882038a039c039007600cc1d987b11efa0404074853d028a14745568073005a13542e285470a5a0704235808313920c6c09c816905960552041c02d07220c8c83b82c106ea0dc43528ccb165a34dc79b8bb314a2003c0a5407380aa251c1058a59059601441e28073133d00e61d98f7d006600b401d81c100720354171825703ca082c1018207059e08940a8806b0c56207c19288650bf20b0429d86750e520b6c1758371028a1c0c26a86a5153a020c05b80b10266005c1308ac50f5a1b74047815f1a36003c559415f971e275a099cc8718663104097c00f0a0502c616082eb16ae007c07287ad1fb21b740588261006a023c6f281671b1902c600f8c931872003c1ad832e80d70ecc7be8b57025e02ec27e84f705d6252c1f1808280730ecc7be802d007602c40358ca1002e2cb401c8d1a80d700ec019806b01e6416c0a881c10266057c0bc87df05960ae4033822502d205bc0da80c90b9611ac58b84bd00a1057e09980351bca098400f803b00d6416c0a88033064a28b416082bf05b60bac1ba8ac501da3e843d685330a7618c436e8145042e1714119846b010606ec05b81e5011e06cc59b4133803e00cc01d806b20b605441d98f7d042600b40e0813302f2057c27784cb099e180432b85330dfe08ec28e8aad09aa11ac0b4839f20be0b2c1438481134a15540b0417985820afc4e482e70046019c1128169036a03242e5846b097a01320afc133007600cc03580f320b605440af816f02ef0b9c15c8b1882df008c82d802d057a289c1658067044a05a40da80c90561057e099821307663df401d803300d602c482d8151005a0704076852d0a6614ec37f823b028a171426a846b02d20e7c14389a502bd05a61e282250192020a099c21307663df401d803300d603cc058802d03820e441928a2d05820afc43e82eb06ea03b47d0852d0a7618c40a282910d9614740af8161026605bc0e7416189e6312a0afc01f198e3e6c3bf800f186903ce193905b0766178c1058a5901e6057c19282c11f620bac2eb80ed0a7605142e2851d12f102c61d98f7d006600b40b4406b87663df4019802d007605840588ca300d62cb20b0c02d192a0584769406b80d634da0b7c401027905a66498ed102c300d476e415f8bc606fc16589da82a330740cb4145805a2baa076c4cd0cb203b2074c9cf099d02ee097802d017616f426640bb8cb202ea071c2c105b6072c3d68a31085e3cda019c5e9007e232c0df84d9059e0b2c0718067064a0b041ba80e710ca175c01940e7919614ec1a0841f1715038e1d98f7d016205b205dd0cd01d902c666580351e6d019e11283c5008d010638485a3028900ee85882d3057a0da401d8ab701ce277201dc0e321620b4c15e836905b629e42f185e70ba6174418880670766010c0e08f7d016203a4198839905ae094c0af8935037220cc0f2803b0082134425385ff088211ac83085b7096a154435184cf09de02ec4bd81c70f523dcc10f8e8e81770af416d802d01763a7c3ef8ca2817719b40a880ba82ab1f7c665415396562d1c4f9414b88e611e47674125803e0492098c23f03760a94114412d91fe091450485d30372181415e83011631039e12282d481c7019c7a540b185a60af415f8369108e2b4c8408b1880cf019c4af80b080cf04b40338a790baa02c401682d3041a1f7c7be8ca08163010c1698ad521620c9458c82d52102081c3b980e30aee01cc273852300a1019e096801f14f2179c02181c102aa05840a9816908020b4c8588ad50b8628b418880e7006a019c62c8b1905aa42043b9823301c6134410e814b0f7a1f047ba878f0fd20f6c1de84290261019e16982bd05b642c41888a790bce28b42e18ad5003e17540e08feb03be21bc177823321022b0c10e80e304ba1ef403980670161039e16982bd07ae178c2f385d50ba617447be8b19073e417c16a908101ce1dcc173828701c6134403980510da210942db84b701da1a8c296822108e6190a0b4c15302aa29e42f185d50fb600d47be8cbc82a729e42ea8ea905a61f7c0a9416182aa29e42ea80431d1e3b7401a8f7d1925055653c81a102aa3c940b088550baa1f540b2cf7d196d058653c85e31e7905560218ee682a73df465641518c06162a0a7c63717c6166c5af41418e52030a09ecf7d194d04ce00f814f0fea28c4349412d865642c2095c247074d049e1e281ba824b) (ReplayFast.packedGroup 6 0x13342678659091503a60f8824f03e61c6440840e5853600ba065c8210af209fa063c0f70e5a24ba061c319064206b205ec0331c5a00a478840b78066384c0148e9e816300cc72180291ea5021e01980a51e9502062fa8081006639c2040c081015a38fa040c5f51ce101b621e8aef087500f645c80bd19e100d603286e508fe11140a68110804f00a4781401f806a009c008801f007a14dc01680c2807b25ac00f4027803e00d4014803d004e00a477b802d081e43b40148f43094a3d22013c5f3005200b41098ee912d2009c1d7884f00660704021851300da158c4958ba7067100f677b802d12d23cfa01ac01f006600b471f401f803e00d40148f1c806b007c0198e30803f007c01a803d010e004434b8080810f021c5968033014a3f24665408780220d7a01ec033031e00d600f803d006a00440148f2707663df446b8cae806b007c01e8011010e020401480351995021e0148fc91e95020629b8cb6807b020401983b31efa012a00fc0870162007c04380b7018e00cc0258b2d007a089c02180e4807b00cc02587df0586010c01e80ca81cb005c01480ef1a65032e11c86c3114e07a40068d28818f00cc02580c70c66090a063c7df008600a4109803301ba01b416d82ff042e0b64119834d1f7d030e0148cb8803f021c00f80b1806601f4025401f810e007c0588017008600cc0258029165a03bc68e40b18066012c0148ca2803f021c00f8033009600a465c8b2d0162010c69840b1801a1f3a00fc0b1003e1d5459680b78066012c059c029199502c602180330096003469280351871022e094808b00a6152a043cfc9010e02b60148f4a810f3f24040c0331c7d0086010825f018e122203ec0291ded01ae0fd8cc880bf11cc3fb88070b5e20d2029c0550182008424c80ac808f0ecc7f540458bd2035412b88b108ce43b431580448077014c3e340378c5643a2019c1c100fa017c2f3803306561f24123840508920b040dd837106020a94136828e8067017c14a80b700be24b401b808100fa017c2f3808f05c60b3c02380d50406079412b803b00660c943158461058214b416d83710e8a1c5c2a685b70b261b3c7d39051021e11040e380b10f5900ee02f85e7011e01f4315803b01f60b8c06a8257059e07940238087064a00e439487090a5a3e3407c80330076072c3d68a3100d61abc0078d2e80d73b544728430806f01f402f862b0bce023c035804710ca14b401c839121460b6c01980cb006e035412b805503ca1a440e586cf0f5a02cc828403780fa017c31585e7011e01ac02388650a820cb485183750e060dc401d80fb01aa095c02a80870d22127435286a90cb617640b18037109d020602f8033044e017c3e1807d00be00cc01d8080813f179c0478047049e0c74167871906ad02062f3808f01f618ac82d8047064a1ca443282bf05821c0c50c8371010215342da859307aa2a74352408194322e241ae8541093a107c352865b07a1017e03e8081124602dc02f8a870101017e019803b1a5e00cc040809f01ca017c34b80c281cb003c77340c38eaa2cb465b409f8102043403e408180fa020431c87c90656030c072809f0e622afc593409f8c721f24195809f07d20afc16581b703cd03961ba874e813f18e419587c901861a642c1822b059608fc04f822481c7082c07a40d38bc608140dd82af024102060198eb3010217a42ea803300763b9c697800f0a6e0592065c01f002e006c06540b780663aca040c081037d027e3188140810300cc75980e300663c94019803b1a5e00cc040800f016e034c00f8f0912d632da040c03b01ca3b9c04f808081cb3b9c7a381031e11038e16582cf00fa18c403383250281032e6be8b8d188902de2ad8f4681671104058ca31085e3c92053c01f002e328a02fc3b1003e006c092805f1af9021e02980c100420a14043408f859628d2043c0ab02fe1cba041c5e3059608240de4081804e147c2078acf0be62c542da80870a3612841fa407d80663d2a023c5e7008d01ce2728ab915b501ae1678c1a808f0894127804680b317140a2403380b2015403580330bd200fc46581bf09b20b3c165806720d20c8c0a4853d083e2e2c12f406b80aa2dfc19487c9146642a4529813106e20892019c03b00b200cc1a8832d218a151c848862b0cae19645cc4059807601642f481bf059e05440358223022600dc801406b80b217a40df82cb059e00fc26c802d13ea019c20b803301ce01761928a56806700cc76240598076070402e805900d604b40f7824513961ae4165832104d609b4226828e80d70174016895f006600ec0398e8f1d3e00cc01d84a70026257c680800f11d2100475e405d876600ec02e89b300ae2c8405d405d8076017403e85e701aa0b8c12b8207059e019c0a8803900d501f61d9805d1f7200b401980230076070474780811d3e00cc01d801f00f9020682d80f3007205440b7817702f101f6681800f033a0ff4200807d1d6e2d84751407d84161ac452c405d87663df45ab8033005a00ec0e0805d01aa0b8c0f2820b0406081c16782250176207c19285f90e523a3c03e8cf7025e358203ec01f1a020394007875280bb0ecc7be8033005a00ec74e802d01da14b402e801f1a02003c754830f00fa0f64474405d9d0a3a1c6af805d18e901f65b980b280730bac5a24033807600cc25380590072)))) (q (q (ReplayFast.packedGroup 6 0x1794204845f07a1014e52490a305fe18ac2f283ad018e1d1438c804505b100f602a8157133e0ecc427803d01fd011e50c8596807b211c2b08329059a205c04c403b844a090407740399ce200de01d8e63006e003c67880391c1a014c53c403780a600dc73f8047007a39d2023c02d1cd200ec7318401008e02ac6ad4047805a39a401d8e63026a00b47348019008e31c2029c02d1cd200ec73180391c1a178c73a80bf004231c43ea8e6d007f257c741403d93823a0a01dce711d0600e4706803f007238341d680371cfe18a486d80810362011201cce71005a39a401e8039003200ea01ec023001a004467883a11cc500e6738802d1cd23a0c3ab802112be31c402f8e6c804739ec0458e691ce23a0c193802312be39b2011c09d1cae00dc73f8e830c6208e445a8e630bda00e46ad802300a613f401e90090e0e1334678831109ba003428b841f1122079407e403d8a5a14cc01e4053806e39fc04e8e57116a398c2f684cb099e1374296853b007b06841aa841f012e33c400680a88073027472b88b51cc608e400e84f314de00346789009145614b44368c70806f39c4000c02d1cd2027472b80370002383401c8e63002200f46ad899700a500f638a80211cda086c6384039805a39a40008e0d00f639b401e802d1cd2007400c8d5b141a31c201bce831b7e000418b8e7080033a0c0008e6d12be39c2000c05d00720004220890c800300e40458e6908e200dc731842d0ffa3e3c000892d1ce900e60458e6908e2017401b8e631d0639ec22387630ffa3e3c0008e7514b2251c1a58e7b088e020c0ba8cf101c6003c01c8ad9044a0ff40624001880223ec00080d880bb02546388479006e398c74181a10032017422084471cf602fc49680d504ae39d40f2827720a1017663880371cc6027472b87af0c2a10040f58e74806f02541eb8e830cea39c401b803f882e17a401f84d920b6023c073805d00cd00de01b813f0bf102ae00e88e8800f001c4d940a990e200ea04ec05716423a0a04ace69011700b4738407f83de0c64190863b00ca226406e85870ab202bc22c822516ae2ab4079407b9d06111404e4079800e1ec2029cfc918e100ee6388021800e3df2005c00b000f001c019807e80130ecc73840078766043c03f80eb0116001c00480c100f20bba004c01f076600242ed810105de0da41b882311d69001e04580eb00fe008403d805305822df415e8007001202a419b8391012a2c243ae803a80f70b045be82bd000e00242ed8321044a0324120872f00f608b406d8a70811701fc055808b01e902ae1cf807f057a0afc05580f582020ecc7a540eb804203ac07a82e701160af2075c0090bb603ac16082bf05d604443ba822e822301fc00f83b3022103ae03f801f00420ecc07581119c2e00a408940eb800e00242ed83210632089406482410e5e08b408b8a708077030401d80db0e5d02a605482bd015702ac1818301012902ae1b483a3044a0d1401d40a98182001c004834301161e0c1b6822481170c24183809480ff0ecc0878e7080f3001c004837106e602aa010c3b3021e00847384053803e040402940218042007c08085db035e014e1d98eb4804300842ed8007075e00241d885d901823e9c05585a100f201fc196813701d627dc25a82af00a6126a03fc079073e0e64003802100120304055817f1f4e0afc843839f075a00241d8814701d627dc2b684b504a211aa03cc0070042002406080ab02fe01e415f8be7044a05641a5803a80f3001c0108009018202ac7d385a10bb606bc1d783b10bb20cb418d813701d600ec25a825b0936197c029c27b0d4100862ed81af0766043c00483b10bb207fc088839f072e2f9c1438289065a014c045807f04b60084075814307c6197c0bd80a9023e1a7c04a807920b900860ff83b3021e176c0d7839f050e0a240298be70012056c010407f83fe0ecc08785db035e0e7c143828900a603045f3800900fe418c2bd8021826e008408f809503262802088c1ff0bb606bc1d9810f02220a1c112831b02b2225401d41118bb606bc1d9810f000e0eb41d780090bb20a9415480c905460124026807f15ee418c39a852b097a1f2c2bd867904be05f4088828b16723e7431241138766007c75a4111876623744ba89c5065a3d2a087c5d50bb220bc02d40d38be2034a086c94d05d212b454182248217253415e8a9505d20f12081c1f7005d01be0378cca813b150c32389df1742114c26c8437029d01be037802f020501be081809d01c201bc00e8c4c813b00b4650895f013a32b2084d05b129a4154082c2d316310276081802f013a03864a681ed14ce0bb44a9409d813a331c081802f20aa1e1c82d81f3129a31342798f9b0a5a038453c80f71189038607680d78bd2049a04ec103005e02741d980d7145a253482d80e0820731c4080c0330052012a07dc1f5037903e6489802e81d3179c4a688bd01d2047207bc5e714f1032e05b8e50818f020480b40c386120c340de40718256012c05380c3017a1ecc00880711da5030e06183970bbe031c107817106160c1415d80ca81eb0e3c01180f68187030c07a40f785ce04640858a1b020903d61178231049209b2063c0c7046101461ca851d155a0142079c4f705ce0422046c4f3011901b60b5806c818f24bc1b780c681df272c09d89b0814b00cc052404f809e) (ReplayFast.packedGroup 6 0x4400f801d0066009c0004033801e09ca00ec02d003a003c010802f008a3c7200ec011001e0066016801f002b00047334011800600b474e800f803a0084017800f002217a400c4011801e008400e8045005d003e00e8021005e0054008800f0012000c1d98ef70bd200cc213863d0bba01bc02f875911562b2418882330582074c530403384863cda011c0330071007601c801f0021005600e800f002200540518009003e009c011401d801e3bca00acef3006617a401c80191eb100460018011022a005401980370bd2000c7628019929a06fc1678013a0aa004a00ac00f00063a3a008c00f0022068400180271d1d004601b80290079003e001803f0022003c7298033014600a475e400f807e004400c801b0006003c751895f1d79003e00183b30f8a31f422388e7009e2a4c1fe800f09de27e401281f512ba33f426580df009a01a454a4011803e00e401f80190092028c0088047002a01544af8d9d002200743094055916a0ecc09e404980a20384024405185a6042a024c61b076a01145c080ba808b2534004804520aa257c193905b01c20f140f98109024e06e40a8805901da174c2998745208a20ec53a404785da069201fc03f008700cc01c800d87661f14070800c807f028c00d88a500710036001802503ea00342e88a1103c20dc440d828d054e0e7c082875a80330024001803f034200cc02180471cf2395400c805a808f0ecc02387c500dd011e0d080090006011c00c8ec0808f00247aa40198032100423b847d0fae09943f890211ee6209c04988ab04220a6419984b306c608f2021c0091e9900fe0048043007e257c7a7403f81462e04452803e8087028c004800300863adc452801b1ca9010e00d801f014600440048e6d1cf239cc2388021008e2b1a004c0490bce0024021801f1d06095c47140498012010c00f801b1d05002e0058518808f00640374043801200f60018ec48077000c01680ca804f00bc015819080130024013905b01ee0544019809f20aa00e2013c027006b00840254027803600a401c401b804200ba009c1f3024d00360fa8025076625740fb802d01f6238c034804d0092030c58b8aad01be06c421281cd0995002e01685bd0171001e2be81888007014c0018017005203c46d34003800e000c029807d002d001e029801b0026001c006875700be016a003c00b0006014c0098427000d002e005806f07660c52005c013084e014c00d8017005200cc1d9803d1406015c005400380060034029801b002e00a4009802d1eb21d0c78e4003801a014c00d80170626000c058400d80a6005c014800d004e010c69b4027802e004403e8052802f014c019804b163a3932009c0530066004c00b8027009602bc0514027802e01940298027002218ec05283b3035e3dec7dc806f1b4e018c7004027802e014c05280131dee010c01a8d37015e00340378027011a369a013c053002e029477b804300fe00d200bc0530066005c0c3804a802f05740294013802600b40298033004e38a2009c053014a05b2005c01100a600b44398749100e1fac7e9800b0c6a1ecc00988d51e6e017c0284007804200cc0258101005a3b4c78180071a39004e0168f2d00be02f2005c16710e600b4005805f03523c6a005cf0310523cd2003c0210052004c213800d0342005c0038a0300aa01e44a7800b0076152400f80b6807700a400685490eae0744030400b805200346cc808d1e15001e014800d0c9a1fdc023801f00763ad402b800b000e253c1f58d99019e3c2a01dc00d003e0704016803b019620d46768870808f0084059401380de32e2005c0470026002a023c05700a600a4023894f1e15011e326805300523d144038199004232e201dc00d00a600a401d80530042011c3268061084201ba030c7eb100e014685b8f1680770ecc0918057001a03440298029038218fc31783eb134609741b58021000e011c22687b3051e01c433a806b10ce076a01ac03b00a6029401a8f4a8077212c02980a51e3a0f5c01d806d00c2019c1e98539085601440a2403b80c2014c1eb80a51e9618ec1a983b100a60e541e981ef08b200ec28e839f02a601d4374850e80eb00cc0e085eb02e501b6032863b00a6070403a807715e627ca01dc319064200ea030c3d700da090c030406d96fe0282033c08700a50186032863b08ae2d2404d806c80b70084037400b80ae002a029c05300b6027202cc5b700b1017626086cc80b7033417483210581014e072809c809f00645b04035805a00d2023c101014d0116004835080830ecc0874015810a0052018c021020500ae015802e801300241d689e3006217d482a808901d2016a004c88f065a002485885c3008200242e1832d2162016c7384041803e00a470b40098c5600242f380791492428c17f82d9071a010402d82ee8013428c315832d14920bfc00489090e060dd4020805b00f20bba004c0330c5601040048a631ce1002606a80550c56010482d8033214626b482a8009103e031c4a7892d0bf101061968547009e1c1a018c5e50062172402283168063278c2f283ad1492428c17f832d0c56031c3a2871700a600c42fc80610a821c2443280410b46166c17780db020e00140a4403180a618ac52490a3065a17941d680c70e8a1c5c17f811b00ba011c12f870910ca01042d1859b05de036c018810680bb)) (q (ReplayFast.packedGroup 3 0x405c002802f14d2002410085ea800b042c00182e9000217d457682e500120b3c169822501a609c45468005001a257c0d586330bd2226402c85390e4a2a6435084330e25003600085f500060ba417282cf044a2bb44d68a8d05a60544004871d05720ecc00690170c6217a40db870700b214cc822883a801b035c05d4003800217d40484001801a010c05180030002007c0148ec4800300e40188000801b00340008655001d0036000800f0be2002401682e5001a00bc133820100e600442e9827d1e390046090805d0c45003e00c803a800300b40078011003e0054000801d0bd206fc16782cb001e00b40098f1c8003) (q (ReplayFast.packedGroup 2 0x2572000c01f000e000402980ad002d001e0008eb2800b1d6c1678069021a0e0a000c00500420004080803c800b007c00040038042008c0254001807200040018005000e009411a4007800a0ecc4dc802e800b000c17480010bea2bb4003800501f200bc01582830012002c05a4009800a009c00083b30bea) (ReplayFast.packedGroup 0 0x10072006c0d0803500060144070894d004a07d4020810b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34756 : (runProg 6 (evenMask 217) (s34756,get4 s34756 0) p34756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h59 h68 h70 h73 h89 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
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
  have u121 := (R u57 Z2893 57)
  have u58 := (R u59 (R u57 (R u49 Z2895 49) 57) 59)
  have u61 := (R u59 (R u57 (R u49 Z2904 49) 57) 59)
  have u41 := (R u59 (R u57 (R u49 Z2907 49) 57) 59)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u68 Z1025 68),Z5528,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1821,(R Z6628 u61 61),Z1821,Z1821⟩,⟨Z2647,(R (R (R Z7487 u58 58) u61 61) u122 122),Z2647,Z2647⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z4620,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1192,Z5755,Z1192,Z1192⟩,⟨Z2004,Z7114,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7629 u61 61),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z556,Z5091,Z556,Z556⟩,⟨(R u96 Z1444 96),Z6148,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R (R Z7235 u58 58) u122 122),Z2233,Z2233⟩,⟨(R Z3152 u121 121),(R (R Z7773 u58 58) u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z765,Z5266,Z765,Z765⟩,⟨(R u32 Z1628 32),Z6404,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R (R Z7367 u58 58) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,Z5562,Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R Z6688 u61 61),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,(R Z7524 u41 41),Z2677,Z2677⟩⟩,⟨⟨Z342,Z4778,Z342,Z342⟩,⟨(R u32 Z1221 32),Z5811,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,(R (R Z7142 u58 58) u122 122),Z2027,Z2027⟩,⟨Z2835,(R Z7660 u41 41),Z2835,Z2835⟩⟩,⟨⟨Z614,Z5145,Z614,Z614⟩,⟨(R u89 Z1503 89),(R Z6206 u41 41),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),Z7267,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R Z7798 u41 41),Z3208,Z3208⟩⟩,⟨⟨Z883,Z5306,Z883,Z883⟩,⟨(R u96 Z1653 96),(R (R Z6440 u58 58) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z7391 u61 61),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3860,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u70 Z1124 70),Z5597,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1924,Z7059,Z1924,Z1924⟩,⟨Z2748,(R (R Z7551 u41 41) u61 61),Z2748,Z2748⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4900,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5859,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z7163,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,(R (R Z7679 u58 58) u122 122),Z2872,Z2872⟩⟩,⟨⟨(R Z665 u73 73),Z5202,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),Z6276,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,Z7307,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7823 u41 41),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z5389,Z936,Z936⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6484 u58 58) u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7422 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1160,Z5696,Z1160,Z1160⟩,⟨(R u70 Z1963 70),(R Z7088 u41 41),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2777,Z7593,Z2777,Z2777⟩⟩,⟨⟨Z504,Z5053,Z504,Z504⟩,⟨(R u59 Z1380 59),Z6106,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨Z2171,Z7202,Z2171,Z2171⟩,⟨(R u59 (R u57 Z3012 57) 59),(R Z7748 u41 41),(R u59 (R u57 Z3012 57) 59),(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨(R u70 Z715 70),Z5241,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u32 Z1578 32),Z6350,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z7334,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3337⟩,⟨⟨(R Z986 u81 81),Z5459,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1796,(R Z6574 u41 41),Z1796,Z1796⟩,⟨(R u113 Z2551 113),(R (R Z7458 u58 58) u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1030,Z5537,Z1030,Z1030⟩,⟨Z1845,(R Z6640 u41 41),Z1845,Z1845⟩,⟨Z2660,Z7496,Z2660,Z2660⟩⟩,⟨⟨Z309,Z4732,Z309,Z309⟩,⟨Z1196,Z5765,Z1196,Z1196⟩,⟨Z2013,Z7129,Z2013,Z2013⟩,⟨Z2820,(R Z7645 u41 41),Z2820,Z2820⟩⟩,⟨⟨(R Z561 u73 73),Z5107,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1451 96),(R (R Z6158 u58 58) u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u123 123),(R Z7250 u41 41),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3157 u121 121),(R (R (R Z7779 u41 41) u58 58) u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z773,Z5284,Z773,Z773⟩,⟨(R u32 Z1636 32),Z6416,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z7372,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1089 u81 81),Z5568,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1873,(R Z6700 u61 61),Z1873,Z1873⟩,⟨(R u113 Z2708 113),Z7531,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z346,Z4818,Z346,Z346⟩,⟨(R u96 Z1236 96),Z5816,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z7147,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2839,(R (R Z7664 u58 58) u122 122),Z2839,Z2839⟩⟩,⟨⟨Z628,Z5160,Z628,Z628⟩,⟨(R u89 Z1509 89),Z6242,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2285 112),(R Z7272 u41 41),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3252,Z7804,Z3252,Z3252⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5332,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z6456,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z7398,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3864,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1130,Z5652,Z1130,Z1130⟩,⟨(R Z1948 u6 6),Z7063,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7561 u58 58) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z4916,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R Z1333 u58 58),Z5868,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2110,(R Z7169 u61 61),Z2110,Z2110⟩,⟨Z2887,(R Z7734 u41 41),Z2887,Z2887⟩⟩,⟨⟨(R Z670 u73 73),Z5216,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1549 96),(R Z6290 u61 61),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R Z7313 u41 41),Z2341,Z2341⟩,⟨Z3319,(R (R Z7829 u41 41) u61 61),Z3319,Z3319⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5404,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,⟨(R u112 Z2483 112),Z7428,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4028,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1175,Z5706,Z1175,Z1175⟩,⟨(R u70 Z1970 70),Z7097,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2781,(R (R Z7602 u58 58) u122 122),Z2781,Z2781⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5062,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u89 Z1397 89),Z6118,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2184,Z7211,Z2184,Z2184⟩,⟨Z3098,(R (R Z7753 u41 41) u61 61),Z3098,Z3098⟩⟩,⟨⟨Z736,Z5252,Z736,Z736⟩,⟨(R u96 Z1599 96),Z6362,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7338,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3385⟩,⟨⟨Z993,Z5478,Z993,Z993⟩,⟨Z1800,Z6586,Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z7469 u41 41),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,Z5548,Z1037,Z1037⟩,⟨Z1850,Z6656,Z1850,Z1850⟩,⟨Z2667,Z7502,Z2667,Z2667⟩⟩,⟨⟨(R Z322 u5 5),Z4754,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1200,Z5785,Z1200,Z1200⟩,⟨Z2018,Z7133,Z2018,Z2018⟩,⟨Z2827,(R Z7651 u61 61),Z2827,Z2827⟩⟩,⟨⟨Z588,Z5133,Z588,Z588⟩,⟨Z1466,Z6176,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z7257,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7786 u61 61),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5289,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6424 u41 41),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z7377 u41 41),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1094 u81 81),Z5575,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7043,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2718 113),(R (R Z7536 u58 58) u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z350,Z4843,Z350,Z350⟩,⟨(R u96 Z1244 96),Z5832,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z7152 u41 41),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2861,(R Z7669 u41 41),Z2861,Z2861⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5178,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1516,Z6254,Z1516,Z1516⟩,⟨Z2326,(R (R Z7277 u41 41) u61 61),Z2326,Z2326⟩,⟨(R Z3262 u123 123),(R (R Z7809 u58 58) u122 122),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z920,Z5353,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z7407,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3509⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3874,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u70 Z1137 70),Z5671,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1954 70),Z7068,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2769,Z7569,Z2769,Z2769⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R u89 Z1339 89),Z5883,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2136,Z7178,Z2136,Z2136⟩,⟨Z2892,(R (R Z7738 u58 58) u122 122),Z2892,Z2892⟩⟩,⟨⟨(R Z692 u6 6),Z5227,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1559 96),Z6304,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,Z7320,Z2345,Z2345⟩,⟨Z3323,(R Z7839 u61 61),Z3323,Z3323⟩⟩,⟨⟨Z968,Z5416,Z968,Z968⟩,⟨(R Z1761 u66 66),Z6548,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2506 113),(R Z7433 u61 61),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4212,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1181,Z5727,Z1181,Z1181⟩,⟨Z1989,(R (R Z7104 u58 58) u122 122),Z1989,Z1989⟩,⟨Z2785,(R (R (R Z7615 u41 41) u58 58) u122 122),Z2785,Z2785⟩⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨(R u32 Z1419 32),Z6130,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u59 Z2208 59),(R (R Z7224 u58 58) u122 122),(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨(R Z3103 u123 123),(R (R Z7760 u58 58) u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z741,Z5257,Z741,Z741⟩,⟨(R u96 Z1603 96),Z6372,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z7353,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨Z1016,Z5486,Z1016,Z1016⟩,⟨Z1810,(R Z6600 u61 61),Z1810,Z1810⟩,⟨(R u113 Z2605 113),Z7474,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5558,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1856,(R Z6672 u61 61),Z1856,Z1856⟩,⟨Z2673,Z7508,Z2673,Z2673⟩⟩,⟨⟨Z331,Z4770,Z331,Z331⟩,⟨(R u32 Z1215 32),Z5794,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,(R Z7138 u41 41),Z2023,Z2023⟩,⟨Z2831,Z7655,Z2831,Z2831⟩⟩,⟨⟨(R u68 Z599 68),Z5140,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u89 Z1497 89),Z6186,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2261 48),Z7261,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,(R (R Z7791 u58 58) u122 122),Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5301,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z6434,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R Z7382 u41 41) u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3832,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1102,Z5583,Z1102,Z1102⟩,⟨Z1919,(R (R Z7050 u58 58) u122 122),Z1919,Z1919⟩,⟨(R u113 Z2725 113),(R Z7545 u61 61),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),Z4875,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u89 Z1281 89),Z5837,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2064 112),(R (R Z7157 u41 41) u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2866,Z7674,Z2866,Z2866⟩⟩,⟨⟨Z654,Z5186,Z654,Z654⟩,⟨(R u32 Z1531 32),(R Z6266 u41 41),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,Z7295,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7818 u41 41),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5362,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1725,Z6476,Z1725,Z1725⟩,⟨(R u112 Z2475 112),Z7413,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3878,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1141 70),Z5686,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1958,(R (R Z7079 u58 58) u122 122),Z1958,Z1958⟩,⟨Z2773,(R Z7577 u61 61),Z2773,Z2773⟩⟩,⟨⟨Z475,Z5001,Z475,Z475⟩,⟨(R Z1359 u122 122),(R (R Z5942 u58 58) u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2164,(R (R Z7185 u58 58) u122 122),Z2164,Z2164⟩,⟨(R u59 Z3005 59),Z7743,(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R u70 Z705 70),Z5231,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1573 32),Z6328,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z7327,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R (R (R Z7850 u58 58) u61 61) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z980,Z5429,Z980,Z980⟩,⟨Z1770,(R (R Z6560 u58 58) u122 122),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z7450 u58 58) u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4512,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1187,Z5745,Z1187,Z1187⟩,⟨Z1993,Z7110,Z1993,Z1993⟩,⟨Z2796,Z7623,Z2796,Z2796⟩⟩,⟨⟨(R Z538 u9 9),Z5071,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1430 32),Z6138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,Z7230,Z2224,Z2224⟩,⟨Z3140,(R Z7769 u41 41),Z3140,Z3140⟩⟩,⟨⟨Z749,Z5261,Z749,Z749⟩,⟨(R u96 Z1607 96),(R (R Z6392 u58 58) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R (R Z7359 u58 58) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3425⟩,⟨⟨(R u68 Z1021 68),Z5508,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1815,Z6616,Z1815,Z1815⟩,⟨(R Z2626 u123 123),(R (R Z7480 u58 58) u122 122),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3666,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u68 Z1027 68),Z5529,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1832,(R Z6632 u41 41),Z1832,Z1832⟩,⟨Z2648,Z7491,Z2648,Z2648⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z4628,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1193,Z5758,Z1193,Z1193⟩,⟨Z2006,(R (R Z7115 u58 58) u122 122),Z2006,Z2006⟩,⟨Z2816,(R (R (R Z7631 u58 58) u61 61) u122 122),Z2816,Z2816⟩⟩,⟨⟨Z557,Z5097,Z557,Z557⟩,⟨(R u96 Z1445 96),Z6152,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u123 123),(R Z7237 u61 61),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3153 u121 121),(R Z7775 u61 61),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z768,Z5267,Z768,Z768⟩,⟨(R u32 Z1629 32),Z6410,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),(R Z7369 u61 61),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3813,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1071,Z5563,Z1071,Z1071⟩,⟨(R u68 Z1863 68),(R (R Z6690 u58 58) u122 122),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,Z7527,Z2678,Z2678⟩⟩,⟨⟨Z343,Z4779,Z343,Z343⟩,⟨(R u96 Z1229 96),Z5813,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,(R Z7144 u61 61),Z2028,Z2028⟩,⟨Z2836,Z7661,Z2836,Z2836⟩⟩,⟨⟨Z618,Z5146,Z618,Z618⟩,⟨(R u89 Z1504 89),(R (R Z6222 u58 58) u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),Z7268,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3210 u122 122),(R Z7799 u41 41),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z894,Z5309,Z894,Z894⟩,⟨(R u96 Z1654 96),(R Z6446 u61 61),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z7392 u58 58) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3861,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1125,Z5603,Z1125,Z1125⟩,⟨Z1925,Z7060,Z1925,Z1925⟩,⟨Z2749,(R (R Z7554 u58 58) u122 122),Z2749,Z2749⟩⟩,⟨⟨(R u70 Z382 70),Z4903,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1307,Z5861,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R (R Z7164 u58 58) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2876,(R Z7684 u61 61),Z2876,Z2876⟩⟩,⟨⟨(R Z666 u73 73),Z5203,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),Z6280,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,Z7308,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7824 u41 41) u58 58) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z941,Z5391,Z941,Z941⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6490 u61 61),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7424,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1161,Z5697,Z1161,Z1161⟩,⟨(R u70 Z1966 70),(R (R Z7092 u58 58) u122 122),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2778,(R (R Z7594 u58 58) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5056,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1381 u25 25),Z6110,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2177,Z7203,Z2177,Z2177⟩,⟨(R u59 (R u57 Z3015 57) 59),(R Z7749 u41 41),(R u59 (R u57 Z3015 57) 59),(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨Z720,Z5242,Z720,Z720⟩,⟨(R u32 Z1580 32),Z6352,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z7335,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3339⟩,⟨⟨(R Z988 u81 81),Z5470,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1797,(R Z6576 u41 41),Z1797,Z1797⟩,⟨(R u113 Z2552 113),(R Z7460 u61 61),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3675,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u68 Z1031 68),Z5543,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1846,(R (R (R Z6644 u41 41) u58 58) u122 122),Z1846,Z1846⟩,⟨Z2661,Z7497,Z2661,Z2661⟩⟩,⟨⟨Z310,Z4743,Z310,Z310⟩,⟨Z1197,Z5767,Z1197,Z1197⟩,⟨Z2015,(R Z7130 u41 41),Z2015,Z2015⟩,⟨Z2821,Z7646,Z2821,Z2821⟩⟩,⟨⟨(R Z562 u73 73),Z5110,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1452 96),(R (R Z6160 u58 58) u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u123 123),Z7251,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3158,(R (R Z7781 u41 41) u61 61),Z3158,Z3158⟩⟩,⟨⟨Z774,Z5286,Z774,Z774⟩,⟨(R u32 Z1642 32),Z6418,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z7373,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1090 u81 81),Z5571,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z6708 u58 58) u61 61) u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2712 113),(R Z7532 u41 41),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z347,Z4820,Z347,Z347⟩,⟨(R u96 Z1238 96),Z5824,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z7148,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,(R Z7666 u61 61),Z2840,Z2840⟩⟩,⟨⟨Z634,Z5164,Z634,Z634⟩,⟨(R u89 Z1510 89),Z6244,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2286 112),(R Z7273 u41 41),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3258 u123 123),(R (R Z7805 u58 58) u122 122),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5334,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6458,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z7399,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3866,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u70 Z1131 70),Z5658,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1950 u6 6),Z7064,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2763,(R Z7563 u61 61),Z2763,Z2763⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4923,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u89 Z1335 89),Z5870,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R (R Z7171 u58 58) u61 61) u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2888,Z7735,Z2888,Z2888⟩⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨(R u96 Z1556 96),(R Z6292 u61 61),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,Z7316,Z2342,Z2342⟩,⟨Z3320,(R (R (R (R Z7831 u41 41) u58 58) u61 61) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5405,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1755,Z6538,Z1755,Z1755⟩,⟨(R u112 Z2484 112),Z7429,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4124,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1177,Z5707,Z1177,Z1177⟩,⟨Z1971,Z7099,Z1971,Z1971⟩,⟨Z2782,Z7608,Z2782,Z2782⟩⟩,⟨⟨Z512,Z5063,Z512,Z512⟩,⟨(R u89 Z1398 89),Z6120,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2185 u122 122),(R (R Z7212 u58 58) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3099 u122 122) u123 123),Z7755,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z738,Z5253,Z738,Z738⟩,⟨(R u96 Z1600 96),Z6366,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7339,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3388⟩,⟨⟨(R Z1010 u4 4),Z5480,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1801,Z6588,Z1801,Z1801⟩,⟨(R Z2574 u122 122),(R Z7470 u41 41),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z1042,Z5550,Z1042,Z1042⟩,⟨(R u68 Z1851 68),Z6660,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z7503,Z2670,Z2670⟩⟩,⟨⟨(R Z323 u5 5),Z4757,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1209 32),Z5787,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,(R (R Z7134 u58 58) u122 122),Z2019,Z2019⟩,⟨Z2828,Z7652,Z2828,Z2828⟩⟩,⟨⟨(R Z590 u4 4),Z5137,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1480,Z6178,Z1480,Z1480⟩,⟨(R u48 Z2255 48),(R Z7258 u41 41),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u61 61),Z7787,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5291,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),Z6428,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R Z7378 u41 41),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5576,Z1095,Z1095⟩,⟨Z1899,Z7044,Z1899,Z1899⟩,⟨(R u113 Z2719 113),(R Z7539 u41 41),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z351,Z4846,Z351,Z351⟩,⟨(R u96 Z1245 96),Z5833,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z7153 u41 41),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2862,(R (R (R Z7670 u41 41) u58 58) u122 122),Z2862,Z2862⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5183,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z6258,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z7286 u61 61),Z2327,Z2327⟩,⟨Z3264,(R Z7811 u61 61),Z3264,Z3264⟩⟩,⟨⟨Z922,Z5357,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6466 u41 41),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z7408 u58 58) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3875,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1138 70),Z5679,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1955,Z7069,Z1955,Z1955⟩,⟨Z2770,Z7572,Z2770,Z2770⟩⟩,⟨⟨Z470,Z4932,Z470,Z470⟩,⟨(R u89 Z1341 89),Z5903,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2151,Z7179,Z2151,Z2151⟩,⟨(R u59 (R u57 Z3000 57) 59),(R Z7740 u61 61),(R u59 (R u57 Z3000 57) 59),(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨(R Z695 u6 6),Z5228,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1560 96),Z6314,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2346,Z7322,Z2346,Z2346⟩,⟨Z3325,(R (R (R Z7841 u58 58) u61 61) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z971,Z5417,Z971,Z971⟩,⟨(R Z1762 u66 66),Z6552,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2507 113),Z7444,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4236,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1184,Z5733,Z1184,Z1184⟩,⟨Z1990,(R Z7106 u61 61),Z1990,Z1990⟩,⟨Z2786,Z7618,Z2786,Z2786⟩⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R u32 Z1420 32),Z6132,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u59 Z2209 59),(R Z7226 u61 61),(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨(R Z3104 u122 122),(R (R Z7763 u58 58) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z742,Z5258,Z742,Z742⟩,⟨(R u96 Z1604 96),Z6380,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),Z7354,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨Z1017,Z5487,Z1017,Z1017⟩,⟨Z1812,(R Z6604 u41 41),Z1812,Z1812⟩,⟨(R u113 Z2613 113),(R (R Z7476 u58 58) u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5559,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u68 Z1857 68),Z6676,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2674,(R (R Z7509 u58 58) u122 122),Z2674,Z2674⟩⟩,⟨⟨Z333,Z4773,Z333,Z333⟩,⟨(R u32 Z1216 32),Z5795,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z7139,Z2024,Z2024⟩,⟨Z2832,Z7656,Z2832,Z2832⟩⟩,⟨⟨(R u68 Z600 68),Z5141,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u89 Z1498 89),Z6194,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2269 112),(R (R Z7262 u58 58) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3205 u122 122),(R Z7793 u61 61),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5303,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z6436,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R (R Z7385 u58 58) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3854,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1119 u6 6),Z5584,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1920,Z7054,Z1920,Z1920⟩,⟨(R u113 Z2726 113),(R Z7546 u41 41),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4877,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5849,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z7159,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2867,(R (R Z7675 u58 58) u122 122),Z2867,Z2867⟩⟩,⟨⟨Z658,Z5189,Z658,Z658⟩,⟨(R u32 Z1532 32),(R Z6268 u41 41),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z7297,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7819 u41 41),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5374,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1730,Z6478,Z1730,Z1730⟩,⟨(R u112 Z2476 112),(R Z7416 u41 41),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3879,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1143,Z5692,Z1143,Z1143⟩,⟨(R u70 Z1959 70),Z7082,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2774,Z7589,Z2774,Z2774⟩⟩,⟨⟨Z497,Z5007,Z497,Z497⟩,⟨Z1360,(R (R Z5943 u58 58) u122 122),Z1360,Z1360⟩,⟨Z2166,(R Z7187 u61 61),Z2166,Z2166⟩,⟨(R u59 Z3006 59),Z7744,(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨(R u70 Z706 70),Z5232,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1574 32),(R (R Z6338 u58 58) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R (R Z7329 u58 58) u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3331⟩,⟨⟨(R Z983 u81 81),Z5430,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6568 u61 61),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R Z7452 u61 61),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4532,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1188,Z5746,Z1188,Z1188⟩,⟨Z1995,(R Z7111 u41 41),Z1995,Z1995⟩,⟨Z2797,(R (R Z7624 u58 58) u122 122),Z2797,Z2797⟩⟩,⟨⟨Z543,Z5072,Z543,Z543⟩,⟨(R u32 Z1431 32),Z6140,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z7231 u41 41),Z2226,Z2226⟩,⟨Z3141,Z7770,Z3141,Z3141⟩⟩,⟨⟨Z761,Z5263,Z761,Z761⟩,⟨(R u96 Z1608 96),(R Z6398 u61 61),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R Z7361 u61 61),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩,⟨⟨Z1022,Z5513,Z1022,Z1022⟩,⟨Z1817,(R (R Z6618 u58 58) u122 122),Z1817,Z1817⟩,⟨Z2628,(R Z7482 u61 61),Z2628,Z2628⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5531,Z1028,Z1028⟩,⟨(R Z1843 u4 4),(R Z6636 u41 41),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7493,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨Z1194,Z5760,Z1194,Z1194⟩,⟨Z2007,(R Z7117 u61 61),Z2007,Z2007⟩,⟨Z2817,Z7643,Z2817,Z2817⟩⟩,⟨⟨(R Z559 u73 73),Z5100,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1446 96),Z6154,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,Z7248,Z2237,Z2237⟩,⟨(R Z3154 u121 121),(R Z7777 u41 41),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z771,Z5272,Z771,Z771⟩,⟨(R u32 Z1632 32),Z6412,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R Z7370 u41 41),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3437⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3820,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1077,Z5564,Z1077,Z1077⟩,⟨Z1865,(R (R Z6692 u58 58) u122 122),Z1865,Z1865⟩,⟨Z2679,(R (R Z7528 u58 58) u122 122),Z2679,Z2679⟩⟩,⟨⟨Z344,Z4796,Z344,Z344⟩,⟨(R u96 Z1232 96),Z5814,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,(R Z7145 u41 41),Z2029,Z2029⟩,⟨Z2837,Z7662,Z2837,Z2837⟩⟩,⟨⟨Z621,Z5147,Z621,Z621⟩,⟨(R u89 Z1505 89),(R (R Z6224 u58 58) u122 122),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),(R (R Z7269 u58 58) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3235 u61 61),(R (R (R Z7800 u41 41) u58 58) u122 122),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z895,Z5312,Z895,Z895⟩,⟨(R u96 Z1655 96),(R Z6448 u61 61),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2453,(R Z7394 u61 61),Z2453,Z2453⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3862,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u70 Z1127 70),Z5624,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1929,(R Z7061 u41 41),Z1929,Z1929⟩,⟨Z2750,(R Z7556 u61 61),Z2750,Z2750⟩⟩,⟨⟨(R u68 Z385 68),Z4904,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R Z1329 u25 25) u58 58),Z5862,(R (R Z1329 u25 25) u58 58),(R (R Z1329 u25 25) u58 58)⟩,⟨(R u112 Z2076 112),(R Z7166 u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,(R (R (R Z7686 u58 58) u61 61) u122 122),Z2878,Z2878⟩⟩,⟨⟨(R Z667 u73 73),Z5205,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z6282 u58 58) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,Z7310,Z2339,Z2339⟩,⟨Z3317,(R (R Z7826 u41 41) u61 61),Z3317,Z3317⟩⟩,⟨⟨(R Z957 u17 17),Z5393,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1749,(R Z6492 u61 61),Z1749,Z1749⟩,⟨(R u112 Z2481 112),Z7425,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1164,Z5702,Z1164,Z1164⟩,⟨(R u70 Z1968 70),(R Z7094 u61 61),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2779,(R Z7596 u61 61),Z2779,Z2779⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5058,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u89 Z1388 89),Z6114,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2180,Z7207,Z2180,Z2180⟩,⟨(R u59 Z3018 59),(R Z7750 u41 41),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨Z724,Z5247,Z724,Z724⟩,⟨(R u32 Z1581 32),Z6354,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z7336 u41 41),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3341⟩,⟨⟨Z989,Z5473,Z989,Z989⟩,⟨Z1798,Z6580,Z1798,Z1798⟩,⟨(R u113 Z2554 113),(R (R Z7465 u58 58) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1034 68),Z5545,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1847,(R (R Z6650 u41 41) u61 61),Z1847,Z1847⟩,⟨Z2664,(R (R Z7498 u58 58) u122 122),Z2664,Z2664⟩⟩,⟨⟨Z320,Z4745,Z320,Z320⟩,⟨Z1198,Z5775,Z1198,Z1198⟩,⟨Z2016,Z7131,Z2016,Z2016⟩,⟨Z2822,Z7648,Z2822,Z2822⟩⟩,⟨⟨(R Z564 u73 73),Z5116,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1456 96),(R Z6166 u61 61),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u123 123),Z7252,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7783,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z775,Z5287,Z775,Z775⟩,⟨(R u96 Z1643 96),Z6420,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R (R Z7374 u58 58) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u81 81),Z5573,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7039,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z7533,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z348,Z4822,Z348,Z348⟩,⟨(R u96 Z1241 96),Z5825,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R (R Z7149 u58 58) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,(R Z7667 u41 41),Z2841,Z2841⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5167,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1511 89),Z6246,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2295,(R Z7274 u41 41),Z2295,Z2295⟩,⟨(R Z3260 u123 123),(R Z7807 u61 61),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5336,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2465 48),Z7402,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3868,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u70 Z1133 70),Z5668,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1951,(R (R Z7065 u58 58) u122 122),Z1951,Z1951⟩,⟨Z2764,(R (R (R Z7565 u58 58) u61 61) u122 122),Z2764,Z2764⟩⟩,⟨⟨(R u70 Z395 70),Z4926,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u89 Z1336 89),Z5871,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7174,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2890,Z7736,Z2890,Z2890⟩⟩,⟨⟨Z677,Z5223,Z677,Z677⟩,⟨(R u96 Z1557 96),Z6298,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R (R Z7317 u58 58) u122 122),Z2343,Z2343⟩,⟨Z3321,(R (R Z7834 u58 58) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5407,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1759,Z6540,Z1759,Z1759⟩,⟨(R u112 Z2485 112),Z7430,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4148,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1178,Z5720,Z1178,Z1178⟩,⟨Z1977,Z7101,Z1977,Z1977⟩,⟨Z2783,(R (R Z7609 u58 58) u122 122),Z2783,Z2783⟩⟩,⟨⟨Z518,Z5064,Z518,Z518⟩,⟨(R u89 Z1400 89),Z6122,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2188 u122 122),Z7217,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3100 u122 122) u123 123),(R (R Z7756 u58 58) u122 122),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z739,Z5255,Z739,Z739⟩,⟨(R u96 Z1601 96),Z6368,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R (R Z7340 u58 58) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩,⟨⟨(R Z1014 u4 4),Z5484,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1808,(R (R Z6590 u58 58) u122 122),Z1808,Z1808⟩,⟨(R u113 Z2602 113),(R (R (R Z7471 u41 41) u58 58) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1044,Z5555,Z1044,Z1044⟩,⟨Z1852,(R (R Z6664 u58 58) u122 122),Z1852,Z1852⟩,⟨Z2671,Z7504,Z2671,Z2671⟩⟩,⟨⟨(R Z326 u5 5),Z4760,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1210 32),Z5788,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2020,(R Z7136 u61 61),Z2020,Z2020⟩,⟨Z2829,(R Z7653 u41 41),Z2829,Z2829⟩⟩,⟨⟨(R Z591 u4 4),Z5138,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1487 u25 25),Z6182,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u48 Z2259 48),Z7259,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u58 58),(R (R Z7788 u58 58) u122 122),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5298,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z6430,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z7379 u41 41),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1096,Z5581,Z1096,Z1096⟩,⟨Z1905,Z7045,Z1905,Z1905⟩,⟨(R u113 Z2720 113),Z7542,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z352,Z4848,Z352,Z352⟩,⟨(R u96 Z1247 96),Z5835,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z7154 u41 41),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2864,(R (R Z7672 u41 41) u61 61),Z2864,Z2864⟩⟩,⟨⟨Z646,Z5184,Z646,Z646⟩,⟨(R u32 Z1522 32),Z6262,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,(R (R Z7287 u58 58) u122 122),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7814 u61 61),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z924,Z5359,Z924,Z924⟩,⟨Z1712,(R Z6468 u41 41),Z1712,Z1712⟩,⟨(R u112 Z2473 112),(R Z7410 u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3876,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1139,Z5681,Z1139,Z1139⟩,⟨Z1956,Z7072,Z1956,Z1956⟩,⟨Z2771,Z7573,Z2771,Z2771⟩⟩,⟨⟨Z471,Z4935,Z471,Z471⟩,⟨Z1347,Z5930,Z1347,Z1347⟩,⟨Z2154,Z7180,Z2154,Z2154⟩,⟨(R u59 (R u57 Z3002 57) 59),(R Z7741 u41 41),(R u59 (R u57 Z3002 57) 59),(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨(R Z697 u6 6),Z5229,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1561 96),Z6318,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2347,Z7324,Z2347,Z2347⟩,⟨Z3326,(R (R Z7843 u58 58) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z972,Z5423,Z972,Z972⟩,⟨(R Z1763 u66 66),Z6556,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2509 113),(R Z7446 u41 41),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4348,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1185,Z5743,Z1185,Z1185⟩,⟨Z1991,Z7108,Z1991,Z1991⟩,⟨Z2787,(R (R Z7620 u58 58) u122 122),Z2787,Z2787⟩⟩,⟨⟨(R Z533 u9 9),Z5069,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1425 32),Z6134,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z7228,Z2217,Z2217⟩,⟨Z3134,(R Z7765 u61 61),Z3134,Z3134⟩⟩,⟨⟨Z743,Z5259,Z743,Z743⟩,⟨(R u96 Z1605 96),Z6386,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),(R Z7355 u41 41),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩,⟨⟨(R u68 Z1018 68),Z5503,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1813,Z6608,Z1813,Z1813⟩,⟨(R u113 Z2614 113),(R Z7478 u61 61),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5560,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1858,(R (R Z6680 u58 58) u122 122),Z1858,Z1858⟩,⟨Z2675,(R Z7511 u61 61),Z2675,Z2675⟩⟩,⟨⟨Z334,Z4776,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5801,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z7140,Z2025,Z2025⟩,⟨Z2833,(R (R Z7657 u58 58) u122 122),Z2833,Z2833⟩⟩,⟨⟨(R u68 Z605 68),Z5143,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u89 Z1499 89),Z6198,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2273 112),(R Z7264 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u122 122),(R (R (R Z7795 u58 58) u61 61) u122 122),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5304,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),(R (R Z6438 u58 58) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z7387 u61 61),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3858,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1121 u6 6),Z5585,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1922,Z7056,Z1922,Z1922⟩,⟨Z2731,(R Z7548 u41 41),Z2731,Z2731⟩⟩,⟨⟨(R Z378 u4 4),Z4879,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5852,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),(R (R Z7160 u58 58) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2869,(R Z7677 u61 61),Z2869,Z2869⟩⟩,⟨⟨Z660,Z5192,Z660,Z660⟩,⟨(R u32 Z1533 32),Z6270,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,Z7302,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7820 u41 41) u58 58) u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5376,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6480,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7418,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5694,Z1148,Z1148⟩,⟨(R u70 Z1960 70),Z7085,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2775,(R Z7590 u41 41),Z2775,Z2775⟩⟩,⟨⟨Z498,Z5028,Z498,Z498⟩,⟨(R u59 Z1370 59),Z6102,(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨Z2167,Z7193,Z2167,Z2167⟩,⟨(R u59 Z3009 59),(R (R Z7745 u58 58) u122 122),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z707,Z5234,Z707,Z707⟩,⟨(R u32 Z1575 32),(R (R Z6340 u58 58) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R Z7331 u61 61),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩,⟨⟨(R Z984 u81 81),Z5448,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6570,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7454 u41 41),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4536,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1189,Z5749,Z1189,Z1189⟩,⟨Z1996,Z7112,Z1996,Z1996⟩,⟨Z2807,(R Z7626 u61 61),Z2807,Z2807⟩⟩,⟨⟨Z548,Z5077,Z548,Z548⟩,⟨(R u32 Z1432 32),(R Z6142 u41 41),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z7232,Z2228,Z2228⟩,⟨Z3147,Z7771,Z3147,Z3147⟩⟩,⟨⟨Z763,Z5264,Z763,Z763⟩,⟨Z1624,(R Z6400 u61 61),Z1624,Z1624⟩,⟨(R u112 Z2390 112),(R Z7363 u41 41),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3430⟩,⟨⟨(R u68 Z1023 68),Z5524,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1818,(R (R Z6620 u58 58) u122 122),Z1818,Z1818⟩,⟨Z2645,(R (R Z7483 u58 58) u122 122),Z2645,Z2645⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1029 68),Z5534,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1844 u4 4),(R Z6638 u41 41),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7494 u41 41),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z4720,Z308,Z308⟩,⟨Z1195,Z5764,Z1195,Z1195⟩,⟨Z2009,Z7128,Z2009,Z2009⟩,⟨Z2818,Z7644,Z2818,Z2818⟩⟩,⟨⟨(R Z560 u73 73),Z5104,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1450 96),Z6156,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u123 123),Z7249,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3156 u121 121),(R Z7778 u41 41),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z772,Z5280,Z772,Z772⟩,⟨(R u32 Z1633 32),Z6414,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),Z7371,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3821,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,Z5565,Z1082,Z1082⟩,⟨Z1871,(R Z6698 u61 61),Z1871,Z1871⟩,⟨Z2680,(R Z7530 u61 61),Z2680,Z2680⟩⟩,⟨⟨Z345,Z4814,Z345,Z345⟩,⟨(R u96 Z1235 96),Z5815,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z7146,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2838,Z7663,Z2838,Z2838⟩⟩,⟨⟨Z622,Z5152,Z622,Z622⟩,⟨Z1508,(R Z6230 u61 61),Z1508,Z1508⟩,⟨(R u112 Z2281 112),(R Z7271 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3251,(R (R Z7802 u41 41) u61 61),Z3251,Z3251⟩⟩,⟨⟨Z897,Z5330,Z897,Z897⟩,⟨(R u96 Z1656 96),Z6454,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7396 u58 58) u61 61) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3863,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1128,Z5649,Z1128,Z1128⟩,⟨Z1930,Z7062,Z1930,Z1930⟩,⟨Z2754,(R (R Z7558 u58 58) u122 122),Z2754,Z2754⟩⟩,⟨⟨(R u68 Z386 68),Z4910,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5865,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2079,(R (R Z7167 u58 58) u122 122),Z2079,Z2079⟩,⟨Z2882,Z7733,Z2882,Z2882⟩⟩,⟨⟨(R Z669 u73 73),Z5211,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z6284 u58 58) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,Z7312,Z2340,Z2340⟩,⟨Z3318,(R (R (R Z7827 u41 41) u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5394,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1750,Z6534,Z1750,Z1750⟩,⟨(R u112 Z2482 112),(R Z7427 u41 41),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3886,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1167,Z5704,Z1167,Z1167⟩,⟨(R u70 Z1969 70),Z7095,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2780,Z7601,Z2780,Z2780⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5059,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u89 Z1389 89),Z6116,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2183 u122 122),(R Z7208 u41 41),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3078 u58 58),(R (R (R Z7751 u41 41) u58 58) u122 122),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z735,Z5250,Z735,Z735⟩,⟨(R u32 Z1582 32),Z6356,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),Z7337,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3384⟩,⟨⟨Z991,Z5477,Z991,Z991⟩,⟨Z1799,Z6584,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z7468 u41 41),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u68 Z1035 68),Z5547,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u68 Z1848 68),(R (R Z6652 u41 41) u61 61),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z7500 u61 61),Z2666,Z2666⟩⟩,⟨⟨(R Z321 u5 5),Z4751,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1199,Z5776,Z1199,Z1199⟩,⟨Z2017,Z7132,Z2017,Z2017⟩,⟨Z2823,(R (R Z7649 u58 58) u122 122),Z2823,Z2823⟩⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u96 Z1457 96),(R Z6168 u61 61),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R Z7254 u58 58) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3180 u58 58) u61 61),(R (R Z7784 u58 58) u122 122),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z777,Z5288,Z777,Z777⟩,⟨(R u96 Z1644 96),(R Z6422 u41 41),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R Z7376 u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1093 u81 81),Z5574,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7041,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2714 113),Z7535,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z349,Z4825,Z349,Z349⟩,⟨(R u96 Z1242 96),Z5827,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z7151 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2847,(R Z7668 u41 41),Z2847,Z2847⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5173,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1512,Z6248,Z1512,Z1512⟩,⟨Z2310,(R (R (R Z7275 u41 41) u58 58) u122 122),Z2310,Z2310⟩,⟨Z3261,Z7808,Z3261,Z3261⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5337,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2468 48),(R Z7404 u41 41),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3873,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1134,Z5669,Z1134,Z1134⟩,⟨Z1953,(R Z7067 u61 61),Z1953,Z1953⟩,⟨Z2768,Z7568,Z2768,Z2768⟩⟩,⟨⟨(R u68 Z398 68),Z4929,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u89 Z1338 89),Z5872,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7176,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2891,Z7737,Z2891,Z2891⟩⟩,⟨⟨Z678,Z5224,Z678,Z678⟩,⟨(R u96 Z1558 96),Z6300,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R Z7319 u61 61),Z2344,Z2344⟩,⟨Z3322,(R Z7836 u61 61),Z3322,Z3322⟩⟩,⟨⟨Z967,Z5414,Z967,Z967⟩,⟨(R Z1760 u66 66),(R Z6542 u41 41),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2487 112),(R (R Z7431 u58 58) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4172,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1180,Z5724,Z1180,Z1180⟩,⟨Z1981,Z7102,Z1981,Z1981⟩,⟨Z2784,(R Z7611 u61 61),Z2784,Z2784⟩⟩,⟨⟨Z519,Z5065,Z519,Z519⟩,⟨(R Z1411 u123 123),Z6124,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2189,Z7219,Z2189,Z2189⟩,⟨(R (R Z3101 u122 122) u123 123),Z7759,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z740,Z5256,Z740,Z740⟩,⟨(R u96 Z1602 96),Z6370,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R Z7342 u61 61),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩,⟨⟨(R Z1015 u4 4),Z5485,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1809,(R (R Z6592 u58 58) u122 122),Z1809,Z1809⟩,⟨(R u113 Z2604 113),(R (R Z7473 u41 41) u61 61),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5556,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u68 Z1854 68),(R Z6670 u61 61),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,(R Z7505 u41 41),Z2672,Z2672⟩⟩,⟨⟨Z328,Z4763,Z328,Z328⟩,⟨(R u32 Z1212 32),Z5792,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z7137,Z2022,Z2022⟩,⟨Z2830,Z7654,Z2830,Z2830⟩⟩,⟨⟨(R u68 Z593 68),Z5139,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1489 u25 25) u61 61),Z6184,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u48 Z2260 48),Z7260,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3192,(R Z7790 u61 61),Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5300,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z6432,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7380 u41 41) u58 58) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3831,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,Z5582,Z1100,Z1100⟩,⟨Z1918,(R Z7046 u41 41),Z1918,Z1918⟩,⟨(R u113 Z2724 113),(R (R Z7543 u58 58) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨Z1250,Z5836,Z1250,Z1250⟩,⟨(R u112 Z2061 112),(R (R (R Z7155 u41 41) u58 58) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z7673,Z2865,Z2865⟩⟩,⟨⟨Z647,Z5185,Z647,Z647⟩,⟨(R u32 Z1523 32),Z6264,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,(R (R (R Z7291 u58 58) u61 61) u122 122),Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7816 u58 58) u61 61) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z927,Z5360,Z927,Z927⟩,⟨Z1723,Z6472,Z1723,Z1723⟩,⟨(R u112 Z2474 112),Z7411,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3877,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1140 70),Z5684,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1957 70),(R Z7075 u41 41),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2772,(R (R Z7575 u58 58) u122 122),Z2772,Z2772⟩⟩,⟨⟨Z472,Z4971,Z472,Z472⟩,⟨Z1350,Z5934,Z1350,Z1350⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z7181 u41 41),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u59 (R u57 Z3003 57) 59),Z7742,(R u59 (R u57 Z3003 57) 59),(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨(R u70 Z702 70),Z5230,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1570,Z6320,Z1570,Z1570⟩,⟨Z2348,Z7326,Z2348,Z2348⟩,⟨Z3327,(R (R (R Z7847 u58 58) u61 61) u122 122),Z3327,Z3327⟩⟩,⟨⟨Z979,Z5427,Z979,Z979⟩,⟨Z1765,(R (R Z6558 u58 58) u122 122),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z7449,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4400,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1186,Z5744,Z1186,Z1186⟩,⟨Z1992,Z7109,Z1992,Z1992⟩,⟨Z2795,(R Z7622 u61 61),Z2795,Z2795⟩⟩,⟨⟨(R Z534 u9 9),Z5070,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1426 32),Z6136,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z7229,Z2219,Z2219⟩,⟨Z3135,(R (R (R Z7767 u58 58) u61 61) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z747,Z5260,Z747,Z747⟩,⟨(R u96 Z1606 96),(R (R Z6390 u58 58) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7356,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3424⟩,⟨⟨Z1019,Z5505,Z1019,Z1019⟩,⟨Z1814,Z6614,Z1814,Z1814⟩,⟨(R u113 Z2617 113),Z7479,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5561,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u68 Z1859 68),(R Z6686 u61 61),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2676,Z7523,Z2676,Z2676⟩⟩,⟨⟨Z336,Z4777,Z336,Z336⟩,⟨(R u32 Z1219 32),Z5810,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z7141,Z2026,Z2026⟩,⟨Z2834,(R Z7659 u61 61),Z2834,Z2834⟩⟩,⟨⟨(R u68 Z611 68),Z5144,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1502,Z6202,Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z7266,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u122 122),(R Z7797 u41 41),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5305,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),(R (R Z6439 u58 58) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R (R Z7389 u58 58) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3859,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1122,Z5586,Z1122,Z1122⟩,⟨Z1923,Z7058,Z1923,Z1923⟩,⟨Z2734,(R (R (R Z7549 u41 41) u58 58) u122 122),Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4882,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5857,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R Z7162 u61 61),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2870,Z7678,Z2870,Z2870⟩⟩,⟨⟨Z664,Z5197,Z664,Z664⟩,⟨(R u32 Z1534 32),Z6272,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R (R Z7304 u58 58) u122 122),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7822 u41 41) u61 61),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5381,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6482 u58 58) u122 122),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R Z7420 u58 58) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,Z5695,Z1151,Z1151⟩,⟨Z1962,Z7087,Z1962,Z1962⟩,⟨Z2776,Z7592,Z2776,Z2776⟩⟩,⟨⟨Z501,Z5030,Z501,Z501⟩,⟨(R u59 Z1379 59),Z6104,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨Z2169,(R (R Z7199 u58 58) u122 122),Z2169,Z2169⟩,⟨(R u59 (R u57 Z3011 57) 59),(R Z7747 u61 61),(R u59 (R u57 Z3011 57) 59),(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨(R u70 Z714 70),Z5239,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 Z1576 32),(R Z6348 u61 61),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z7333,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨(R Z985 u81 81),Z5453,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6572,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2549 113),Z7456,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4556,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1190,Z5753,Z1190,Z1190⟩,⟨Z1997,Z7113,Z1997,Z1997⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7627 u58 58) u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z555,Z5083,Z555,Z555⟩,⟨(R u96 Z1440 96),(R Z6144 u41 41),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,Z7234,Z2230,Z2230⟩,⟨Z3151,Z7772,Z3151,Z3151⟩⟩,⟨⟨Z764,Z5265,Z764,Z764⟩,⟨(R u32 Z1627 32),Z6402,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z7366,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3433⟩,⟨⟨Z1024,Z5526,Z1024,Z1024⟩,⟨Z1820,(R Z6626 u61 61),Z1820,Z1820⟩,⟨Z2646,(R Z7485 u61 61),Z2646,Z2646⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34756 ok34756)
