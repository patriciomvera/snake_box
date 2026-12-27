import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s13256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1107966880112853012) (lf 57349) (lf 57349)) (lf 2105505) (lf 3449251) (lf 7896026211044618059816)) (node (node (lf 116558702772373) (lf 16778215462) (lf 116558702772373) (lf 116558702772373)) (lf 14564368595) (lf 3293523) (lf 9372063014101892137072)) (node (lf 828759099802157192) (lf 16980353229) (lf 9372026932528314974224) (lf 135250735710250)) (node (lf 16711622839) (lf 139104933028053) (lf 7600959361861928157208) (lf 11006263308))) (node (node (node (lf 13745036271621) (lf 135250937036838) (lf 13745036271621) (lf 13745036271621)) (lf 126458200129735) (lf 3391773) (lf 8043744278822639026216)) (node (node (lf 3825410069) (lf 130849266286642) (lf 3825410069) (lf 3825410069)) (lf 7986733143) (lf 3342711) (lf 10804641804)) (node (lf 61026049810447) (lf 17114587295) (lf 6862900447727854010392) (lf 1108000967859552338)) (node (lf 4094074925) (lf 9372063017957968363734) (lf 6715326497336932417564) (lf 1071965570347876364))) (node (node (node (lf 42333143932933) (lf 945864784405479494) (lf 42333143932933) (lf 42333143932933)) (lf 61028197556295) (lf 3326251) (lf 8043708253324154880046)) (node (node (lf 10478164982626875768844) (lf 16510779510) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 14564384969) (lf 6420151563962208682000) (lf 10804871182)) (node (lf 11289668611578937106450) (lf 1925351) (lf 7822176175558769311768) (lf 1125974681820692488)) (node (lf 1564735) (lf 9298289549712696230074) (lf 9150485866255372320796) (lf 3355787278))) (node (node (node (lf 5570207763) (lf 135256306122870) (lf 5570207763) (lf 5570207763)) (lf 1728595) (lf 3506497) (lf 8043681238323460374586)) (node (lf 1319069) (lf 14967070931) (lf 6862900443329807499280) (lf 10805739540)) (node (lf 3691405351) (lf 1648379043718479918) (lf 7600842268271616311320) (lf 1125990075923906568)) (node (lf 17114325151) (lf 1056889) (lf 7600977379558972555294) (lf 1108016358136594446)))) (node (node (node (node (lf 1409359877) (lf 9076689878363098628116) (lf 1409359877) (lf 1409359877)) (lf 1736904) (lf 3178761) (lf 7379535391378320605224)) (node (node (lf 5838675987) (lf 13288128554) (lf 5838675987) (lf 5838675987)) (lf 16443416787) (lf 3359067) (lf 88519812956168)) (node (lf 163831125213227) (lf 6376087583) (lf 6420169582758764707864) (lf 2105394)) (node (lf 12416524441) (lf 1135043461982863540) (lf 9150485864056349065240) (lf 135250937036812))) (node (node (node (lf 79791760533807327459983364) (lf 1343530) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 14027399367) (lf 3359007) (lf 7600842279266732589100)) (node (node (lf 972865490711117960) (lf 15972810802) (lf 972865490711117960) (lf 972865490711117960)) (lf 135804116164807) (lf 3187075) (lf 11007172620)) (node (lf 15973351599) (lf 1827033) (lf 7895918115857467949080) (lf 17249026170)) (node (lf 8389107757) (lf 9372063017957162926262) (lf 6420223628153316507676) (lf 1071972167417741324))) (node (node (node (lf 43433863553039) (lf 1343562) (lf 43433863553039) (lf 43433863553039)) (lf 100949364644900102929465358) (lf 3506477) (lf 7896107282434980642868)) (node (lf 990895282853224596) (lf 16711885013) (lf 7600743184681767469072) (lf 115459526115342)) (node (lf 1482805) (lf 16577847527) (lf 9150341748868272947224) (lf 666607514191822856)) (node (lf 4228309039) (lf 9445872513900345000124) (lf 6346436652957855711262) (lf 4966465550))) (node (node (node (lf 1220629) (lf 344102) (lf 1220629) (lf 1220629)) (lf 1522263958689046546) (lf 3293511) (lf 9371864833728054919240)) (node (lf 11544101029) (lf 6241869901) (lf 7895918111459421437968) (lf 11007172646)) (node (lf 7986405415) (lf 9372026984762366017710) (lf 9150368770466037219352) (lf 74771757154312)) (node (lf 1564857) (lf 2105593) (lf 6641611585233067819048) (lf 90169886195732)))) (node (node (node (node (lf 2617319431) (lf 9076743921558627172372) (lf 2617319431) (lf 2617319431)) (lf 12027664488512367419398) (lf 3293455) (lf 7822320299542938452008)) (node (node (lf 3691241491) (lf 135247849668650) (lf 3691241491) (lf 3691241491)) (lf 14832803989) (lf 3514795) (lf 88519813185544)) (node (lf 11068316686594672508940) (lf 14967070927) (lf 7600761203478323494936) (lf 13288874054)) (node (lf 34638576115755) (lf 2023543) (lf 7896134288639582126104) (lf 16374874124))) (node (node (node (lf 109961364504713) (lf 11006459954) (lf 109961364504713) (lf 109961364504713)) (lf 50033081294923) (lf 3227943) (lf 8855364991469339918380)) (node (node (lf 12550660253) (lf 134156391399474) (lf 12550660253) (lf 12550660253)) (lf 1108007568621101266) (lf 3506557) (lf 108862456250380)) (node (lf 3288702993) (lf 1810649) (lf 6346436649659320827928) (lf 90169080381448)) (node (lf 12685107357) (lf 1153058410180837560) (lf 7895981168451274506268) (lf 11006263310))) (node (node (node (lf 9346855575561) (lf 14094205010) (lf 9346855575561) (lf 9346855575561)) (lf 130856783577295) (lf 3309875) (lf 7896107283534492270646)) (node (lf 10551960982613844549646) (lf 16711884953) (lf 6420169578360718196752) (lf 135250735710222)) (node (lf 134702322458773) (lf 925769) (lf 7527046284777389129752) (lf 1098959682065825800)) (node (lf 8523341855) (lf 115457138711704186634616894) (lf 6862945487022662680606) (lf 137447141163022))) (node (node (node (lf 46732801155093) (lf 606246) (lf 46732801155093) (lf 46732801155093)) (lf 1089990970954121427) (lf 3260747) (lf 9372062992111659581512)) (node (lf 1324087980348211239) (lf 8389369933) (lf 7895981161854204739600) (lf 2105382)) (node (lf 1515577) (lf 140753663295664) (lf 7527082313574408159256) (lf 90169885753356)) (node (lf 1548473) (lf 3219847) (lf 7379508369780556333096) (lf 1125990076729212948)))) (node (node (node (node (lf 319495) (lf 115459727441958) (lf 319495) (lf 319495)) (lf 118211393167559) (lf 3326231) (lf 9371864816135868874792)) (node (node (lf 10256777044238889271302) (lf 945864778902454322) (lf 10256777044238889271302) (lf 10256777044238889271302)) (lf 6376054867) (lf 3309935) (lf 10805641224)) (node (lf 1433647) (lf 17114587351) (lf 6346391613663047041048) (lf 2105418)) (node (lf 1548349) (lf 69826975031351) (lf 9372026936926361485336) (lf 115454224252940))) (node (node (node (lf 42332338626565) (lf 16375906354) (lf 42332338626565) (lf 42332338626565)) (lf 1679437) (lf 3195179) (lf 7600896323561772761134)) (node (node (lf 1532063) (lf 1998922) (lf 1532063) (lf 1532063)) (lf 8120901719) (lf 5756068777307456864272) (lf 2105356)) (node (lf 11879686313) (lf 1777825) (lf 6862945483724127797272) (lf 945830694041518088)) (node (lf 16980091061) (lf 69827243499579) (lf 7600842270470639566876) (lf 16375906318))) (node (node (node (lf 114361021759633) (lf 16778559610) (lf 114361021759633) (lf 114361021759633)) (lf 14027448525) (lf 3359035) (lf 9372026953419035902006)) (node (lf 270365) (lf 12765696389844770185298) (lf 6198817656675055681552) (lf 88520618557460)) (node (lf 1098981675319459988) (lf 8121098281) (lf 6641611576436974796824) (lf 90169080889352)) (node (lf 12819292335) (lf 9445881518900173848766) (lf 9150341752166807830558) (lf 1071972167417741326))) (node (node (node (lf 117108525703317) (lf 1108000964973576230) (lf 117108525703317) (lf 117108525703317)) (lf 133055538446547) (lf 3457359) (lf 9372026971011221946454)) (node (lf 1384489) (lf 16980353243) (lf 9371765723749927010320) (lf 10805133354)) (node (lf 8120639513) (lf 16846348531) (lf 7600878297068635340824) (lf 81368826675212)) (node (lf 1515681) (lf 3318163) (lf 8043591156435308150824) (lf 81368826920980))))) (node (node (node (node (node (lf 155653) (lf 1125981278890770452) (lf 155653) (lf 155653)) (lf 9445588753034933305504) (lf 3482023) (lf 8043600163634562908200)) (node (node (lf 116560313385109) (lf 4966465578) (lf 116560313385109) (lf 116560313385109)) (lf 14832804051) (lf 3342675) (lf 9372081028500401651824)) (node (lf 32438747504683) (lf 14832738461) (lf 5829873772398985314328) (lf 108862456250418)) (node (lf 12416622761) (lf 139104933028021) (lf 7822320290746845429784) (lf 11006459916))) (node (node (node (lf 22541129293829) (lf 137449960325158) (lf 22541129293829) (lf 22541129293829)) (lf 126458200178887) (lf 3440925) (lf 9150548923247225389096)) (node (node (lf 5972893717) (lf 16375169074) (lf 5972893717) (lf 5972893717)) (lf 7986667591) (lf 3408249) (lf 88520618311692)) (node (lf 61026049777679) (lf 1056861) (lf 7379409281792660979736) (lf 17248927854)) (node (lf 4094074909) (lf 9372063017957968363702) (lf 7526983236581629083676) (lf 1107994367903711244))) (node (node (node (lf 42334217805837) (lf 13288898630) (lf 42334217805837) (lf 42334217805837)) (lf 43435743043599) (lf 3391789) (lf 9298086850338686091310)) (node (node (lf 10478164998020239958028) (lf 16779214970) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 16711885015) (lf 6715299469142098378768) (lf 10804936718)) (node (lf 1378131176279400466) (lf 1990887) (lf 7895963151853741735960) (lf 666607512983814152)) (node (lf 4228341815) (lf 9372076526007534436538) (lf 9371846795140289593372) (lf 4966400014))) (node (node (node (lf 417811) (lf 137455329378426) (lf 417811) (lf 417811)) (lf 50033618231379) (lf 3211591) (lf 9150485882748046737466)) (node (lf 1319065) (lf 16846119123) (lf 7379409277394614468624) (lf 17248190484)) (node (lf 65424633258023) (lf 1648386740299874350) (lf 7822203197156533583896) (lf 9127116808)) (node (lf 499769) (lf 1056881) (lf 7896134291938117009438) (lf 135256305745934)))) (node (node (node (node (lf 1409392645) (lf 9224263830953043476500) (lf 1409392645) (lf 1409392645)) (lf 1736908) (lf 3211529) (lf 7822257249148155150376)) (node (node (lf 3691241497) (lf 606250) (lf 3691241497) (lf 3691241497)) (lf 14295916693) (lf 3318163) (lf 725160912994074632)) (node (lf 163831125229611) (lf 6375989279) (lf 6715317487938654404632) (lf 17248976946)) (node (lf 16711622825) (lf 1117027414004367540) (lf 9298059816646293913624) (lf 137449960325132))) (node (node (node (lf 79791760605869319544422404) (lf 130852890460202) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 14564270279) (lf 3473695) (lf 9371765739143089799212)) (node (node (lf 972878685320454292) (lf 1998898) (lf 972878685320454292) (lf 972878685320454292)) (lf 135804653068487) (lf 3219847) (lf 17248321548)) (node (lf 130854635831471) (lf 1827025) (lf 8043492068447412797464) (lf 1108016361022341230)) (node (lf 8389107741) (lf 9372058511608756486326) (lf 7379454319987958022172) (lf 1108000964973576204))) (node (node (node (lf 43433863667727) (lf 16375906378) (lf 43433863667727) (lf 43433863667727)) (lf 131405666967751) (lf 3195187) (lf 8043681235024925491252)) (node (lf 1302559) (lf 14564368537) (lf 7895891089861657165840) (lf 2105358)) (node (lf 11363464596172608782356) (lf 16040911047) (lf 9297915701458217795608) (lf 666607514460258312)) (node (lf 8523341879) (lf 1153060609606779068) (lf 6420223629252828135454) (lf 115454224252942))) (node (node (node (lf 29139004497941) (lf 4966465574) (lf 29139004497941) (lf 29139004497941)) (lf 1522266157712302098) (lf 3342663) (lf 9150539933640156676168)) (node (lf 12080971941) (lf 6241869853) (lf 8043492064049366286352) (lf 2105508)) (node (lf 12752191671) (lf 9372026984762365821102) (lf 9297942723055982067736) (lf 9127215112)) (node (lf 1564849) (lf 2105585) (lf 6715398561528040243240) (lf 945846091634065428)))) (node (node (node (node (lf 122887) (lf 11006197798) (lf 122887) (lf 122887)) (lf 1468216364308684806) (lf 3211543) (lf 7896107275837910876200)) (node (node (lf 5838921759) (lf 14093533226) (lf 5838921759) (lf 5838921759)) (lf 16443416725) (lf 3211631) (lf 88519813251080)) (node (lf 1351112876781576204) (lf 17114587355) (lf 7895909108658213191704) (lf 17248600134)) (node (lf 67623924949035) (lf 69827109511255) (lf 9150512885654113337368) (lf 135247849373708))) (node (node (node (lf 109962438246537) (lf 115459727441970) (lf 109962438246537) (lf 109962438246537)) (lf 181424653697099) (lf 3260711) (lf 7600869301964008489006)) (node (node (lf 14698143901) (lf 13288161350) (lf 14698143901) (lf 14698143901)) (lf 1108007568621101254) (lf 3359103) (lf 10805133324)) (node (lf 11879702701) (lf 2105565) (lf 6420223625954293252120) (lf 74769340923912)) (node (lf 16980091067) (lf 2056315) (lf 9371720694350722990108) (lf 11006459918))) (node (node (node (lf 26939175854089) (lf 15973253230) (lf 26939175854089) (lf 26939175854089)) (lf 130856783569094) (lf 3326259) (lf 8043681236124437119030)) (node (lf 122058542678175) (lf 1794139) (lf 7600761199080276983824) (lf 90170759217172)) (node (lf 1098981675520925860) (lf 991305) (lf 7600833261072361553944) (lf 9224038644374604775432)) (node (lf 12819325103) (lf 115457138711704186097745982) (lf 7379454321087469649950) (lf 134153706717198))) (node (node (node (lf 29139004465157) (lf 16375169062) (lf 29139004465157) (lf 29139004465157)) (lf 119861130461395) (lf 3293515) (lf 9372026965513663807564)) (node (lf 1324083581899038726) (lf 8389369885) (lf 9371720687753653223440) (lf 130852689133606)) (node (lf 3825655861) (lf 16577896691) (lf 7600869289869380583448) (lf 81366410756108)) (node (lf 1548449) (lf 3227907) (lf 7600869298665473605672) (lf 81367216209940)))) (node (node (node (node (lf 581639) (lf 1343526) (lf 581639) (lf 581639)) (lf 127008023060679) (lf 3408153) (lf 7822347321140702724136)) (node (node (lf 10256777044239291924486) (lf 13288128562) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 65426781003847) (lf 3482023) (lf 17248092168)) (node (lf 25841409253391) (lf 14967038111) (lf 6420178589958019465240) (lf 130852689133642)) (node (lf 4094124085) (lf 1684412239320891446) (lf 9372062965723380514840) (lf 409612))) (node (node (node (lf 24740957921293) (lf 135250937036850) (lf 24740957921293) (lf 24740957921293)) (lf 1495245659191222284) (lf 3244331) (lf 7822320302841473335342)) (node (node (lf 1794235) (lf 16509747274) (lf 1794235) (lf 1794235)) (lf 8120901717) (lf 5829855753602429288464) (lf 17248976908)) (node (lf 11879686289) (lf 2105553) (lf 7379454317788934766616) (lf 1071931485486940168)) (node (lf 12684992669) (lf 1702428837122097210) (lf 7379517370382741323804) (lf 137449960325134))) (node (node (node (lf 936845490254913672) (lf 134156391841902) (lf 936845490254913672) (lf 936845490254913672)) (lf 14027448521) (lf 3350935) (lf 9372062982216054931510)) (node (lf 270361) (lf 138003542139091) (lf 6346391609265000529936) (lf 891801246838079508)) (node (lf 1499191) (lf 16846282987) (lf 6715398552731947221016) (lf 11006967816)) (node (lf 12819292319) (lf 2105473) (lf 7527046288075924013086) (lf 134154512121870))) (node (node (node (lf 117110136316053) (lf 15972810790) (lf 117110136316053) (lf 117110136316053)) (lf 1744981) (lf 3195219) (lf 9150666044325327929434)) (node (lf 2751782921) (lf 14832853149) (lf 7600977371862391160848) (lf 115459526115370)) (node (lf 12416639157) (lf 16577880275) (lf 7379535382582227583000) (lf 9932275724)) (node (lf 2105529) (lf 3326211) (lf 7379517376979811090472) (lf 945837291111596052))))) (node (node (node (node (node (lf 141838207991812) (lf 108861583835156) (lf 141838207991812) (lf 141838207991812)) (lf 14295867593) (lf 3514795) (lf 9150404808059149271080)) (node (node (lf 116560313417877) (lf 409642) (lf 116560313417877) (lf 116560313417877)) (lf 134705007206611) (lf 3391829) (lf 10805583884)) (node (lf 1342104577880981547) (lf 1826911) (lf 6198808653873847435288) (lf 10805133362)) (node (lf 12416622745) (lf 136905641074869) (lf 7896107267041817853976) (lf 1343500))) (node (node (node (lf 40133315338245) (lf 11006459946) (lf 40133315338245) (lf 40133315338245)) (lf 1646665) (lf 3473693) (lf 9372062974519473537064)) (node (node (lf 84628054252200188107194376) (lf 135247849668658) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 119311441748167) (lf 3449251) (lf 81372517662732)) (node (lf 12752126127) (lf 106390194915959185433296928) (lf 7600770210677578252312) (lf 2105588)) (node (lf 8389107765) (lf 9372063017957968232630) (lf 7600770212876601507868) (lf 1126008766681628684))) (node (node (node (lf 25840603766799) (lf 134153707487302) (lf 25840603766799) (lf 25840603766799)) (lf 61028197556239) (lf 3440941) (lf 9371873826633658515502)) (node (lf 85837127663781805736230924) (lf 14564384921) (lf 6862873421732043227152) (lf 108862456250382)) (node (lf 1378133375302656018) (lf 1990891) (lf 8043537104443686584344) (lf 1107960283042791432)) (node (lf 4228341807) (lf 2072701) (lf 9371864809538799108124) (lf 344078))) (node (node (node (lf 679955) (lf 1126035157779693686) (lf 679955) (lf 679955)) (lf 1522266157846528083) (lf 3227975) (lf 8855419042361449857082)) (node (lf 1319057) (lf 1126021967399051474) (lf 7526983229984559317008) (lf 1107974028952256532)) (node (lf 7986405427) (lf 140203773485263) (lf 7895990173451506008088) (lf 134149545705480)) (node (lf 96718788214909369626001440) (lf 2105599) (lf 7379472340983537303592) (lf 90169885933588)))) (node (node (node (node (lf 1006706695) (lf 1125981278890967060) (lf 1006706695) (lf 1006706695)) (lf 1630279) (lf 3211535) (lf 7896044225443127574568)) (node (node (lf 5838725145) (lf 130849266286634) (lf 5838725145) (lf 5838725145)) (lf 134704470319253) (lf 3375457) (lf 90170759118856)) (node (lf 1417261) (lf 8523603999) (lf 7379400274593406222360) (lf 108862456283206)) (node (lf 16711622809) (lf 1135041812513849524) (lf 9371846792941266337816) (lf 3355754508))) (node (node (node (lf 110512261177481) (lf 16375906346) (lf 110512261177481) (lf 110512261177481)) (lf 13490512009) (lf 3490079) (lf 7822320301741961707564)) (node (node (lf 972878685320454280) (lf 16509747250) (lf 972878685320454280) (lf 972878685320454280)) (lf 9076798002144061571270) (lf 3277179) (lf 10804838412)) (node (lf 15973466287) (lf 2105567) (lf 9150296712871999160344) (lf 74767730311176)) (node (lf 12685107381) (lf 13872528070710259286072) (lf 7600815248872875294748) (lf 1125981278890524686))) (node (node (node (lf 9961593105863934074886) (lf 135250937036874) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 122059751022790) (lf 3227955) (lf 9371864822732938641460)) (node (lf 4228112399) (lf 16711885001) (lf 8043465042451602014224) (lf 16375881742)) (node (lf 1387141674337476628) (lf 16577781959) (lf 9371702677753190219800) (lf 666607514997129224)) (node (lf 4228243487) (lf 1153060609204125884) (lf 6641584558137745408030) (lf 409614))) (node (node (node (lf 29138736029701) (lf 409638) (lf 29138736029701) (lf 29138736029701)) (lf 1522266157846519826) (lf 3195211) (lf 8855401035659521736776)) (node (lf 12081004709) (lf 8389369941) (lf 6420241635954756255760) (lf 16375906465)) (node (lf 135252682408119) (lf 9372026984762097385646) (lf 9371729699350954491928) (lf 81365202747404)) (node (lf 1564833) (lf 3162371) (lf 7379481348182792060968) (lf 1071946881200668692)))) (node (node (node (node (lf 2617368583) (lf 11006263334) (lf 2617368583) (lf 2617368583)) (lf 1468220762355195910) (lf 3277079) (lf 9150485872852442087464)) (node (node (lf 10256632915856673882118) (lf 1998890) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 1761367) (lf 3244399) (lf 88519813447688)) (node (lf 103365905588388) (lf 14967070879) (lf 8043483061248158040088) (lf 1071965573770756166)) (node (lf 11585104751533025091634) (lf 69827109511223) (lf 9371873814539030609944) (lf 344076))) (node (node (node (lf 109962438312073) (lf 1343538) (lf 109962438312073) (lf 109962438312073)) (lf 181425459003467) (lf 3309863) (lf 7600878309163263246382)) (node (node (lf 1532061) (lf 16376184902) (lf 1532061) (lf 1532061)) (lf 1777753) (lf 3383707) (lf 115459526115340)) (node (lf 11879702697) (lf 1810593) (lf 6641584554839210524696) (lf 74769609359368)) (node (lf 12685058221) (lf 69827377979483) (lf 7379481341585722294300) (lf 1343502))) (node (node (node (lf 44531361898505) (lf 1999012) (lf 44531361898505) (lf 44531361898505)) (lf 5436465225) (lf 3391797) (lf 9371846809433940754486)) (node (lf 1318945) (lf 52232909905995) (lf 7895909104260166680592) (lf 88520618459156)) (node (lf 1098981675520925844) (lf 991273) (lf 7895981166252251250712) (lf 90169080627208)) (node (lf 12819325087) (lf 115457138711701987074490430) (lf 7822176178857304195102) (lf 606222))) (node (node (node (lf 46732801122309) (lf 14093533222) (lf 46732801122309) (lf 46732801122309)) (lf 133055269994707) (lf 3342667) (lf 9372062994310682837068)) (node (lf 1324087979945549830) (lf 14832853205) (lf 7527055287578597376016) (lf 17248976934)) (node (lf 8120639543) (lf 16846332147) (lf 8043591147639215128600) (lf 81366679191564)) (node (lf 2105533) (lf 3260675) (lf 7822230227550390878248) (lf 9932423188)))) (node (node (node (node (lf 4765048839) (lf 130852890460198) (lf 4765048839) (lf 4765048839)) (lf 1035945575865450695) (lf 3490073) (lf 9150512894450206359592)) (node (node (lf 1253401) (lf 115454224449586) (lf 1253401) (lf 1253401)) (lf 5839151175) (lf 3252619) (lf 134151224229896)) (node (lf 61026049810471) (lf 17114587343) (lf 6641539518842936737816) (lf 17248698450)) (node (lf 4094124077) (lf 1684415537855774774) (lf 6198817663272125448220) (lf 135247849472012))) (node (node (node (lf 42333143965709) (lf 137449960325170) (lf 42333143965709) (lf 42333143965709)) (lf 14765654221) (lf 3260715) (lf 9150485876150976970798)) (node (node (lf 119859250970780) (lf 16376283218) (lf 119859250970780) (lf 119859250970780)) (lf 8120901657) (lf 6198790635077291409424) (lf 88520618311694)) (node (lf 11879653521) (lf 1712289) (lf 7527028270378879615000) (lf 134149545492488)) (node (lf 16980091053) (lf 9372081034555501134042) (lf 7896026204447548293148) (lf 4966367246))) (node (node (node (lf 172051) (lf 1108016361223667822) (lf 172051) (lf 172051)) (lf 14027432137) (lf 3375425) (lf 7822320309438543102010)) (node (lf 270353) (lf 14832853203) (lf 6420178585559972954128) (lf 88520618754068)) (node (lf 3825655859) (lf 1957999) (lf 6862972505321892069400) (lf 1071946880395362312)) (node (lf 12819226783) (lf 1056895) (lf 7600833264370896437278) (lf 1998862))) (node (node (node (lf 117110136348821) (lf 1998886) (lf 117110136348821) (lf 117110136348821)) (lf 12544200349672429731860) (lf 3227987) (lf 9298239996915272777818)) (node (lf 101166412497032) (lf 14832804045) (lf 7896125277042280857616) (lf 2105386)) (node (lf 12416639145) (lf 16846315731) (lf 7600896311467144855576) (lf 134150350864396)) (node (lf 1450145) (lf 3350935) (lf 7600878305864728363048) (lf 9932521492))))) (node (node (node (node (node (lf 872488965) (lf 8781541973183208931348) (lf 872488965) (lf 872488965)) (lf 1671368) (lf 3383707) (lf 9371765736944066543656)) (node (node (lf 2080579603) (lf 130849266090026) (lf 2080579603) (lf 2080579603)) (lf 121510330785941) (lf 3424597) (lf 10805583886)) (node (lf 163830319906859) (lf 6376087639) (lf 6346382606463792283672) (lf 115459526115378)) (node (lf 16711622837) (lf 1135043461982863572) (lf 8043681219631762702360) (lf 130852890460172))) (node (node (node (lf 40133852209157) (lf 115459727441962) (lf 40133852209157) (lf 40133852209157)) (lf 4899528713) (lf 3490077) (lf 7527055302971760164908)) (node (node (lf 828750302635262088) (lf 14093533234) (lf 828750302635262088) (lf 828750302635262088)) (lf 122609976631495) (lf 3506553) (lf 141297176444940)) (node (lf 130854635831471) (lf 1827037) (lf 7822131139562495524888) (lf 17248993398)) (node (lf 4094009373) (lf 9150697582724241866934) (lf 7895918118056491204636) (lf 137447141359628))) (node (node (node (lf 43432789811215) (lf 115459727441994) (lf 43432789811215) (lf 43432789811215)) (lf 61028197523471) (lf 3457325) (lf 7822320306140008218676)) (node (lf 14832345237) (lf 14564368585) (lf 7526956208386795044880) (lf 10805133326)) (node (lf 1378133375436873746) (lf 16242262246) (lf 8855193843688383250456) (lf 738671711876186120)) (node (lf 8523341883) (lf 1711438235534327868) (lf 9372026939125384740892) (lf 135247849406478))) (node (node (node (lf 5570453523) (lf 4966400038) (lf 5570453523) (lf 5570453523)) (lf 12470404365078758055954) (lf 3260743) (lf 9150566947541339553850)) (node (lf 99517413531813) (lf 6241869909) (lf 7600770206279531741200) (lf 1125988427461771284)) (node (lf 7986470967) (lf 140203773255855) (lf 8043564126041450856472) (lf 9127149576)) (node (lf 1564861) (lf 2105597) (lf 7600833269868454576168) (lf 90169885999124)))) (node (node (node (node (lf 73735) (lf 8781596016378737475604) (lf 73735) (lf 73735)) (lf 1468220762757857351) (lf 3244303) (lf 8043618178033072422952)) (node (node (lf 5838921753) (lf 16375169066) (lf 5838921753) (lf 5838921753)) (lf 16443449557) (lf 3408225) (lf 88519813152776)) (node (lf 33538124898317) (lf 14967070935) (lf 7526974227183351070744) (lf 945864784204152902)) (node (lf 1531963) (lf 1135043461982617780) (lf 9371864807339775852568) (lf 311308))) (node (node (node (lf 110512261243017) (lf 137449960325162) (lf 110512261243017) (lf 110512261243017)) (lf 972891882211819656) (lf 3211559) (lf 9371864818334892130348)) (node (node (lf 1302685) (lf 16778215474) (lf 1302685) (lf 1302685)) (lf 999917878962176198) (lf 3416479) (lf 10804871180)) (node (lf 3288719405) (lf 1826977) (lf 9297870665461944008728) (lf 666607512983797768)) (node (lf 12685107373) (lf 1153058410315055288) (lf 7379472334386467536924) (lf 11006197774))) (node (node (node (lf 9961593105864873598982) (lf 137449960325194) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 130855844044998) (lf 3277107) (lf 7822320307239519846454)) (node (lf 6375596047) (lf 14564270233) (lf 5829873768000938803216) (lf 17248976910)) (node (lf 103915996881045) (lf 991345) (lf 6420241640352802766872) (lf 81372987424776)) (node (lf 8523341871) (lf 69827243729007) (lf 6715371534432717832222) (lf 16374972430))) (node (node (node (lf 46730922074117) (lf 13288128550) (lf 46730922074117) (lf 46730922074117)) (lf 120410953392339) (lf 3244363) (lf 9150548940839411433544)) (node (lf 10846928735012546469894) (lf 6241820701) (lf 7600833256674315042832) (lf 115459526115366)) (node (lf 135252682408119) (lf 1153054011731607728) (lf 7379508360984463310872) (lf 137447140868108)) (node (lf 2105535) (lf 3195139) (lf 9150368779262130241576) (lf 1107975678219698196)))) (node (node (node (node (lf 4764852231) (lf 11006459942) (lf 4764852231) (lf 4764852231)) (lf 1468220762757849094) (lf 3293463) (lf 9298059825442386935848)) (node (node (lf 10256777031044749737990) (lf 1108016358136594474) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 5973401683) (lf 3285391) (lf 945844441561317384)) (node (lf 12617908397) (lf 14967038159) (lf 6198817661073102192664) (lf 115459526115402)) (node (lf 137451705696443) (lf 66528440148023) (lf 9150548914451132366872) (lf 108856349179916))) (node (node (node (lf 15944059559941) (lf 130852890460210) (lf 15944059559941) (lf 15944059559941)) (lf 181425459019851) (lf 3326247) (lf 9150404811357684154414)) (node (node (lf 1794205) (lf 14093533258) (lf 1794205) (lf 1794205)) (lf 5973401685) (lf 3506559) (lf 1318924)) (node (lf 16174686383) (lf 2105561) (lf 6715371531134182948888) (lf 74770146230280)) (node (lf 12685058205) (lf 69827377979451) (lf 7527055294175667142684) (lf 130852890460174))) (node (node (node (lf 114359947894920) (lf 16510124150) (lf 114359947894920) (lf 114359947894920)) (lf 5436448841) (lf 3424565) (lf 9371864823832450269238)) (node (lf 270367) (lf 67626072694859) (lf 9371648630159615164432) (lf 88520618491924)) (node (lf 1098979476296204436) (lf 8121098313) (lf 8043555118842196099096) (lf 90169080692744)) (node (lf 17114325179) (lf 9445881521099733975230) (lf 7895963155152276619294) (lf 130849266286606))) (node (node (node (lf 99516339658901) (lf 134154512121894) (lf 99516339658901) (lf 99516339658901)) (lf 133055538430163) (lf 3490125) (lf 9372081008709192351820)) (node (lf 1324087980348203014) (lf 14832853197) (lf 7896026197850478526480) (lf 10804936746)) (node (lf 8120639541) (lf 16443662547) (lf 7379517368183718068248) (lf 81367216062476)) (node (lf 1515697) (lf 3293443) (lf 7896017203845363302440) (lf 9932455956)))) (node (node (node (node (lf 1122313) (lf 16375906342) (lf 1122313) (lf 1122313)) (lf 126457663258823) (lf 3375389) (lf 7896161319033439420456)) (node (node (lf 1677893641) (lf 606258) (lf 1677893641) (lf 1677893641)) (lf 7986667603) (lf 3277175) (lf 141303619846152)) (node (lf 34637770743823) (lf 14966972575) (lf 6715326495137909162008) (lf 1071972170840522834)) (node (lf 4094124061) (lf 140204444672215) (lf 6346391615862070296604) (lf 945864778902454284))) (node (node (node (lf 42334217707533) (lf 108862657609798) (lf 42334217707533) (lf 42334217707533)) (lf 1695823) (lf 3309867) (lf 7822347324439237607470)) (node (node (lf 10478020867438799912972) (lf 135255903092846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 14564384981) (lf 6346364587667236257808) (lf 10804838414)) (node (lf 32439284441139) (lf 9445732885817342951584) (lf 7600815246673852039192) (lf 1107960283042775048)) (node (lf 16980091037) (lf 9372081034555501134010) (lf 7379535384781250838556) (lf 311310))) (node (node (node (lf 3422724115) (lf 1126030759733182574) (lf 3422724115) (lf 3422724115)) (lf 14027432081) (lf 3408193) (lf 7896107285733515526202)) (node (lf 1319071) (lf 138003676356819) (lf 6715326490739862650896) (lf 945844442366623764)) (node (lf 4228309043) (lf 69826572574767) (lf 7379481339386699038744) (lf 1107975677414391816)) (node (lf 17114325167) (lf 1056893) (lf 7379481342685233922078) (lf 134156391399438))) (node (node (node (lf 98966516727957) (lf 16509747238) (lf 98966516727957) (lf 98966516727957)) (lf 1531274456747122708) (lf 3277139) (lf 9298276037806919712880)) (node (lf 101166882300040) (lf 14832803997) (lf 9371864802941729341456) (lf 130852689133610)) (node (lf 12416639129) (lf 136905641320629) (lf 9297996766251510611992) (lf 11006197772)) (node (lf 2105521) (lf 3416479) (lf 7822239234749645635624) (lf 1071938082557018132))))))
set_option maxRecDepth 524288 in
private def p13256 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5d40ae8549032a0b341dc83b7067e151417c854a860f14342c6857b0aee0f740cf80bf083e108420383ff08b2117c0f2817502ba16240ca83b307720edc2c3858b07060be41e441c7812a052e0f5814a838b0c1c2c6414f845609320a5c01f01fd044606e89190aba144448b81730ba10256057809482030e941a183a881731e740b08792812b037c069832106360c541968327060a02c4010802300aa03740048007012a02e4282854d0a8a150c1ee82eb04fa03042a0841f0842101c1ff8489091e0c9414b82b905b215241d983b9076a0e1429c854b035a0f2205cc09501be034c190831b065a0cac19480b1004a008400f810107ba031405c858c8203071c00f80070012014c01080b1012a037c069832d06420c7c18d830502d615f406e8101026a15b4288814b1232069c05f841f0842109420383ff080612cc22f8447038a0442080c2030332040409282310eed04060a78100846303742b68511123202fc0e5815d1215071e00f80070012014c01080250162025411880df01a60cb4190831b062a0cac194830501ba05ac0e383b1045e0ebc1bf834d0755071e2c2850d0b0e16342bd857707320bac0e383b901820f4448f841e8463037c0698321063e0c6c196832b06520c1406e81ad040604e409a891b0ada144405c814b034e02fc20f8421084a101c1ff84030966117c2238111038a05ac48c41c58396165c1ea81e5024205d42b4414b8a9e01242a940b9876208bc1d7837f069a05ac1d5409581be034c190831b062a0c1405880210046015406e8009000e007c0a580c5012a14d428285490a8a150c0d180b8818b0f741f0859a81730bac05f82b902bd025600380090162037c069832d0172007c02a8053004600840a58321063e0c54195832701960374001800100fe243c35287750ef2043409c8203033206f411e8231024a144406280bf02b6108404a83ff0826117c1f88439020e042402481c50b2605dc0f240c581ba24642b6851102e6070c0e580c50afd08c62ba8573046215c20a5c0df01a60c8418d8315065a0c9c18280dd029614d4282854d0a8a150c0d180bf07ba0bac20f842104fa101c1ff85410912123c14b82d907660ee41da85390a9606cc1c0c38107910c1e1ee82638aee15bc0e1857a8297243c059c13901fd02c606f80250046014c02a80dd0012001c00f80b302e207a40fb8185031205fc0c680d306520c5418d831f064202a4131814b016201e418384010386180c300827d0bfd1006306860f04fa182a183c5f90bea09f42fb414b8046098c0298009000e04940a5426387ba0f8431241cf91c6104a0cec0c102bf0c9421084af091d052e06e819d04c6068c05f842108460ffc200845f08ae07940a5815f0c0e073c2f542638b5a01242d4419d8bd201242f940b381be029c23e82b506520b2c16782d1058a034c0e081d503b607740f0819d016601dc183844504c60f741f0867084c7112417382630c92244c32844498c96244c32944458cd6191c32783e112250c1e33183e10cba197c330827d85ce098a0cec1c1033a182430a85fb0b56067c1f0817503c7242c05f419d810a07ac0e081e30b6a16ec2e185c10b7e0f740ba810101ce16bc0ce810303ca044422f84af0885078e0f581e3017e108c21284010806121c223810101ce09f4177827e84fb18b432e863b020604420f1c1e3033e197432f866305de0a82131c30704c5070e0e1891282cf0f840a6845507fe117c25181e502ce0eb2131c2b704c60c9413e82f1891e12bc24241a987ce0fa4297852d05da06a415d827f0226121c252844484770bc4089823b0892124423b492188ba247e25a84b2923b12ac2094915834a05dc48a491b8abe01242c04597872a0e642cb4913833605cc09f81e51226052a2cac4af08a915b62b680490b2924662ad80490af1245e2ac80490ae5144628480490a2124560a681e512271154257845e85430f8413f848507fe123c251832505420eb2488c29302a5243e03f80ed0ee1243609c81b501ce1aac35482028ba3068c09f81c306470c8c0a5457d836a04e4101455d8afa01242ae45218ba20624290490b884e079420284608c2f152c05686169213037c07185168bbf177c056851a91db23b42094907892e10f2482c239046902b607182cf015911f607180ac881b1034255846c885f23b4217446f88de11f2207c8ef04d90a6624e840e852f0a6414b832492070d241a3490188c60fc4236823287ab0f741ea40c587be0bcc0f280c508be12bc21048ff91b610e247ec15101d90c8e22a845707fe100422f842303ca0c8c06240ef80060004077809511f710cc20ac497082923ce479821288d3122c23444418236042a1fec3fd088123e621f83f9800a0fde1fc83f691ab2354109443787fa10da47bc437042e0ff423548f589561032470c8e101ed23ce234848b086923c610b88ef88c623b6255847a88df127423748eb82c6051a240c48b090123a600e80f491cf1204245845091cb005409180f691c712ac22548e1885e0fc42258146828305840a0844b0956006421780f491bf125c22748dd800a11bc24e83f291b7231c0794473891611ca46cc24111af08dc10b88d5919a11b2469c3e907ca0aa41d048d1821a041a467c43f0215233625584628877127421d48cb81ee232621c88c7895610ba462c01d01ed) (ReplayFast.packedGroup 6 0x5f405380b90162057405480450126157c2b282c1029d02a6053817d0162062c0c180dd0a3a14b41f081c3016a1482053c1f703e205c407080dd030a06240bf818d015a033c02380fd0be217ec30a80930c260b1405480790c220aec0b381a1014e179207ec18d02fe06240c281fb02e2038416780a900f203f412d80bf0202044c311861f0c420f8415d82e70369040604986030bfe181417382bb054103f60fb81f102e218742f985fd0c360aec0b381a1014e179a056c18d02fe06240c281f703e205c407085d30b9a173c2ec82cf015201e42ea82bb02ce06842e480a781d6045203ec0af012a0094010802300a6015406e8009000e007c05380ad0a2e14ec02280cd019e011c299853f01fa04041ed83e707d2185c2a4807d035a150203ec07d0dc5040608881a30a8204cc160854304fa02dc2a240fd8a6a03f41ed83e707d2185c48a854881fb14ec08880fd02660b042a18093020214da099c54104b602fc089854504fa150a07ec53b058e03f2089c25b01c20c5c0cd411184b60f741f1854d0a8e0d9c09b836e81fb14d429d825b01c20bfc19f831d062e15342a183dd012614dc0ec80fd040604cc29881a1022215240bb811282230bfc07080c905260ec207ec53b033206ec0df85310c2e08ec102853c815b11f405682c50ba6184c02280930bda04042fd40a7815e038404a80250042014c02a80dd0012007c05380fd0a46011406680cf008e157c2c08135022206dc0ce8203032a077c0e981d9056a16342bd85770126161415f82c30b0616241ca81a9016e161a0cec3db07ce0fa42c585890dc601f40d68582832b06dc09a80e1040607642bb80930b0a0c5c10480e105fe0cfc12c8206822304d4070856f032a044410183db07ce0fa42c589150b1104460d881bf0b160f7c080826281fb007c003800900aa014c0108025012a02bc05380fd033a044416082cd058e06bc02280dd0aca15a42b183e104fa02dc2b34111835e04420d6c2bb03810446067804501ba04440a785650346158c15b81ad07b60f9c2b581c185da06d619282f104fd06b612d80bf0ace09f41ef83e10ad615a41c183b0833b06bc0ce41a987ba0b9c1dc832507a2247c246419d81ba04440ce82c1059a0b1c294852d0a4e0f8413e80b70a55067612d814f0a52067429683e10346149c13e852b017e07bc0d4890d0a31068e0db80e105fe01f4064419d84b60fa41d88385017e0e0c293852b0a5e0f7c13e40bf81c202fa0cdc20b06060cfa05fc2fb017d044e0f2845f07fe110c08940c582ee0f84062414f84b6086411740fd803e03fc09c80ed01f903160cd83b9018905061498082814f038405380ad00f20822080c1d902d502be05781f703d20254010802300a6002400381410202145c02281250a65052e12d81fb03ee0f741f1854d0a8e0d9c1b7410183ee07a40b8818502fe063409280dd0296011406685e90b5204042f7414b8b3a17342ec85cf0b96068c1f081c903c5050605781f703d205c404a802100a60024003818302fa06240c5812501ba02c40a080450392140c28e81010a59050628d85090ab215a4066810183460f840f140b98092011c28d40af812a0094010802300aa03740048007003e02bc05c853b0ba616ac23e80cf056a0b2c16886110c2a0bbc1f0819c817302bc04a80210046014c02a8009000e007c0568517008a011c299853f01721a9c3b886a301d603a40e081b5026602f40e9820281a70dd41a340b9815a0204102853d010201fc2828291052602e40f981f5020102e605c853101d2069c11d86ab079a152a05cc133022d02be04a80250042014c06e8009000e02bc05c8523008a03342af81410d4e034c0f3814e828301fc06981e703de077c0e981d9060d03be2318214817f0c4419f40b98296007c0108025012a02bc05f8111023202e4003800900461ddc0b580ef0ee50446088815c817f02e405f8149012a008c0048007000606b40fe81ff03821dcc05e818f02821dda0d6c6a70d46080c080c1ad038202f205cc0bf015e02540128021000e007c06980810222057408080bd05ea0c440e580b901fd072e35586a90181040604081ad01fe244405cc1ff03fa096c1638151076205ac11780b105220864060831d020202e40b281690f19071e196832f040507161f583708223012402385de817f007c05f80af012a00840298009000e007c08881af826a03fa088c07f0d4e243c3518139040606bc05e811103830c44060819f85ea0bdc105411182d604420cac1df03a607640e2415d8a4a01142b0414f83be074c0ec8307038903be0b080ef008e15e2069c1350249030612d814f067d02c628f80450ab502be00f847d059e0b2c10440958042008c02980550012001c0588095015e0302062c3d112420792060c0df03d2034c190831b062a0c9c18281fb03e2037406285050a9a15142a183dd05d609f40608541083e108420383ff0912123c192829705720b642a483b3076a0e042a540c581be07a40698321063e05c40c1817d031603140ae817583ee07a4092415d81ba15b428889171232068c0e58231064502560578094817f07ac07f4095812a07840ee81db03aa07bc0e080b101be0094010802300a603740048007038e14ec282854d0a7214dc29983dd033e012405f853f083e108418f825b080e0ffc22c845f03ca)) (q (ReplayFast.packedGroup 6 0x3c608e80f084d7019c1354291801e0a4217fc16302be0a54146c2e305190bee0b28063028d0ade08682b685f30b4c11a41d581f20752135c163028503c6033816301e210c4219843b11be041c135814283ab03ac0748149021a050c0ea810685970b2c05542ed829203aa0d4c1a90865098e00b826285bf019414f816905d90b1614d82c48277097c09d42a1853e05940f541bf91be06fa125c24b05cd07ae02e82a083670f0c1de81b303d5098e121826304250a4602e829085b70b6c16f833e83cf0f040f581e703c50bce144820a851b0df413c426d851a09b2069c35b01a50bc60d8843e85df02bc13442ed8032026a07bc169003203da175c22d04110b9e114821e841f090410742d98236005407b42cf9196041a162c01d04290af61048207057e0bf419f42bb844a09ec10442b98236041a132c20b04f6099215bc0f901d10ad6103820b044a09ec10a88ef03850a8604f8009001e026420a81be852f0fe4228814280e3050c03881c2852300241fc428d88de08d213fc35b0696034a13ec109028a09ae086814901d9098e11981cf844a06720d7c01b042903be07780d680df000403a806f0286073c04c411185d6044206cc01b035d030e06c80c284a70f741e94251892210b2100c45b0401093e22d84528477116c20c42318916105a117c49b08f1085e255840a83cb11840f2400587da0012100c3fb0009035e1f7800481a3035c068413b81ca04ea02bc0e500ad016607280588157038c05541eb87ce0f320f4c3e90761078e1f283d883c30fa41d741df87ca0f5a0eec3e70795076e0a381d50211076622e81e483ab241c22741d386aa0e6a07ec26b047203f20e5c01901e9072611b846f04d904b6129832b049d04a609481eb0259070e033826883830df41a341a1802e235a0c1c183034106fe1fa8004836f014402641b5919a112a0d8c48b082106be1518216835b0fcc00241ab81f603d20d4c497093d069624b84ac8347046c46841a187d60f9c02d867d076e19920cec239040d066e00e88f31189066624e8494832b237411b4183869e199a0c0c0f702fb00141fb843482bf00740af417b879e127424a836282f3085c0bbc00508c612ac1f740ef895603ba0bac3cf06c5059e255849282bf23dc07b412b85ca02de05f8724805b1c6436586fd07ce0f940ff81ef02ee057c0958167005a05e439181210e52191432183b50c8100b636581ff04020cec02c816703de057c09581770dfa0f9c05b80bb02ea00b40bc817b0e461ca40be81210c7105f608183b70c8505ee1f586310c520d7c39141798d96057c122872282ef0cec196815f04a105d60ff81f5022d05c627a84fb009613920b3c34306820f9c1f283bf01760ef20afc33b065a057c1a5824c82bf0fac1f281ff03de049405c413b827601620aec361046611cc24c414f919204120a6c25d05ee0cfa0a5c327065608f209bc377051a09da016c33b066608f40164135869a0dec469413386e60e8208ac22d040d036e1b980e704f60e1a064c491084d02961b9834680ef08b401a406b845a00ca016c02d07ca07fc0fa86b9022e01ac26b804309e501ae01e803f0b65016e1f583e506760ccc10081ff03ea04542e380c900b601ac03b80a500b203061168030814b0f941f483eb0d0207d41998201022a171c064806900d601dc2cc80db00b6007c1ed82bd014a0e4419b832d03f607bc0b782b30181016e199805b067608f202dc3e507d60cec0ff820100b614040fa8333022a171c06480c50d3e1aec02886ce822b0cec199813301b20f9c1f283eb0d060bcc0d5811501860cec10081ff007a01642804133847a00b208ac427080a12c41f283eb07ce1a0c17981ab07b60f1a060c679072e030205fc3e907ce02fa089c377070d044606c830902be030a052c179075a02942538491083901ae38586f503f607bc0b5806a820312d421440fd84f6082a073c06707d20f9c1f2837307420e8c1c4829502b6052413488e70285037621988df0285033e389871d05361c9a03bc3e907ce01e403b838e818b0a4c105406b82c20302016c6eb07d20f9433a83e70cee0fac3398333040207fc0fd81f506ae0d643348619005a13fc06e80cf01ce19340d280c50192171407f8177003e00bc2c782bd00d602940a68595083503161f483e50cea05dc1f38677034a0fac33983590c320d5c3348069029a11541ff841b018a007c017858f057a0292067c3e507d219d41f5867306ae19a41ac8619005a13fc199820103ea18bc35c87250076171447e80c8805b0cec10081ff005a016a066c225041103061f583e907ca196432d80c106ae1952060c3e507d619641f4865b01820d6430340c18182007c062c1ff03f603fa060c69b07ca0fac32c83e90cb60d64303802d09f2030432b83e503fe07d435c803f022e18aa060c33b066608f205fc37705120e1a05cc36d06820daa05ac6fd0e46047437840b184da02be002847f092e0fd2054c29f0e4d029e0c98708812b12a4204407d87461c9a02ac2d704d5014e01280210046014c02a80dd0012007c04a80af01c201f40fd80a70152145c29d8045019a033c02385330a7e052c058813306520cc406040b184b607ec07082ff058e0cfc05f831d062e15142a68543012614dc0c0817b0a9214d41c980c5016a14e2054c175015102b607080c88153) (q (ReplayFast.packedGroup 6 0x11e00980e501c2038c025804707060de40438385097d02fe00980e101c6042c1c180bf0872021c47a804d071200fc1c0438981c2038c283803d0aa10e1602184b887070fe446743818076143a1bcc0e501be038c2728087098d06de0db81ac86e30de41d3402781ca037c07184e3004e12ea1a4c6a300a21af219bc4d509e2010c27e417181ca037c070833702e20d24313803b0b6d0d2602280490bc10cee1698235046e08fc19b431b86e21102132c23904c90c5607080e305160202137c06701620fe4169845106760c72089c24100b502e60ac833503e60d241c081dd067a045c1a380ed065e07f40f682e5032e0c740928383049a0e140fc80e103e6038c137808102260c6c18a80b8870b07e40f6816b069209d416483a6866f039406f8337070a0e2402184db009613b21c4c0e501be0384268804b099d0e1606f80e1007e011c01e859e866f0e1401e8336870b039407084ef0086134a1c1c34903f207b4154816b06a50e061bd837905c90dfe34a809f0db9094e34481eb0d79091e123870d04a61c52123c243048e1c6a1b9c2b906e3232416c411783fa07cc08b436f85e61b3219bc0df01c216e402285a485cb0cbc0f9833503da065c172831c84a7090412286c483d303ec374418b80c60cda0c2c001059d02ce0c580b282ab094c0c281e901d5044e089815486db130425f810309890ab614f8268835f0ab415d81ae850b0a141b44313839a034206ec0ed01d2052407c80dc82eb0bd4189813482cf059c0ba41c5838a02e21b5c33105650da61bb827685a30ddc1448274829b0534104418d85a206340f0414d8416053413b43678236048c44341b7853206da1a2c15101d504ae0a480b7816e07d2015c0090055020e04c80830285027608d812a8107052404e8082866f006419b426b82c60b6209fc46708d6237c21b826b027e23aa0a7c29b029e09a423d8483118e093c09f826a861f05840a18147027f052409f80eb01f223a20a7c29b061e23aa06dc14f02920514225844d118e10ec06d80f2829f03ac07680f9021a053c07941a586e6237c0d28145068a0eea1b2c17d11c90d8646388e486bf058c47241cb853e070c0b081ca835700440d543598242042a195c01902c20caa0dfc193037d0cae0c9832a867f00540c9833e83830d6c0e0435782c2059443c41cb88f6120c463824f03960d56176826a86a70eac1b28222820f047408382b701e5078e0b480f483af075c0f141ef871a0e1c0c381ee868b0f140a4838c830300640b08180864b0054192433f91f2110219dc18f028d0cde0b08296866705a4400432587f20c920aec24502b90cb60b088e486570474470422780260802015c01b044e027c07d802a865303ec07941a184860682193c1930215037606e80f4864b10fc15c42df91f60b7a191c8f104d1071e14e840f035d02ae00d81c6806702ac01941c7853a23c415641af853a06ba099c133038e0ce415741e9830e07a2187c8e704d10c264768098855b019415642cd855209d20fac01903e901be02f806e84b7096412d415986b605620dec293041106ee18781bc815b06ec05642c985920c220c2c2cd0309060e180818281570624055425b84b6081a190c2470246057a18fc2a304290c7606f80e1017902961a480a4861b0dec154827881530c34054431b867207e41cf81e0862b0cf40fe81c4841f0904104820b044a08e4480820e8613061c1c281e88163019c0584307803a0802101c2450246080a181c22104b6088a05fc0bf02150bc617b823c85b708b411042c3801a09140ca42c1868a0e1c0c3838c83a30c340e880d0837f06fc0a342bf808a1a8215ec4e90116132a0bcc017048605e215ac2c7057e0882156c29d04d10a1e0ee838c84a70b341648208829b0c3c0a640ad860602b20e4c2d703910536160814c8477091411b4203846e103402741ff81ca037c07185910996011c29441fb847611aa0fac16100c605f407a41ef858607820dec2bf04de0ac20c2c18b03d1060e0de81dc82b30de44814085850e0214040818508f900b601682bc82af00b416d414d805a053209ac02d067d04ce0168202820b05640f8815681b70adc08240b781f203aa054c1d104a5029e2d3808b0a2501f62d0808d0a15015e074811501fd00b605b80a70e520fa41f3870900ce1c941ba8387071209ec0a4802d04d2120c127807d028500b60548057026a1c743848725005a0fa41f380da8257058400c88e0814f1bf438c80a705ae02de05b871c814f0ecc199832d0256029c1d983e903ea07bc0cb8182824f173c300808d0a6d033e145820a80fb00b41f483e502b6059403e40bf85e2013a05ac2250486005c02dc8d50465015e39287190e2602fc02b80b50e12006c02d40b5805a0fa41f282950266033a02dc0bf0e3a019c1f483e7056a08e4102826d070e0b5c1ba872880af02fc38e805b07d60fa419b832d0e12015c15680cf0cda0d3c337405b80b602d43944057805a1c9402b8208816b0d4c37883e903fe07ec0f78307024e02d4384816b02c218da183c02d07d60f940ff81ef06b604941b4405b86a20fac1f483e700b60d4c33f405b86a2016c1d983b507d60fa4199832d016e0d4c172867a85db03e417640e782460054079405784f6039a01ac05900ae04f401a430584560822109c37d05c609da0bbc1770425) (ReplayFast.packedGroup 6 0x1abc342800f00420cbc07280df01aa038419e80e3008e0c5408b824d0d661a8c121805d0bc2177401d84e70b4a06b409881a705d20a64061804f0a4a032408f80a103c9011e01280370d620ce419780df067a1ad4157829d049a1acc12185e2806f009401b40438042021c046820108d6084201bc32f067a07f40f68117049a04940b840278216015c04680e501c20cda012c00f0042039406f80e101c60834060802505a602f40c78037008e019402480270706045c08580210d22014402b808d011609bc37b4027822e042c010800f00ca080423a83f9087e0464022804b02e2015c046808b04de1bdc06f80e1041a009416980bd031e042438280e501c208cc021802709a90126010806507f210fc06f80e1041a009416980bd031e1abc22086ac808f00dc106802505a6037c07080bd031e003c01080470d6a1abc18a86a300ba0e0c08d86ac808f00dc106802505a6037c07080bd031e038c07280c1001e0084023831500921a2c348805d0706046c3474049862a083401282d3022e042c01b80df01c202f40c7800f0042014402b8087013e1b5c024838280af03940718381070a0de2024c037041a00941698117023205c406f80e1017a07cc0f68197004e0a32023c20d004a0b4c08b810b01be038405e818f00421bec02380bf02361bba01bc20d004a038c07280c10d421a2402080370d910106007802100ca0fe4228843f0d0e1b0406f80e105a602f40c780d50d8e045c16a810b0706042409781cd0626043c361810103b205140b98146806f03940718315022e1af404f8388801f0394071801b001d009e10c8206804b009401380370e2100ee01088dd009100de08b829501c6039406081f901c207f40f6812501fe03a4020803702de0d34111823f0076045c01080e501be0384044808d09b2167402b85c88077141425e85310a66242401d82be80af080401d8475009308dc359402781ca038c007c013001e03043624025804a03840718027009201a436286db0e1e004c040827b00ad01a601080e501c603040078069001e0384071808104f6015c36486970e2e038c0708081052601fc0a4802103f207cc0a9870700c60b0c14b871f02ca02e439040698dbe02c436c404980420c5414682e30db61af4154831d0db2004c372818f00c60fe422882fa804f0174012802106720cbc013870d0d8a1c0c0098201016211d43878237051a091c0ac82b2804f01a401080e501c60304007802704a61b0c05881650d921b44014c2a90519009e07180e50182017401080270df21a4437b81eb0586059437f81590e01009e07180e50182003c08b8027031e00a2013c05d0042080423a806901ca037c01382e300fa023c11b8383009213aa03ec37f00f9009e010805d01ae2474013809f012e023c38b80b10e09023e1008475046e012c1c140298042017407180e50182003c10084750906045c0fe81ed063a0b8c01487170d6a049419d4029804202c438282650469009e010869301621a5a012c71103e607b401382e5062a009436e86e70d7a038c07280c10d161b5c08b800f0d460d2405d802902321b64010806303260e0a014c02101ca037c071833b06da11d4113808709c2137408184da804b045c07180e50182003c172831500ba0094363837f00fa1acc07180e501821a5418a837f0042014426580d7055206ec10b80cd005101f607280e101c61454266855700761aca013c1970639009602e807d013e07ac17281170042038c07280c1001e080423a807d03fa07b411b823f024a024c154808f004e0b0c01286be8127039407080e30a26132c2aa81ff00761a82047c32f067a07f40f682a903be071203ec0e301ca030434c405780420194057826680730df41384037806e00e2020c1e90d1900e606f80e3024d00de01b8093011e242201bc0df01c6150c04585d6804f1bcc0b4872a804b05a436840218d6e002c0128021007207ea012c0410d6e00dc012802680831adc00583150dc100de35480e101c6002c36986ed05260202013c00b000e1a2c07180e501821b6c19c832f03f207b436f82af053a009c0b58056804b0ce419781f901ca037c07081ed01c60c54012816d056200da012c31506720cbc07280df01c2038c0208025069a0abc01bc02700ae023403e80370985009607180e100fe0204164802480af039407085bd006e13da013c0e501be03840718093014e00dc15e4025862a07e40f981fd03da0b941b88215022e015c099402180420824012868b05261a72012c0e501c600c2010c0df01c6009c01080250a45085619e8335047900e607280df01c2002c0038039040a010410a838f062a1b641c686d4871f0e3c36d829d0dbd0e3e07080e30101085607280e101c60304040868a808307e40f6816a8073039406f80e10082133c01c85a28083039406f8041006e13920fdc38f000e002c07280e101c607ec060868b0102081408b810a83f70894001800106720cbc15783150db21b6c36a8161042a07ec04d438f81ca037c07084e9006e169a1c6c1610b4200dc26f438987020de401e8385808612fa1bcc0e501c2038c1c08507007e12e2085c37902150e0607080e30a1e039407185510076131a1bcc0e501be03841bc85a3007613921bcc0e501be0384021803f099d003e00780130d11042e07280df01c2176c2cf803d09b5)))) (q (q (ReplayFast.packedGroup 6 0x1d5201dc34b030100e621a843f020d003e00780b70f99009e1bb82f30512009c0a2830503de09c40cf809e801f003c014803b021e003c01c801500ae01a402883f880d310d4456832d117d00de1798289004e0824182825d043600da01dc03902d2043c00780e10076018c02e80570ff900ee00a83f9022610d401d88a880a3018c0bc4035845a0454060825f0069011604280448077014417680b0801f02dc0878039001e0384044803b00ba0c34169809100d21ffa01dc0150075003e08780e1007202dc0748377024e0174095800f0ffd04ae00a8123025603cc47280f9068a051a095c245086a10c4239819904760d8c169813702f20f3c0ba41278072043c05b81270072044c454412782d222b205bc0390316052405b80e082230c9415b8098821f030c074c03901c222ac072c12b0315038607087b1021e00e407087b7027e1eba070c0e10052043c01c80e101ca044441b80e900ae1f9a088c16900c6040c089811081cb20ec072885c821f059c07040b58512009c168817b016903a60b4805d0225038607080e901130d34154808881d303a43d880e901c20ddc01c810f107620f441b83cf048a048c0a6800f06c61d5c0b987e6821f0384061c3770696043c06140e98f6a038401c80270696018c0b081f5022603ec0a6875c81c320e407080390f720d341a5885b10c621841228123025e0d7a048c23b01d211b404883608223046c41540e19072049c07080390f72058403182a90222044c16d843503561d72093c0e106f60aa41a3812702b60d4a093c83900721ee40318111086a0b6441440e18072038400c88291072018c08181bf02361eea070c16102d220ea061c0e1017d02d6152809e810b0d0c0074045810e0a2c0678085060a049c02280ba80770aa401d82d3016900ee10084750552065411a823f0472030c1058155045200ea01cc87d004e0a241798209043600e20bfc451087e05fa0c0c027103d05fe0c9827c810b0cc4042406f80ca01ba06ac06701a90516180814480d30dec034408d86f60232017c02f0689045e0318116817f02fc16e80a0810b031c042417b85ba0a120bcc05d100105d602e880282e70a4424c411780ba1fca072c123020501be14f800100de03940e1806d0611038e00487568157083c13d80aa8087119c46684150085011e14f8117008e038a0b8c481035d05be032829d01dd057e120811d02bd05b61a5808681c70b7c071416b848a08ca0b3c34b038105763c3800b0fd9046608c873100121dc20abc77f000e1d520a9c0070f11053e3bf800b0fc9026600a8098829b0a2417540cd85a20334057413f823a040a02dc293037a082c112823900b5033614a80cc82030904191827b041d009601281cf020104ce03282ac804f009c044412f82f610c2084c01507f100be0a881bd005e0502016c34d045a088408482ab0059035609f80d505760b12077c2ef057603ba044c13305e6043c0448222804f0aa415382a5051204bc0938026822700541b24033841208e41128112806300cc018404982fe01220a3c161066500ee1a6837b074200ec05a41438286048c090886682871ef408e87c28177082401cc14704ba081411580bb04e500de01b8038813f0d0c04f81e103e2061c143409f8686027c0a18386828f0bdc17e8272828b060c0ee81b901d9050e0dc81dc826b0a2c139413385120ddc138413185160baa097c37703de0c04179412784520822064c1b30192079a05cc193017104961bd800e823f08b40de41198016001c3a3409d8326018c04e411782d2038c0d4839c8153046c054411180260fe206bc16303260c6a049c2d1015e0a5404940d18616034204cc11b11b6035a021c0430131043e11582a50441042e091815c80770b1c01d40e58386239c072408785b608b40848087043d042612d82e68207018c0c0410180ca071a07fc063065503a600a820281cb019c0a140e38032078a070c34b0495022617b808881bf018c18740d580ce053a054c0110651011e02380a8819b0b4c46c40c98632075a061c34d0552087205fc0a101770b8401340b986b204840b38438816b0dec13c40b382360ae400a88fe8163058c07a40af85120da2053c15111fa0d14059838a8147006c18f40a184f209dc1538283004d027e1a1838a80430a7c010409785160822049c2d30341023e234847304c502361a682a904f209d4111830306220bd415a802681130c4412c8026810f0c5c016408380c6105446f808280ff03640da82fa80fb058c0d54079831203fa038c10d06e501a614582cc80af0a2c109405182c60a5a025c8dd0465012603c82ca808f12dc12881d0808b0a9c013400f8516003a021c061089611ec0384041862e081c12c802c807f0ddc144800f801e09d201ec20b041208e405a400f801e053201dc00f02e900b6007802c806f003c0ab4027801e04d2012c2d704d9008603280f7085e09a2007c335001e0cf411e400f804a00dc350836f0d8a003c0108339065e1b241578065053a080423a80e1022e1b1c0208027046a00fc01e85b0806f009401080370d62011c01d86b500ca0a740bc86b280771ac43578685001e008419780e501be038419e80e3062a093435986a30486017401d83f904020b4c21f8475017a08cc0c783830212011426484d30086028c0d382570221011e01280370d62) (ReplayFast.packedGroup 6 0x114406f404182360054024843707fa03cc15b82b8806b03b4075810d01f202ca019c16500dd00c60a881408047018c02140178f6a012c011801700b22102011c81b002e210c018802300d6214a011c03110aa006400a80c50472214c0918849048a05ac019846d11ea231c02680e700461d6a019c0c5047200540b584750402019c41a4029840211d4241802880630d2c42a80d30062209442788310032019c036833e806300c40258035003200cc0418041013a01d2019c019002a04241008435090611d401982d7105e02a43b0403381fa08d2018c85500b6000c00c803102ae01a40c980d708820a4c16b8033034a10f202dc85500320054062823900b601940848201086a11d411a82d710ca20f403e876080b706f411580c504ba0a4c052823d018e0c0404082c108f900c60398756802f012c42888550096212401880610486005c02d803480c3017442b403180962154424806100620d6c052885480c3090c00b805b006a018442c404b801e210c01888350096056403b8817104a02744274077903620a408d809310c6023c193404b909201dc40d88290486012c42b407780fe01dc414809310c2035c431407f9026205c41088230486064c03f407780ee2092039c0070f010186121806080bb090c00b805c80c30a740e4405d85360184191405580ca0172010c02100a901b603687588037006c0b7405d80c601743fd406b86ba00c4048806b00320232035c82900e600d43ad87b5048a0034090806b0f0901ce01a80310f661d6440b882500e603ec04c4091801e00fc422408d8062210a043c00d00d501d63f280090ea901ce41f87e9003200243ac404180821d82036c0070f05018613d803c8097046c17f4035806a20cc03087e6806300c44294025853a019416b8024806300c441a404988d611d4131403382a61d7a018c0310066006c41680cd104900ce043824100620834096801b006603340828129103e0474319816101fe18d4046824100be012c039807500da16e431f80490ac10236046815e811f023c21f408d852a0a343f8404b8482012a019c28b0066082a043c031102e03fc42782e3015e212a03bc84f01ae2132035c007036d00c603588471032209c120811d02c200c40cd8435044a11cc0ce823280d7019c03b801b00d501de40b829d02c20c843d9406b853a0402028c29911ea119423682628097012c0e78176808b090414e80aa808300243f84037853603ba01ac05f00ce1faa018c11d118900a602a82d7004309ec482820a8033003c00c8029113a21ac1168209010e00b413d834b114a2284010811d110500a603b8051003200a4043834b045a081c11c8209006a00dc01887ce806b00c44584029810e0d2c1168207047200b40288019110e00d409487c1031a0d9c085834f06a218f200cc019005a22ec00c8045010e0144035808d00ce0d2c01480410fad0236043834b045a082413d802d112222340a1802080d7003c45b404580320114412800f108e08b43d9811b041200b413d80211099011600c881680530474033806a803301dc043834b005a01440468019008a019c0238027023600a43f0406b82c607540784019810e0d2c116820904f600b400c81cb112d0066033822d040e08e4104827b005a058400c80dd027601ac07c80f5086a11cc240816b02661f1a046c077010e0d2c007802d00a20d5c031808d0032037408682cf06e604743ec408d801e224a03bc05900a220a40b6822d005a082408a827b00622184010811b023a1eda02cc00f10a101461168209040e21f4018c22d023e0a3c018825f00b207dc09e82cb00ed011e0c9803a804f0584013404582c20474013402982c60064013829f0052047425081d3008d010600a826b008a05f201dc161003200ea01bc16b002a11cc01c4029849e10dc1aa80b0804f018c00c8027059d004e00a8050801f004c00787d48027004c014800f117100a604680b48027059c02080570026003c050809f0052228445287f911060d34043803905221da2014c00f0082027c01b80570052058404888c902c2004c06e81a3111d02860208037001e027c44780891145027e007803710e5024647282d91119022608d80450205010600788488053018c02e87f8801f003c0148040810b0214004800b0e6d02163a680070eed020e07187e68083003c0b3800f06fa00dc10982e3051a0a0c14080a1054e08a402080c906820b9a029c773000e1d22028c11b01b501160b180030002009c1b9400f811a003a01dc1db004f043406e400f804e003c0a687dc801f009c007804500761cb4004876c8077002c0038742804f014401d80271155014601d805100a605840078003000208b41758131022a0a04018813b01b9014e01d800f010600fc02280528107003c0038009004e01143be405180a208b404382eb022a0d0c14582810062097c05f40538ea2002c39e4051801e00fc3c880070ec900ee007803b0106014441b883d10760914091812f01ed0146000805110be0914091832d086a06c4239804d02d6014c11c81150ec1020e40a803b1046003c04187890016001c3f781310ebd020e0078165010604c40ae82450172053a041c00f0002046414580cf047202ec14a808308e205ac40e403b801e030c01d88390186014443140698f16001c3b04051813a1dfc0a780070262)) (q (ReplayFast.packedGroup 5 0x24029400580ce0082001c87510a2000600080130ffa000c00c80048007000c4598003113e003c00a88b68007001c1308002800f00040038011007e2262008c007114e024c3e6400f807e001e00088aa80070004001879b0026002c3fe40038006000400d88a68007226c000c005003200043ca80010006002c00987f680070004009800300be1fda001c889060e1f14024888a8003001400c80e5000600040038013001e058401d804301ba063c0c88469046211cc240810d035e06141b9811d00220a8c06c80a30136089412a80cb01a20c2c103842b047202b411780bd05f20922008c013003a00fc008401d803a002c4088159101d00763d581590f51003e0018001001e00fc0b080dd00e21f4a007c0030002004c0b080dd021a061408e801d02b2003c402800b00661e7a00ec7a10016201a007c7a300162022003c0e50026007400380250016003a012c7a700821dba00ec013000e202c00587a4800f000c0234005800a1dac0028767000a001c01f873d007e004c072800b0ea1001e0038005003a1ce407280130e5e009c019811d0e7e056439d401d81ca002c009874e800f0014003873500261d2c00580e4802b007400a4007800a018c07280070016011c3a040078026011c3a94005800a001c45540118fbe05643f1400f8f5a01044064005802600140078055000e22140038005004a09fc0088013010a0fe401c88a8804b0014007801300aa001c4428011000a001c00980850222003c3e887cb00521f22011c245010d0016015800700260214011803f110a004400983f9007200bc012889b00960012017c159115100963cb8799006e1e72011c03f000e226c01288a6802b058414e802302e2010a003c01301ca0024003877a800b00440028095002900ae009803f00a9005601587fa8027004c02b80170026005401788aa802b0054009802f112a02243ee4015802600bc01e8035003222540318161009a00540088744809b037408683730fc500d6009802f006a22d201ec01302b200bc01e8027023a046c3ef403d802600bc44a40358026005c0178035115500be1ba802e806b005c01a803d0fb603543f1403d912a00d445c8049118210dc1354035802605643ee8129002e0074106812d112a00d408d88b9007a0124121805100f610dc027856101160b62017c293005e029a009c01305160824067825d024a003c02c8097019e0974026405982960dac11e404d819e0bc409a40138026005a010c2d702fe11cc2408020804b227c01288ae8077018c01d40138062230c45e88951156019c0c980130fb9012e003801a806300bc47e8345006204e403c4043886a) (q (ReplayFast.packedGroup 3 0x5c01680010ec5000e00b800110fa007c00680050016005c0168003002600040188007005222040ac878f10f600243df400d802e000400687be800b007400f80170006004c000800b001e0014436400f802e000443d8003002e01140094003802a000a005c0170042003c008801d0016000401880190fea1d8c150887e8043005c000800b0f7e004c00d800100ba21fa005c0150015006e000811700ca0004018801a803f20a40008868803b21bc00088428037005443b4005800a05644404015807e003c00b4013800221c2008c00110d9002e0008874800f014c003800b0e65003e000887c801304840114007803e) (ReplayFast.packedGroup 0 0x801b002d000600180050016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13256 : (runProg 6 (evenMask 217) (s13256,get4 s13256 0) p13256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h11 h50 h52 h66 h69 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u13 := (R u77 Z618 77)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s13256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7246 u89 89),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1657 96),Z3333,Z5357⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R (R Z7626 u54 54) u83 83) u118 118),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u98 Z2164 98),Z3704,Z5870⟩,⟨(R Z1041 u116 116),(R u112 Z2388 112),Z4900,(R Z6486 u85 85)⟩,⟨(R u96 Z1446 96),Z2984,Z5013,(R (R (R Z6948 u18 18) u70 70) u89 89)⟩⟩,⟨⟨⟨Z152,(R (R Z7499 u18 18) u83 83),Z152,Z152⟩,(R (R Z1815 u67 67) u97 97),Z3452,Z5403⟩,⟨⟨(R u11 Z568 11),(R (R Z7708 u89 89) u101 101),(R u11 Z568 11),(R u11 Z568 11)⟩,(R u11 Z2208 11),Z3857,(R (R Z6030 u70 70) u71 71)⟩,⟨Z1164,(R u112 Z2437 112),Z4926,Z6646⟩,⟨(R u32 Z1530 32),Z3046,Z5061,(R Z7005 u70 70)⟩⟩,⟨⟨⟨Z265,(R Z7532 u18 18),Z265,Z265⟩,Z1989,Z3525,Z5561⟩,⟨⟨(R Z693 u13 13),(R (R (R Z7846 u54 54) u58 58) u118 118),(R Z693 u13 13),(R Z693 u13 13)⟩,(R u112 Z2273 112),Z4737,(R (R Z6122 u71 71) u85 85)⟩,⟨(R Z1275 u17 17),(R u113 Z2511 113),Z4945,(R Z6730 u70 70)⟩,⟨Z1572,Z3156,Z5154,(R (R (R Z7107 u71 71) u85 85) u89 89)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z7564 u18 18) u58 58),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2083,Z3618,Z5712⟩,⟨(R u112 (R u96 Z819 96) 112),(R u77 Z2334 77),Z4773,(R (R Z6214 u54 54) u118 118)⟩,⟨(R u11 Z1374 11),(R (R Z2810 u51 51) u53 53),Z4971,(R Z6805 u18 18)⟩,⟨(R u96 Z1608 96),(R u48 (R u32 Z3283 32) 48),Z5277,(R Z7168 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7263,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3351,Z5363⟩,⟨⟨(R u11 Z516 11),(R (R (R Z7655 u54 54) u85 85) u118 118),(R u11 Z516 11),(R u11 Z516 11)⟩,(R u98 Z2170 98),Z3733,(R Z5958 u71 71)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2405 48),Z4907,(R (R (R Z6516 u54 54) u89 89) u118 118)⟩,⟨(R u96 Z1456 96),(R Z2994 u114 114),Z5018,(R (R Z6957 u18 18) u70 70)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z7507 u18 18) u54 54) u85 85) u118 118),Z163,Z163⟩,(R u98 Z1845 98),Z3460,Z5423⟩,⟨⟨(R Z613 u75 75),(R (R (R Z7723 u54 54) u89 89) u118 118),(R Z613 u75 75),(R Z613 u75 75)⟩,Z2229,Z3866,(R (R Z6046 u18 18) u70 70)⟩,⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R u112 Z2473 112),Z4931,(R (R Z6688 u54 54) u118 118)⟩,⟨(R u32 Z1534 32),Z3050,Z5074,(R Z7018 u70 70)⟩⟩,⟨⟨⟨Z310,(R (R (R (R Z7541 u18 18) u54 54) u101 101) u118 118),Z310,Z310⟩,Z2001,Z3533,Z5611⟩,⟨(R Z723 u70 70),(R u112 Z2280 112),Z4743,(R Z6142 u71 71)⟩,⟨Z1307,(R u113 Z2612 113),Z4949,(R Z6751 u83 83)⟩,⟨(R u32 Z1577 32),Z3207,Z5193,(R (R (R Z7120 u71 71) u89 89) u101 101)⟩⟩,⟨⟨⟨Z459,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),Z459,Z459⟩,(R (R Z2107 u33 33) u57 57),Z3649,Z5760⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u48 Z2350 48),Z4778,(R (R Z6350 u18 18) u83 83)⟩,⟨(R u11 Z1380 11),Z2835,Z4976,(R (R Z6831 u89 89) u101 101)⟩,⟨(R u96 Z1644 96),(R u112 (R u96 Z3309 96) 112),Z5327,(R (R Z7207 u18 18) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z7276,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1787 u33 33),Z3388,Z5375⟩,⟨⟨(R u11 Z524 11),(R (R Z7665 u85 85) u101 101),(R u11 Z524 11),(R u11 Z524 11)⟩,(R u98 Z2180 98),Z3763,(R Z5982 u85 85)⟩,⟨(R Z1116 u18 18),(R u112 Z2429 112),Z4913,(R (R Z6582 u54 54) u118 118)⟩,⟨Z1477,Z2999,Z5030,(R (R (R Z6968 u58 58) u70 70) u83 83)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z7514 u18 18) u89 89) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1873,Z3501,Z5484⟩,⟨⟨(R u77 Z647 77),(R (R Z7727 u58 58) u89 89),(R u77 Z647 77),(R u77 Z647 77)⟩,(R Z2238 u75 75),Z3878,(R Z6066 u70 70)⟩,⟨(R u32 Z1215 32),(R u112 Z2477 112),Z4937,(R (R Z6717 u18 18) u70 70)⟩,⟨(R u96 Z1548 96),(R Z3104 u116 116),Z5096,(R (R (R Z7084 u18 18) u71 71) u89 89)⟩⟩,⟨⟨⟨Z354,(R (R (R Z7547 u18 18) u54 54) u118 118),Z354,Z354⟩,(R (R Z2027 u71 71) u101 101),Z3560,Z5666⟩,⟨(R Z748 u13 13),(R u112 Z2287 112),Z4754,(R Z6162 u71 71)⟩,⟨Z1353,(R u52 (R u50 Z2640 50) 52),Z4957,(R Z6761 u58 58)⟩,⟨(R u32 Z1582 32),Z3234,Z5197,(R (R Z7127 u71 71) u89 89)⟩⟩,⟨⟨⟨Z475,(R (R (R (R Z7607 u54 54) u83 83) u101 101) u118 118),Z475,Z475⟩,(R Z2130 u97 97),Z3666,Z5787⟩,⟨(R (R Z958 u17 17) u51 51),(R u48 Z2362 48),Z4807,(R (R (R Z6432 u54 54) u83 83) u118 118)⟩,⟨Z1413,(R (R Z2892 u116 116) u118 118),Z4982,(R (R Z6903 u18 18) u70 70)⟩,⟨(R u96 Z1648 96),Z3320,Z5342,(R Z7214 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R (R Z7494 u18 18) u83 83),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1796,Z3430,Z5389⟩,⟨⟨(R u11 Z536 11),(R Z7698 u89 89),(R u11 Z536 11),(R u11 Z536 11)⟩,(R u11 Z2202 11),Z3824,(R (R Z6010 u54 54) u118 118)⟩,⟨Z1148,(R u112 Z2433 112),Z4922,(R (R (R Z6612 u54 54) u101 101) u118 118)⟩,⟨Z1519,Z3018,Z5053,(R (R Z6985 u70 70) u89 89)⟩⟩,⟨⟨⟨Z260,(R (R (R Z7519 u18 18) u58 58) u89 89),Z260,Z260⟩,Z1924,Z3519,Z5534⟩,⟨⟨(R u77 (R u69 Z658 69) 77),(R (R (R (R Z7809 u54 54) u58 58) u101 101) u118 118),(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,(R u48 Z2248 48),Z4733,(R (R (R Z6084 u54 54) u70 70) u118 118)⟩,⟨(R u96 Z1238 96),(R u112 Z2483 112),Z4941,(R Z6724 u70 70)⟩,⟨(R u96 Z1558 96),Z3121,Z5107,(R (R (R Z7092 u18 18) u58 58) u71 71)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R (R (R Z7560 u18 18) u54 54) u118 118),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,(R u112 Z2058 112),Z3589,Z5704⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z2318 u13 13),Z4768,(R Z6190 u89 89)⟩,⟨(R Z1358 u89 89),(R u52 Z2646 52),Z4966,(R (R Z6798 u18 18) u101 101)⟩,⟨(R u96 Z1603 96),Z3262,Z5205,(R Z7154 u71 71)⟩⟩,⟨⟨⟨Z498,(R Z7616 u83 83),Z498,Z498⟩,(R (R Z2135 u73 73) u97 97),Z3684,Z5859⟩,⟨Z989,(R u112 Z2377 112),Z4848,(R (R Z6462 u85 85) u101 101)⟩,⟨(R u32 Z1432 32),(R u113 Z2930 113),Z4994,(R (R Z6909 u70 70) u101 101)⟩,⟨(R u96 Z1653 96),Z3326,Z5347,(R (R Z7240 u89 89) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7247 u89 89),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1658 96),Z3335,Z5358⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R Z7635 u85 85) u89 89) u101 101),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u98 Z2167 98),Z3706,Z5871⟩,⟨Z1044,(R u112 Z2389 112),Z4904,(R Z6498 u89 89)⟩,⟨(R u96 Z1450 96),Z2985,Z5014,(R (R (R Z6951 u18 18) u70 70) u101 101)⟩⟩,⟨⟨⟨Z153,(R (R Z7500 u18 18) u83 83),Z153,Z153⟩,(R (R Z1817 u67 67) u97 97),Z3454,Z5405⟩,⟨⟨(R u11 Z569 11),(R (R (R Z7709 u58 58) u89 89) u101 101),(R u11 Z569 11),(R u11 Z569 11)⟩,(R u11 Z2209 11),Z3859,(R Z6034 u70 70)⟩,⟨Z1167,(R u48 Z2463 48),Z4927,(R (R Z6676 u54 54) u118 118)⟩,⟨(R u32 Z1531 32),Z3047,Z5064,(R Z7007 u70 70)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7534 u18 18) u54 54) u118 118),Z267,Z267⟩,Z1990,Z3528,Z5564⟩,⟨⟨(R Z695 u13 13),(R (R (R Z7847 u54 54) u58 58) u118 118),(R Z695 u13 13),(R Z695 u13 13)⟩,(R u112 Z2274 112),Z4739,(R (R Z6126 u71 71) u89 89)⟩,⟨(R (R Z1278 u17 17) u57 57),(R u113 Z2512 113),Z4946,(R Z6731 u71 71)⟩,⟨(R u32 Z1573 32),Z3157,Z5156,(R (R (R Z7110 u71 71) u85 85) u101 101)⟩⟩,⟨⟨⟨(R u11 (R u1 Z420 1) 11),(R (R Z7565 u18 18) u58 58),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z2084,Z3644,Z5714⟩,⟨(R u112 (R u96 Z822 96) 112),(R u77 Z2340 77),Z4774,(R (R Z6216 u54 54) u118 118)⟩,⟨Z1375,(R (R Z2813 u51 51) u53 53),Z4972,(R (R (R Z6813 u54 54) u83 83) u118 118)⟩,⟨(R u32 Z1632 32),(R u48 (R u32 Z3284 32) 48),Z5286,(R (R Z7170 u58 58) u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7264,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3352,Z5366⟩,⟨⟨(R u11 Z518 11),(R (R (R (R Z7662 u54 54) u85 85) u101 101) u118 118),(R u11 Z518 11),(R u11 Z518 11)⟩,(R u98 Z2171 98),Z3756,Z5962⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2410 48),Z4909,(R (R Z6524 u58 58) u89 89)⟩,⟨(R u96 Z1457 96),(R Z2996 u114 114),Z5019,(R (R Z6958 u18 18) u70 70)⟩⟩,⟨⟨⟨Z165,(R (R Z7508 u18 18) u85 85),Z165,Z165⟩,(R u98 Z1846 98),Z3464,Z5453⟩,⟨⟨(R Z614 u75 75),(R (R (R (R Z7724 u54 54) u58 58) u89 89) u118 118),(R Z614 u75 75),(R Z614 u75 75)⟩,Z2232,Z3868,(R (R Z6048 u18 18) u70 70)⟩,⟨(R (R Z1198 u71 71) u85 85),(R u112 Z2474 112),Z4932,Z6694⟩,⟨(R u32 Z1535 32),Z3051,Z5078,(R Z7020 u70 70)⟩⟩,⟨⟨⟨Z320,(R (R (R Z7543 u18 18) u58 58) u101 101),Z320,Z320⟩,Z2009,Z3555,Z5612⟩,⟨Z724,(R u112 Z2281 112),Z4745,(R (R (R Z6152 u54 54) u71 71) u118 118)⟩,⟨(R Z1328 u18 18),(R u113 Z2613 113),Z4950,(R Z6752 u85 85)⟩,⟨(R u32 Z1579 32),(R Z3208 u118 118),Z5194,(R (R Z7121 u71 71) u89 89)⟩⟩,⟨⟨⟨Z471,(R (R (R Z7580 u83 83) u89 89) u101 101),Z471,Z471⟩,(R (R Z2108 u33 33) u57 57),Z3651,Z5771⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2352 48),Z4779,(R (R (R Z6384 u18 18) u54 54) u118 118)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z2837,Z4977,(R (R (R Z6834 u54 54) u89 89) u118 118)⟩,⟨(R u96 Z1645 96),(R u112 (R u96 Z3310 96) 112),Z5328,(R Z7208 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R (R (R Z7489 u18 18) u83 83) u85 85),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R (R Z1788 u33 33) u51 51),Z3424,Z5376⟩,⟨⟨(R u11 Z531 11),(R (R (R Z7668 u54 54) u85 85) u118 118),(R u11 Z531 11),(R u11 Z531 11)⟩,(R u98 Z2182 98),Z3820,(R Z5986 u89 89)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u112 Z2430 112),Z4915,(R (R Z6584 u54 54) u118 118)⟩,⟨Z1484,Z3005,Z5033,(R (R Z6969 u70 70) u83 83)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7515 u18 18) u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3503,Z5513⟩,⟨⟨(R u77 Z648 77),(R (R (R Z7771 u54 54) u101 101) u118 118),(R u77 Z648 77),(R u77 Z648 77)⟩,(R Z2240 u75 75),Z3880,(R (R Z6070 u70 70) u101 101)⟩,⟨(R u96 Z1229 96),(R u112 Z2479 112),Z4938,(R (R Z6718 u70 70) u83 83)⟩,⟨(R u96 Z1549 96),Z3105,Z5101,(R (R (R Z7087 u18 18) u71 71) u101 101)⟩⟩,⟨⟨⟨Z359,(R (R (R Z7557 u18 18) u54 54) u118 118),Z359,Z359⟩,(R (R Z2029 u71 71) u101 101),Z3561,Z5667⟩,⟨(R (R Z775 u71 71) u75 75),Z2295,Z4760,(R Z6178 u18 18)⟩,⟨(R Z1355 u89 89),(R u52 (R u50 Z2642 50) 52),Z4958,Z6763⟩,⟨(R u96 Z1600 96),Z3235,Z5198,(R (R Z7142 u58 58) u71 71)⟩⟩,⟨⟨⟨Z476,(R (R (R Z7609 u58 58) u83 83) u101 101),Z476,Z476⟩,(R (R Z2131 u73 73) u97 97),Z3668,Z5813⟩,⟨(R (R Z959 u17 17) u51 51),(R u48 Z2364 48),Z4812,(R Z6434 u83 83)⟩,⟨(R u32 Z1414 32),(R u113 Z2921 113),Z4983,(R (R Z6904 u70 70) u83 83)⟩,⟨(R u96 Z1650 96),Z3321,Z5344,(R (R Z7216 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R (R (R (R Z7496 u18 18) u54 54) u83 83) u118 118),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1799,Z3433,Z5390⟩,⟨⟨(R u11 Z538 11),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u11 Z538 11),(R u11 Z538 11)⟩,Z2203,Z3830,(R (R Z6012 u54 54) u118 118)⟩,⟨Z1160,(R u112 Z2434 112),Z4923,(R Z6614 u101 101)⟩,⟨(R u32 Z1520 32),(R (R Z3023 u51 51) u57 57),Z5055,(R (R (R (R Z6987 u54 54) u70 70) u89 89) u118 118)⟩⟩,⟨⟨⟨Z261,(R (R Z7520 u18 18) u89 89),Z261,Z261⟩,(R (R Z1950 u34 34) u54 54),Z3521,Z5544⟩,⟨⟨(R u77 (R u69 Z664 69) 77),(R (R (R Z7810 u54 54) u101 101) u118 118),(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,(R u48 Z2254 48),Z4734,(R (R Z6092 u58 58) u70 70)⟩,⟨(R u96 Z1241 96),(R u112 Z2484 112),Z4942,(R Z6727 u70 70)⟩,⟨(R u96 Z1559 96),(R (R Z3130 u53 53) u57 57),Z5128,(R (R Z7094 u18 18) u71 71)⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R Z7561 u18 18) u58 58),(R Z405 u70 70),(R Z405 u70 70)⟩,(R u112 Z2061 112),Z3613,Z5706⟩,⟨(R u48 (R u32 Z796 32) 48),Z2327,Z4769,Z6198⟩,⟨Z1360,(R u113 Z2718 113),Z4967,(R (R (R Z6801 u18 18) u54 54) u118 118)⟩,⟨(R u96 Z1604 96),Z3264,Z5213,(R (R Z7155 u58 58) u71 71)⟩⟩,⟨⟨⟨Z501,(R (R (R Z7623 u54 54) u83 83) u118 118),Z501,Z501⟩,Z2136,Z3699,Z5863⟩,⟨(R u52 Z999 52),(R u112 Z2378 112),Z4868,(R Z6466 u85 85)⟩,⟨(R u96 Z1440 96),(R u113 Z2933 113),Z5002,(R (R (R Z6912 u54 54) u70 70) u118 118)⟩,⟨(R u96 Z1654 96),Z3327,Z5353,(R Z7241 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z7260 u54 54) u118 118),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u98 Z1749 98),Z3337,Z5360⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z2168,Z3708,(R Z5879 u70 70)⟩,⟨(R (R Z1064 u17 17) u53 53),Z2401,Z4905,(R (R Z6502 u89 89) u101 101)⟩,⟨(R u96 Z1451 96),Z2988,Z5015,(R (R (R (R Z6954 u18 18) u54 54) u70 70) u118 118)⟩⟩,⟨⟨⟨Z154,(R (R (R Z7504 u18 18) u85 85) u101 101),Z154,Z154⟩,Z1818,Z3455,Z5416⟩,⟨⟨Z591,(R (R Z7710 u89 89) u101 101),Z591,Z591⟩,Z2217,Z3861,(R Z6035 u70 70)⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R u48 Z2471 48),Z4929,(R (R (R Z6680 u54 54) u58 58) u118 118)⟩,⟨(R u32 Z1532 32),Z3048,Z5065,(R Z7008 u70 70)⟩⟩,⟨⟨⟨Z308,(R (R Z7536 u18 18) u58 58),Z308,Z308⟩,Z1993,Z3530,Z5565⟩,⟨Z697,(R u112 Z2275 112),Z4740,(R Z6134 u71 71)⟩,⟨(R (R Z1279 u17 17) u57 57),(R u113 Z2515 113),Z4947,(R Z6746 u71 71)⟩,⟨(R u32 Z1574 32),Z3158,Z5164,(R (R (R (R Z7113 u54 54) u71 71) u85 85) u118 118)⟩⟩,⟨⟨⟨(R u11 (R u1 Z421 1) 11),(R Z7566 u18 18),(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R (R Z2104 u33 33) u57 57),Z3645,Z5743⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z2342 u101 101),Z4775,Z6226⟩,⟨(R u11 Z1376 11),Z2827,Z4973,(R (R Z6815 u58 58) u83 83)⟩,⟨(R u32 Z1642 32),(R u112 (R u96 Z3300 96) 112),Z5317,(R (R Z7203 u18 18) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7271 u101 101),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1765,Z3384,Z5367⟩,⟨⟨(R u11 Z519 11),(R (R Z7663 u85 85) u101 101),(R u11 Z519 11),(R u11 Z519 11)⟩,Z2172,Z3758,(R Z5974 u18 18)⟩,⟨Z1095,(R u48 Z2411 48),Z4911,(R Z6570 u101 101)⟩,⟨(R u96 Z1458 96),(R Z2997 u114 114),Z5020,(R (R (R Z6960 u70 70) u83 83) u89 89)⟩⟩,⟨⟨⟨Z186,(R (R (R Z7509 u18 18) u58 58) u85 85),Z186,Z186⟩,(R u98 Z1848 98),Z3465,Z5466⟩,⟨⟨(R Z616 u75 75),(R (R (R Z7725 u54 54) u89 89) u118 118),(R Z616 u75 75),(R Z616 u75 75)⟩,Z2236,Z3870,(R (R Z6050 u70 70) u83 83)⟩,⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R u112 Z2475 112),Z4934,(R (R Z6713 u70 70) u71 71)⟩,⟨(R u96 Z1546 96),(R Z3075 u58 58),Z5080,(R Z7052 u71 71)⟩⟩,⟨⟨⟨(R Z323 u5 5),(R (R Z7544 u18 18) u101 101),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z2025 u71 71) u101 101),Z3557,Z5624⟩,⟨(R u11 Z741 11),(R u112 Z2285 112),Z4746,(R (R Z6158 u58 58) u71 71)⟩,⟨(R (R Z1333 u18 18) u58 58),(R u113 Z2615 113),Z4951,(R Z6753 u89 89)⟩,⟨(R u32 Z1580 32),(R Z3210 u118 118),Z5195,(R (R (R (R Z7123 u54 54) u71 71) u89 89) u118 118)⟩⟩,⟨⟨⟨Z473,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z473,Z473⟩,(R (R Z2109 u33 33) u57 57),Z3663,Z5775⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u48 Z2360 48),Z4799,(R (R Z6390 u18 18) u58 58)⟩,⟨(R (R Z1409 u75 75) u89 89),Z2838,Z4978,(R (R Z6884 u70 70) u71 71)⟩,⟨(R u96 Z1646 96),Z3317,Z5330,(R Z7211 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z7490 u18 18) u83 83) u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1789 u33 33) u51 51),Z3427,Z5379⟩,⟨⟨(R u11 Z533 11),(R (R (R (R Z7679 u54 54) u58 58) u85 85) u118 118),(R u11 Z533 11),(R u11 Z533 11)⟩,Z2189,Z3821,(R Z5998 u101 101)⟩,⟨(R (R Z1142 u70 70) u85 85),(R u112 Z2431 112),Z4916,Z6586⟩,⟨(R Z1489 u13 13),Z3006,Z5035,(R (R (R (R Z6977 u54 54) u70 70) u85 85) u118 118)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R (R Z7517 u18 18) u54 54) u89 89) u118 118),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3505,Z5524⟩,⟨⟨(R u77 (R u69 Z652 69) 77),(R (R (R Z7788 u54 54) u58 58) u118 118),(R u77 (R u69 Z652 69) 77),(R u77 (R u69 Z652 69) 77)⟩,Z2242,Z3881,(R Z6074 u70 70)⟩,⟨(R u96 Z1232 96),(R u112 Z2480 112),Z4939,(R (R Z6719 u70 70) u85 85)⟩,⟨(R u96 Z1556 96),Z3108,Z5105,(R (R (R (R Z7090 u18 18) u54 54) u71 71) u118 118)⟩⟩,⟨⟨⟨Z360,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),Z360,Z360⟩,(R u48 Z2035 48),Z3564,Z5671⟩,⟨Z777,Z2306,Z4762,(R Z6182 u83 83)⟩,⟨(R Z1356 u89 89),(R u52 (R u50 Z2643 50) 52),Z4960,(R (R Z6794 u18 18) u85 85)⟩,⟨(R u96 Z1601 96),Z3236,Z5201,(R (R (R (R Z7147 u54 54) u71 71) u101 101) u118 118)⟩⟩,⟨⟨⟨Z479,(R (R (R Z7613 u54 54) u83 83) u118 118),Z479,Z479⟩,(R (R Z2133 u73 73) u97 97),Z3670,Z5815⟩,⟨(R (R Z960 u17 17) u51 51),(R u112 Z2375 112),Z4817,(R (R Z6440 u58 58) u83 83)⟩,⟨(R u32 Z1420 32),(R u113 Z2924 113),Z4986,(R (R Z6905 u70 70) u85 85)⟩,⟨(R u96 Z1651 96),Z3323,Z5345,(R (R (R Z7222 u54 54) u83 83) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z7497 u18 18) u83 83),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1812 u97 97),Z3437,Z5394⟩,⟨⟨Z565,(R (R Z7705 u89 89) u101 101),Z565,Z565⟩,(R u11 Z2204 11),Z3854,(R Z6018 u58 58)⟩,⟨Z1161,(R u112 Z2435 112),Z4924,(R (R Z6636 u54 54) u118 118)⟩,⟨(R u32 Z1521 32),(R (R Z3025 u51 51) u57 57),Z5057,(R (R Z6990 u70 70) u89 89)⟩⟩,⟨⟨⟨Z262,(R (R Z7521 u18 18) u89 89),Z262,Z262⟩,(R (R (R Z1974 u70 70) u101 101) u118 118),Z3522,Z5548⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R (R (R Z7824 u54 54) u58 58) u118 118),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R u48 Z2261 48),Z4735,(R Z6102 u71 71)⟩,⟨(R u96 Z1244 96),(R u112 Z2485 112),Z4943,(R (R Z6728 u58 58) u70 70)⟩,⟨(R u96 Z1560 96),Z3152,Z5132,(R (R (R Z7099 u71 71) u83 83) u101 101)⟩⟩,⟨⟨⟨(R u11 (R u1 Z408 1) 11),(R Z7562 u18 18),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u112 Z2067 112),Z3614,Z5710⟩,⟨(R u48 (R u32 Z797 32) 48),(R u77 Z2328 77),Z4770,(R Z6202 u101 101)⟩,⟨(R u11 Z1363 11),Z2787,Z4968,(R Z6802 u18 18)⟩,⟨(R u96 Z1606 96),(R u48 (R u32 Z3274 32) 48),Z5214,(R (R (R (R Z7164 u54 54) u58 58) u71 71) u118 118)⟩⟩,⟨⟨⟨Z504,(R (R (R (R Z7624 u54 54) u58 58) u83 83) u118 118),Z504,Z504⟩,(R Z2158 u34 34),Z3701,Z5864⟩,⟨(R (R Z1039 u83 83) u116 116),(R u112 Z2385 112),Z4870,(R (R (R Z6476 u54 54) u85 85) u118 118)⟩,⟨(R u96 Z1444 96),(R u113 Z2936 113),Z5004,(R (R Z6914 u58 58) u70 70)⟩,⟨(R u96 Z1655 96),Z3328,Z5355,(R (R (R Z7243 u54 54) u89 89) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z7261,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3341,Z5362⟩,⟨⟨(R u11 Z513 11),(R (R Z7639 u85 85) u89 89),(R u11 Z513 11),(R u11 Z513 11)⟩,Z2169,Z3710,(R Z5883 u71 71)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u48 Z2402 48),Z4906,(R Z6506 u89 89)⟩,⟨(R u96 Z1452 96),(R Z2993 u114 114),Z5016,(R (R Z6955 u18 18) u70 70)⟩⟩,⟨⟨⟨Z156,(R (R Z7505 u18 18) u85 85),Z156,Z156⟩,(R u52 Z1828 52),Z3456,Z5422⟩,⟨⟨(R Z612 u75 75),(R (R (R Z7713 u54 54) u89 89) u118 118),(R Z612 u75 75),(R Z612 u75 75)⟩,Z2226,Z3863,(R Z6036 u70 70)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u112 Z2472 112),Z4930,(R (R Z6684 u54 54) u118 118)⟩,⟨(R u32 Z1533 32),Z3049,Z5067,(R (R Z7015 u70 70) u101 101)⟩⟩,⟨⟨⟨Z309,(R (R Z7539 u18 18) u101 101),Z309,Z309⟩,Z1996,Z3531,Z5610⟩,⟨(R u77 Z704 77),(R u112 Z2279 112),Z4742,(R (R Z6138 u71 71) u101 101)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4948,(R Z6750 u18 18)⟩,⟨(R u32 Z1576 32),(R (R Z3184 u54 54) u58 58),Z5189,(R (R Z7116 u71 71) u85 85)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R Z7570 u83 83) u85 85) u101 101),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z2105 u33 33),Z3647,Z5744⟩,⟨Z920,(R u48 Z2349 48),Z4776,Z6230⟩,⟨(R u11 Z1379 11),Z2833,Z4974,(R (R (R Z6824 u54 54) u85 85) u118 118)⟩,⟨(R u96 Z1643 96),(R u112 (R u96 Z3306 96) 112),Z5319,(R (R Z7204 u18 18) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z7274,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R (R Z1786 u33 33) u51 51),Z3385,Z5368⟩,⟨⟨(R u11 Z522 11),(R (R (R Z7664 u58 58) u85 85) u101 101),(R u11 Z522 11),(R u11 Z522 11)⟩,(R u98 Z2176 98),Z3759,(R Z5978 u83 83)⟩,⟨Z1103,(R u112 Z2428 112),Z4912,Z6574⟩,⟨Z1466,(R Z2998 u114 114),Z5028,(R (R (R (R Z6966 u54 54) u70 70) u83 83) u118 118)⟩⟩,⟨⟨⟨Z187,(R (R Z7511 u18 18) u85 85),Z187,Z187⟩,(R Z1869 u116 116),Z3500,Z5480⟩,⟨⟨(R u77 (R u69 Z646 69) 77),(R (R (R Z7726 u54 54) u89 89) u118 118),(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,(R Z2237 u75 75),Z3875,(R (R Z6054 u70 70) u85 85)⟩,⟨(R u32 Z1203 32),(R u112 Z2476 112),Z4935,(R Z6714 u70 70)⟩,⟨(R u96 Z1547 96),(R Z3103 u116 116),Z5092,(R (R (R Z7083 u18 18) u71 71) u85 85)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z7545 u18 18) u101 101),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z2026 u71 71) u101 101),Z3559,Z5665⟩,⟨(R u11 Z742 11),(R u112 Z2286 112),Z4751,(R (R Z6160 u58 58) u71 71)⟩,⟨Z1350,(R u52 (R u50 Z2639 50) 52),Z4952,(R (R Z6759 u54 54) u118 118)⟩,⟨(R u32 Z1581 32),Z3222,Z5196,(R (R (R Z7125 u58 58) u71 71) u89 89)⟩⟩,⟨⟨⟨Z474,(R (R (R Z7600 u54 54) u83 83) u118 118),Z474,Z474⟩,Z2110,Z3665,Z5776⟩,⟨(R Z957 u17 17),(R u48 Z2361 48),Z4805,(R Z6422 u83 83)⟩,⟨(R (R Z1411 u75 75) u83 83),(R Z2891 u116 116),Z4981,(R (R Z6900 u70 70) u71 71)⟩,⟨(R u96 Z1647 96),Z3319,Z5337,(R Z7213 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R Z7493 u18 18) u83 83) u101 101),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1791 u33 33) u51 51),Z3428,Z5380⟩,⟨⟨(R u11 Z534 11),(R Z7683 u85 85),(R u11 Z534 11),(R u11 Z534 11)⟩,(R u11 Z2193 11),Z3823,Z6002⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R u112 Z2432 112),Z4921,(R Z6602 u101 101)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3009,Z5044,(R (R Z6983 u70 70) u89 89)⟩⟩,⟨⟨⟨Z258,(R (R Z7518 u18 18) u89 89),Z258,Z258⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3506,Z5529⟩,⟨⟨(R u77 (R u69 Z653 69) 77),(R (R (R Z7798 u54 54) u101 101) u118 118),(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,(R u48 Z2243 48),Z3885,(R (R (R Z6082 u54 54) u70 70) u118 118)⟩,⟨(R u96 Z1236 96),(R u112 Z2482 112),Z4940,(R (R Z6720 u70 70) u89 89)⟩,⟨(R u96 Z1557 96),Z3109,Z5106,(R (R Z7091 u18 18) u71 71)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R (R (R Z7559 u18 18) u54 54) u118 118),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,(R u48 Z2041 48),Z3566,Z5679⟩,⟨(R u48 (R u32 Z787 32) 48),Z2312,Z4767,(R Z6186 u85 85)⟩,⟨(R Z1357 u89 89),(R u52 Z2645 52),Z4961,(R (R Z6795 u18 18) u89 89)⟩,⟨(R u96 Z1602 96),Z3260,Z5202,(R (R Z7148 u71 71) u101 101)⟩⟩,⟨⟨⟨Z497,(R (R Z7615 u58 58) u83 83),Z497,Z497⟩,(R (R Z2134 u73 73) u97 97),Z3677,Z5816⟩,⟨(R (R Z962 u17 17) u51 51),(R u112 Z2376 112),Z4843,(R (R Z6450 u85 85) u89 89)⟩,⟨(R u32 Z1426 32),(R u113 Z2927 113),Z4992,(R (R Z6906 u70 70) u89 89)⟩,⟨(R u96 Z1652 96),Z3325,Z5346,(R (R (R Z7233 u54 54) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z7498 u18 18) u58 58) u83 83),Z141,Z141⟩,(R (R Z1814 u67 67) u97 97),Z3451,Z5397⟩,⟨⟨(R u11 Z567 11),(R (R (R (R Z7707 u54 54) u89 89) u101 101) u118 118),(R u11 Z567 11),(R u11 Z567 11)⟩,(R u11 Z2205 11),Z3855,(R Z6020 u58 58)⟩,⟨Z1162,(R u112 Z2436 112),Z4925,Z6638⟩,⟨(R u32 Z1522 32),Z3031,Z5058,(R Z7002 u70 70)⟩⟩,⟨⟨⟨Z263,(R (R Z7531 u18 18) u101 101),Z263,Z263⟩,Z1977,Z3524,Z5559⟩,⟨⟨(R Z692 u13 13),(R (R Z7844 u54 54) u118 118),(R Z692 u13 13),(R Z692 u13 13)⟩,(R u112 Z2269 112),Z4736,(R (R Z6118 u71 71) u83 83)⟩,⟨Z1255,(R u112 Z2487 112),Z4944,(R Z6729 u70 70)⟩,⟨(R u96 Z1561 96),Z3153,Z5138,(R (R (R (R Z7102 u54 54) u71 71) u83 83) u118 118)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z7563 u18 18),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u112 Z2071 112),Z3615,Z5711⟩,⟨(R u112 (R u96 Z813 96) 112),Z2333,Z4772,Z6206⟩,⟨(R u11 Z1372 11),Z2796,Z4969,(R Z6804 u18 18)⟩,⟨(R u96 Z1607 96),(R u48 (R u32 Z3280 32) 48),Z5225,(R (R Z7167 u58 58) u71 71)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R (R (R Z7625 u54 54) u83 83) u118 118),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z2162 u34 34) u58 58),Z3703,Z5869⟩,⟨(R (R Z1040 u83 83) u116 116),(R u112 Z2387 112),Z4875,(R Z6478 u85 85)⟩,⟨(R u96 Z1445 96),Z2976,Z5010,(R (R (R Z6947 u18 18) u70 70) u85 85)⟩,⟨(R u96 Z1656 96),Z3331,Z5356,(R Z7244 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13256 ok13256)
