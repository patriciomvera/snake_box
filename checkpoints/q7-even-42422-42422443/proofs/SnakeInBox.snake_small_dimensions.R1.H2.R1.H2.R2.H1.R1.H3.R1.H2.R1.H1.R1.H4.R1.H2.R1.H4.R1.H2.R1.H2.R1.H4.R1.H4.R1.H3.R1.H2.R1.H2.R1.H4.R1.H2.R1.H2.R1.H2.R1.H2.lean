import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s35160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 1098976173398556722) (lf 57349)) (node (lf 778273) (lf 702645109048705048) (lf 778273) (lf 778273)) (node (lf 1613957) (lf 972882532000006152) (lf 1613957) (lf 1613957)) (node (lf 16040714415) (lf 945830694042075144) (lf 16040714415) (lf 16040714415))) (node (node (lf 1188963496839159812) (lf 107212585173016) (lf 8707836083671761879100) (lf 1188963496839159812)) (node (lf 11208532105) (lf 7600896313666168111132) (lf 11208532105) (lf 11208532105)) (node (lf 999912930287337614) (lf 105014366961700) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68726792364093) (lf 8117540246923703418892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88520417976457) (lf 100066497396790) (lf 8117540285406610391122) (lf 88520417976457)) (node (lf 1369155862459154448) (lf 117655797940268) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1777753) (lf 891816086688284732) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 9002983966861419020308) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107194376) (lf 684626311150501904) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1405189058262908952) (lf 117655261069376) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 8117540260117842952228) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3539321) (lf 9002893914660080746552) (lf 1204363)) (node (lf 1564823) (lf 6715398552731947221016) (lf 1564823) (lf 1564823)) (node (lf 14564253833) (lf 882782499154460684) (lf 14564253833) (lf 14564253833)) (node (lf 16846315699) (lf 7969660049559096819724) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 1008895937198424092) (lf 945863679390908484) (lf 5033271307)) (node (lf 837765199679471754) (lf 8043744272225569259548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 860288695038050342) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664395965) (lf 7231871355800711905300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 12416606373) (lf 963865983540789294) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 990899676537126980) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 8117333094534983532580) (lf 3293453) (lf 3293453))) (node (node (lf 1946378259) (lf 783705503087034384) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 8265123242996786741326) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 7969660047360073564168) (lf 942181) (lf 942181)) (node (lf 3506497) (lf 9002857875967457067046) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 8707809059874974351416) (lf 9463472261)) (node (lf 10805813401) (lf 83570400428056) (lf 10805813401) (lf 10805813401)) (node (lf 13893197963) (lf 882810540257738772) (lf 13893197963) (lf 13893197963)) (node (lf 16577880279) (lf 6789167508031340363788) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652997285959254020) (lf 4496818220) (lf 9002920943954426413126) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 95665028186156) (lf 3020201997) (lf 3020201997)) (node (lf 7852417045) (lf 882810541734133802) (lf 7852417045) (lf 7852417045)) (node (lf 115457138689183988937637950) (lf 8117396136133673811988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86321931657349) (lf 138551552344128) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443220133) (lf 927841584031465526) (lf 16443220133) (lf 16443220133)) (node (lf 1810525) (lf 111057050402890) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 7305757420083579682852) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 819734301314039824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 117655798153302) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 6936741458422261956616) (lf 6778560549) (lf 6778560549)) (node (lf 3244363) (lf 6936777505910978658346) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 89619862257680) (lf 891816085681651772) (lf 11208302727)) (node (lf 1315075282931302404) (lf 783712100156801052) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129757137682628) (lf 1099000914557960212) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980599027) (lf 7453331359479384997900) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956875) (lf 13087211564) (lf 7969939306820854759498) (lf 9731956875)) (node (lf 131403384971407) (lf 102262634922028) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 882810542673657912) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 1008926174237950042) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 1008908577555349562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 134148203995216) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 891802891542118436) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638229) (lf 927820696129224720) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 860280996443275272) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 7231970428395444469768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 1062942977796210730) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548869) (lf 3342701) (lf 7231970454783723536440) (lf 548869)) (node (lf 778263) (lf 9297861658262689251352) (lf 778263) (lf 778263)) (node (lf 12027664488512300269574) (lf 1004423672310235144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242064) (lf 1098953083654373384) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10268778631) (lf 107212853051420) (lf 9003074060844199149628) (lf 10268778631)) (node (lf 1515685) (lf 837755300651417628) (lf 1515685) (lf 1515685)) (node (lf 62128917192783) (lf 1004418176631062564) (lf 62128917192783) (lf 62128917192783)) (node (lf 114852565098911132447113276) (lf 6789140490831622602772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87970662170764) (lf 981891933365026870) (lf 9003074072938827055186) (lf 87970662170764)) (node (lf 12550856883) (lf 1135026961187029036) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 1004421476776607804) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 6936723459416915230756) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394325) (lf 7600743184681767469072) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416639129) (lf 1135026961187029056) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095537184) (lf 7231754255613330292744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326265) (lf 9003001990056021557284) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597587) (lf 3391869) (lf 9002902921859335503928) (lf 1597587)) (node (lf 8191210140627507527822) (lf 783709905562746904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613961) (lf 945832893937762316) (lf 1613961) (lf 1613961)) (node (lf 8121131123) (lf 6789140486433576091660) (lf 8121131123) (lf 8121131123))) (node (node (lf 10403029131) (lf 1134996726765027356) (lf 1098986069003206724) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 9298140883638609985564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 891817740720455718) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445872513900345000124) (lf 6936741465019331723284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161436819) (lf 1135014320964337722) (lf 14161436819) (lf 14161436819)) (node (lf 12685041813) (lf 95665565204526) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694859) (lf 1098986069003329604) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375385) (lf 801730898994544676) (lf 3375385) (lf 3375385))) (node (node (lf 6107127827) (lf 927820693310373904) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 1008919573745631310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 6789140484234552836104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 7969876236634862157862) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 878297594512916496) (lf 9002983986652628320312) (lf 13221601413)) (node (lf 15100813465) (lf 8043708241229526974488) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768011) (lf 1004411578487455764) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926621122617) (lf 7231925394598193938444) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537246859) (lf 117660831105068) (lf 1062958370958999622) (lf 10537246859)) (node (lf 7315234829) (lf 100059853537324) (lf 7315234829) (lf 7315234829)) (node (lf 7852466245) (lf 1004418177033715754) (lf 7852466245) (lf 7852466245)) (node (lf 2105567) (lf 7305757411287486660628) (lf 2105567) (lf 2105567))) (node (node (lf 702645114753925252) (lf 1008919579315667022) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1098981675520901284) (lf 100063074844726) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8389369947) (lf 990902975072010314) (lf 8389369947) (lf 8389369947)) (node (lf 3178789) (lf 7969840206738331500580) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569877) (lf 837748703044780048) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 123153356292192) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315742763) (lf 801715505831755784) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 7969822195638356869162) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 89620398571544) (lf 909830484191166524) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 927827290380140572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129757137633420) (lf 1004400584444756004) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846315739) (lf 8707709956493916209164) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222795) (lf 95668450885678) (lf 9002983996548232970314) (lf 11745222795)) (node (lf 1071961176664227982) (lf 119852807749676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 105015709139000) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658067521) (lf 9002902902068126203924) (lf 8658067521) (lf 8658067521))) (node (node (lf 7896026202252887867526) (lf 119859854639194) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 8043744288718243676218) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 1004423677276291154) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178801) (lf 7969903257133114802212) (lf 3178801) (lf 3178801))) (node (node (lf 121506572181645) (lf 963849493148254224) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 882810539452432392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314407980) (lf 7748479262460251439112) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539291) (lf 7231952437086679138354) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 8707709980683172020280) (lf 1106053)) (node (lf 1319055) (lf 83567179038744) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 1098953083654496264) (lf 13893165191) (lf 13893165191)) (node (lf 7718199347) (lf 8707836055084459556872) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778629) (lf 837759151358033948) (lf 8117459212916736180292) (lf 10268778629)) (node (lf 1400875) (lf 1008892084880932892) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756686) (lf 1004423674189283364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139105067049149) (lf 7748371182666264117268) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1812111379) (lf 107214598504502) (lf 1812111379) (lf 1812111379)) (node (lf 16308986035) (lf 8053981228) (lf 16308986035) (lf 16308986035)) (node (lf 6510288921) (lf 1004413780731969604) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 6789167521225479897124) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 702640709660016656) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624059232307) (lf 8053981248) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890961569) (lf 8707493781512778776584) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506491) (lf 9002812839971183280166) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 9002920936257845018680) (lf 2483101701)) (node (lf 4362346525) (lf 8264961083723387158552) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 1004423672578670604) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980549875) (lf 7453223273088327909388) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624270987) (lf 100059182366755) (lf 9002956971651933814852) (lf 13624270987)) (node (lf 7315234859) (lf 1134992876326813724) (lf 7315234859) (lf 7315234859)) (node (lf 5973368901) (lf 972882534013272102) (lf 5973368901) (lf 5973368901)) (node (lf 1056891) (lf 9002812830075578630164) (lf 1056891) (lf 1056891))) (node (node (lf 1677893651) (lf 119859854393408) (lf 1677893651) (lf 1677893651)) (node (lf 16443138197) (lf 963865985822670894) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 1004418178912763974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 7305739405685070168100) (lf 3522841) (lf 3522841))) (node (node (lf 10537361547) (lf 79172353753104) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 1135020364117442638) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 7453223270889304653832) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 972868784883367974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 89619861864464) (lf 7305793462074738245692) (lf 7231862348606289805445)) (node (lf 319523) (lf 8043744270026546003992) (lf 319523) (lf 319523)) (node (lf 13624713357) (lf 122605479264276) (lf 13624713357) (lf 13624713357)) (node (lf 113643749955258445950812216) (lf 7231952416195958210572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537246853) (lf 123158389325868) (lf 9002956972751445442630) (lf 10537246853)) (node (lf 59927477723149) (lf 1008906378532012076) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241689621) (lf 860288695843356722) (lf 6241689621) (lf 6241689621)) (node (lf 2056415) (lf 8117414150532183326740) (lf 2056415) (lf 2056415))) (node (node (lf 5838659603) (lf 1135020368882270286) (lf 5838659603) (lf 5838659603)) (node (lf 1098981675520786580) (lf 8043744286519220420662) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510321693) (lf 115455096930384) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280084) (lf 1008885487811166224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 860264503768612872) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 7305739390291907379208) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 7305757423382114566186) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 89620398735384) (lf 945859281344397372) (lf 1122313)) (node (lf 10847144907794593103878) (lf 85769960390684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028331806791) (lf 846766896274964516) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846119099) (lf 909804095912099852) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892968591) (lf 981891932828155950) (lf 1062964968028782672) (lf 13892968591)) (node (lf 7583686701) (lf 138546787123244) (lf 7583686701) (lf 7583686701)) (node (lf 119311441649815) (lf 1004421476508172344) (lf 119311441649815) (lf 119311441649815)) (node (lf 8657969249) (lf 972858889278717972) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759285257) (lf 123156242038880) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1135009369001230394) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1099000918718709842) (lf 794719) (lf 794719)) (node (lf 3195187) (lf 972867685371740196) (lf 3195187) (lf 3195187))) (node (node (lf 8117288054694580748428) (lf 1008885488885170192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 909832137216704520) (lf 614467) (lf 614467)) (node (lf 16913375466) (lf 7453367386077380771848) (lf 16913375466) (lf 16913375466)) (node (lf 3408225) (lf 9002857882564526833714) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7748515317645549535288) (lf 1597573)) (node (lf 1269903) (lf 1008889885857513496) (lf 1269903) (lf 1269903)) (node (lf 14564253893) (lf 860278797688422412) (lf 14564253893) (lf 14564253893)) (node (lf 16443662515) (lf 6789068428839538032652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187977) (lf 927848736091652124) (lf 7748542345840383574084) (lf 1187977)) (node (lf 102816082649227) (lf 7896134290838605381660) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1098968476817285156) (lf 1728595) (lf 1728595)) (node (lf 141304224653501) (lf 9002749779680795328532) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 927848738104918074) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 8264961095818015064110) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709622509721) (lf 945863680263340100) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 7453250307880231714852) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 8043483056850111528976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178124558541550665754) (lf 8265105228598277226574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 6936642379230459625480) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 8707691956389057855526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 1062950674377605176) (lf 4630618117)) (node (lf 6509830169) (lf 927825091357048856) (lf 6509830169) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 1004392886789505044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 8707601870102859120652) (lf 8121147495) (lf 8121147495))) (node (node (lf 7453250302387237781643) (lf 102265520603180) (lf 9003002007648207601732) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 927837185984806956) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852499027) (lf 1062954526560845862) (lf 7852499027) (lf 7852499027)) (node (lf 1007727) (lf 7453313349478921994260) (lf 1007727) (lf 1007727))) (node (node (lf 10182728842672787832836) (lf 13087146048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416491669) (lf 1008901982096457774) (lf 12416491669) (lf 12416491669)) (node (lf 8191345281055680184474) (lf 1004423676470984774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440925) (lf 8117396144929766834212) (lf 3440925) (lf 3440925))) (node (node (lf 14698111123) (lf 7895990169053459496976) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 9298140915524447191126) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 6272640657369000624136) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 9002956955159259398182) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 963877532305375248) (lf 7969876248729490063420) (lf 4764803079)) (node (lf 1368227) (lf 8265123213309972791320) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 972858889748545556) (lf 15906611397) (lf 15906611397)) (node (lf 2056315) (lf 8707691942095406694412) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 13087146028) (lf 945866977925791818) (lf 5301739535)) (node (lf 61026049810471) (lf 102258876825644) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200349672228290580) (lf 97862910869554) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2023615) (lf 7453367392674450538516) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 117658683834454) (lf 10268893319) (lf 10268893319)) (node (lf 30239992635415) (lf 1008906380142968886) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 122610042732624) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7969876235535350530084) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 7896134284241535614992) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 1004384089891045384) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 7969822176946659196936) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 8117414162626811232298) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 963877532842246168) (lf 1098981670956695612) (lf 9739988966106397196292)) (node (lf 12282290311) (lf 819740898383806492) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 891802892548751396) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727732019261) (lf 1062926485121794060) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 44531361882121) (lf 107214061633582) (lf 1098997064119550032) (lf 44531361882121)) (node (lf 4362444817) (lf 113257214492716) (lf 4362444817) (lf 4362444817)) (node (lf 8191327264458147414166) (lf 1098983324787834936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249042656) (lf 8117513229723985657876) (lf 17249042656) (lf 17249042656))) (node (node (lf 84628054144109948558278664) (lf 13087211632) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023607) (lf 113257214492736) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 1098997069152944216) (lf 1843423) (lf 1843423)) (node (lf 3326259) (lf 7969939285930133831716) (lf 3326259) (lf 3326259))) (node (node (lf 8117414157133615890572) (lf 1134986279256981520) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 122604673957896) (lf 1663171) (lf 1663171)) (node (lf 7449927727) (lf 8117450172732132589576) (lf 7449927727) (lf 7449927727)) (node (lf 3514795) (lf 9002902918560800620594) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 8707836078174203740210) (lf 90117)) (node (lf 221207) (lf 8264843990133075312664) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 972852292678778888) (lf 1630279) (lf 1630279)) (node (lf 131407344681134) (lf 972852292208951304) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 84122371432583) (lf 107212585238552) (lf 9002983988851651575868) (lf 84122371432583)) (node (lf 1368229) (lf 8043618171436002656284) (lf 1368229) (lf 1368229)) (node (lf 1071978770998050958) (lf 90166329475108) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 114852675792889672658419804) (lf 8707836057283482812428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 720655664502898824) (lf 107214598045750) (lf 8707836095766389784658) (lf 720655664502898824)) (node (lf 1466419) (lf 1008926169741606956) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 103360469008444) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 9003001981259928535060) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 6420151563962208682000) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405189058732695576) (lf 117655797940288) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 53332555800657) (lf 6051162634893771505672) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178809) (lf 8707836070477622345764) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3187075) (lf 891813886658396216) (lf 1335435)) (node (lf 1826967) (lf 783709902341521432) (lf 1826967) (lf 1826967)) (node (lf 1630345) (lf 1004410478438940684) (lf 1630345) (lf 1630345)) (node (lf 16309182643) (lf 8707529812508821061644) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 1008913529384468508) (lf 972885277557784644) (lf 5033385995)) (node (lf 1053944579064422562) (lf 8265105201110486532124) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 860290894061338662) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104127525053) (lf 7748380189865518874644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161207443) (lf 102265521045562) (lf 14161207443) (lf 14161207443)) (node (lf 12416606357) (lf 981880382318706734) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278219) (lf 1004423676336767044) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326221) (lf 8707628904894762926116) (lf 3326221) (lf 3326221))) (node (node (lf 1946378251) (lf 819734300642869264) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393259) (lf 981897975981359182) (lf 138001394393259) (lf 138001394393259)) (node (lf 827459) (lf 8707529810309797806088) (lf 827459) (lf 827459)) (node (lf 3522881) (lf 7305793449980110340134) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 9002956965054864048184) (lf 10000343173)) (node (lf 10805813393) (lf 83570937298968) (lf 10805813393) (lf 10805813393)) (node (lf 15772377291) (lf 882786897200971796) (lf 15772377291) (lf 15772377291)) (node (lf 16577880247) (lf 6936741460621285212172) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997286160605188) (lf 13086752812) (lf 945864778902536262) (lf 9887652997286160605188)) (node (lf 7315234853) (lf 95665565057068) (lf 7315234853) (lf 7315234853)) (node (lf 6241853509) (lf 1004410480452206634) (lf 6241853509) (lf 6241853509)) (node (lf 2105595) (lf 8707691946493453205524) (lf 2105595) (lf 2105595))) (node (node (lf 10537345173) (lf 963883583041880142) (lf 10537345173) (lf 10537345173)) (node (lf 16443220117) (lf 963870381587300406) (lf 16443220117) (lf 16443220117)) (node (lf 6510321755) (lf 1004418179181199434) (lf 6510321755) (lf 6510321755)) (node (lf 3440927) (lf 7453331372673524531236) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 819734304535265296) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1008926170815397978) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 8117333079141820743688) (lf 6912794663) (lf 6912794663)) (node (lf 3293515) (lf 9002812842170206535722) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 107212048302096) (lf 8117459208518689669180) (lf 13355786375)) (node (lf 1315106069726666786) (lf 819740897712635932) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 120959836651660) (lf 860278799299035172) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980599019) (lf 846753701128798220) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956871) (lf 138549404860460) (lf 8117513259410799607882) (lf 9731956871)) (node (lf 855780147877691534) (lf 1135009369000722476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 1004410481391730744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8658067577) (lf 8707745989688981749780) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 102262098100282) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766813) (lf 134155384815696) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244331) (lf 7969885242734605287460) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682645) (lf 9298086833846011674640) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 860285394489851912) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 7305757404690416893960) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 8117540263416377835562) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 846777890384609336) (lf 90119)) (node (lf 86441664369572614215221262) (lf 783709901133545496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 1062954524547579912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990771) (lf 7969939270536971042824) (lf 1990771) (lf 1990771))) (node (node (lf 10268778631) (lf 878297595318222876) (lf 891820483728162884) (lf 10268778631)) (node (lf 1351817) (lf 9297996768450533867548) (lf 1351817) (lf 1351817)) (node (lf 53331750412305) (lf 972882533879054372) (lf 53331750412305) (lf 53331750412305)) (node (lf 114852675792886373586534460) (lf 6936714443421567451156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87970662170760) (lf 1008913531129298998) (lf 8707854113463434182744) (lf 87970662170760)) (node (lf 12282388627) (lf 123152819290156) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 1062954528037240892) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326211) (lf 747687703466000420) (lf 3326211) (lf 3326211))) (node (node (lf 101715094446217) (lf 8264825971336519286800) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515673) (lf 123152819290176) (lf 1515673) (lf 1515673)) (node (lf 106390194929471084095471648) (lf 630578719991365640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359035) (lf 9003074047650059616292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 909828285167910968) (lf 7158066364012550996100)) (node (lf 1318945) (lf 783709906099617816) (lf 1318945) (lf 1318945)) (node (lf 1777801) (lf 1004418175020449804) (lf 1777801) (lf 1777801)) (node (lf 8389599349) (lf 6936714439023520940044) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 7969939303522319876164) (lf 11476770955)) (node (lf 3020251173) (lf 1008892085954936860) (lf 3020251173) (lf 3020251173)) (node (lf 1089990970752647314) (lf 909832139229970470) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445872513899808129212) (lf 7231889370199221420052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7748434236364146507923) (lf 113262784528448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443220147) (lf 1135002771931004974) (lf 16443220147) (lf 16443220147)) (node (lf 50033349713947) (lf 1099000917779185732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 9002812838871671652388) (lf 3408153) (lf 3408153))) (node (node (lf 6107389979) (lf 963849490866208784) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 1008919574282502222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 6936714436824497684488) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 8707745999584586399782) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 878301992559493136) (lf 8707854095871248138296) (lf 11074183301)) (node (lf 15100813457) (lf 8265069170114444247064) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 1004413777510744084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528305946681) (lf 801717704855011340) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86321394720901) (lf 119857706909740) (lf 1098987168514834502) (lf 86321394720901)) (node (lf 33538124849165) (lf 927841584031383596) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973254165) (lf 972882534281707562) (lf 5973254165) (lf 5973254165)) (node (lf 2105535) (lf 7453331363877431509012) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 113260637323342) (lf 1237015) (lf 1237015)) (node (lf 1098981675520901268) (lf 1135007169977516086) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241869853) (lf 1004423676739420234) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 8117414159328276348964) (lf 3195173) (lf 3195173))) (node (node (lf 51131384569869) (lf 927820693310537744) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900736126696652828) (lf 1135030259722092640) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 8255266891) (lf 9002812823478508863496) (lf 8255266891) (lf 8255266891)) (node (lf 3457359) (lf 8707691958588081111082) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 107212584615960) (lf 8117477222917199183932) (lf 13355901063)) (node (lf 1351813) (lf 981870486713892892) (lf 1351813) (lf 1351813)) (node (lf 1695823) (lf 860288694903832612) (lf 1695823) (lf 1695823)) (node (lf 16846315707) (lf 882782498147827724) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706443) (lf 107214061174830) (lf 9003002010946742485066) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 123151745286188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 122607895183416) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658034801) (lf 7748542319452104507412) (lf 8658034801) (lf 8658034801))) (node (node (lf 1253401) (lf 1135026965952036954) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 8265105217603160948794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 1062972121699680338) (lf 16980353181) (lf 16980353181)) (node (lf 3244337) (lf 8707773020082839044132) (lf 3244337) (lf 3244337))) (node (node (lf 121508719730837) (lf 8265123208911926280208) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 882780300131205128) (lf 1597507) (lf 1597507)) (node (lf 13429788191944845590572) (lf 7969840191345168711688) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277149) (lf 9002839868166017318962) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 9002857885863061717048) (lf 1138821)) (node (lf 1564833) (lf 927825091356885016) (lf 1564833) (lf 1564833)) (node (lf 14430036103) (lf 1099000913752653832) (lf 14430036103) (lf 14430036103)) (node (lf 16577896691) (lf 9002983960264349253640) (lf 16577896691) (lf 16577896691))) (node (node (lf 1122437) (lf 878304192388087836) (lf 8707755023276515573828) (lf 1122437)) (node (lf 32438747504683) (lf 85769423683612) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513262256791076880) (lf 1062954526426628132) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141304224719085) (lf 7969732111551181389844) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422724115) (lf 1135014320695902262) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 138546787516460) (lf 16308920467) (lf 16308920467)) (node (lf 8120901657) (lf 107764957970500) (lf 8120901657) (lf 8120901657)) (node (lf 3227913) (lf 6936741473815424745508) (lf 3227913) (lf 3227913))) (node (node (lf 6789122479188201341064) (lf 6715317483540607893520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 32439015923739) (lf 138546787516480) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942040) (lf 6051198663690790535176) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 6936804525309719674918) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 945857082321141816) (lf 4630585349)) (node (lf 6509830173) (lf 819738702581776408) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 1098983321835044876) (lf 50033081278475) (lf 50033081278475)) (node (lf 16913441010) (lf 738667310071709708) (lf 16913441010) (lf 16913441010))) (node (node (lf 11476885643) (lf 100066497314860) (lf 8117540277710028996676) (lf 11476885643)) (node (lf 33538124898341) (lf 819750793317302316) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852466259) (lf 1004421475300212774) (lf 7852466259) (lf 7852466259)) (node (lf 1056887) (lf 6936804515414115024916) (lf 1056887) (lf 1056887))) (node (node (lf 1946329107) (lf 123156241842240) (lf 1946329107) (lf 1946329107)) (node (lf 12685090981) (lf 8265123225404600696878) (lf 12685090981) (lf 12685090981)) (node (lf 121510733439179) (lf 972886377539240006) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244315) (lf 828752496758816804) (lf 3244315) (lf 3244315))) (node (node (lf 12550643867) (lf 79172890624016) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026797) (lf 1135020364117508174) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 738665111048454152) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 990883183661285414) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 107212047908880) (lf 7453367414664683094076) (lf 1105927)) (node (lf 352291) (lf 8265105198911463276568) (lf 352291) (lf 352291)) (node (lf 15906611403) (lf 945837291984273428) (lf 15906611403) (lf 15906611403)) (node (lf 13872496543863466033208) (lf 7305739392490930634764) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 702640716170477700) (lf 7516553251) (lf 8117540278809540624454) (lf 702640716170477700)) (node (lf 1433647) (lf 100063074762796) (lf 1433647) (lf 1433647)) (node (lf 7852498965) (lf 882810542271004722) (lf 7852498965) (lf 7852498965)) (node (lf 2056383) (lf 8707709960891962720276) (lf 2056383) (lf 2056383))) (node (node (lf 5838659591) (lf 981902379597906006) (lf 5838659591) (lf 5838659591)) (node (lf 1499191) (lf 963870383332311094) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 122609640030288) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326245) (lf 7453367401470543560740) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280076) (lf 79172353916944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 1004379691844468744) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 7453313342881852227592) (lf 15906726091) (lf 15906726091)) (node (lf 3342673) (lf 7453331375972059414570) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13745036271623) (lf 107212584779800) (lf 972880879511273532) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 1134992876326191132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 882810541331480612) (lf 61028197556295) (lf 61028197556295)) (node (lf 2072701) (lf 7748542315054057996300) (lf 2072701) (lf 2072701))) (node (node (lf 7600842263877932630150) (lf 1008913530592428078) (lf 1098993765584617552) (lf 7600842263877932630150)) (node (lf 4362461201) (lf 963883575726948396) (lf 4362461201) (lf 4362461201)) (node (lf 135804116164807) (lf 990896933730746424) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657969217) (lf 990873288056635412) (lf 8657969217) (lf 8657969217))) (node (node (lf 48929945329673) (lf 123158389522528) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 963883575726948416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 990910671653404760) (lf 778331) (lf 778331)) (node (lf 3227955) (lf 990882084149657636) (lf 3227955) (lf 3227955))) (node (node (lf 8117414157133615939732) (lf 1008885489422041104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 1004413776705437704) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 882803388868755506) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 7969876246530466807864) (lf 1138823)) (node (lf 1564827) (lf 83570400264216) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 860280996711710732) (lf 1630405) (lf 1630405)) (node (lf 16577880275) (lf 6936642381429482881036) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253513) (lf 963877533110681628) (lf 7969903274725300846660) (lf 1253513)) (node (lf 129205167055019) (lf 8043708243428550230044) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 1099000915631702052) (lf 6107619411) (lf 6107619411)) (node (lf 141304224522429) (lf 6272640663966070390804) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403094675) (lf 963877535123947578) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 819750797209681966) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384921) (lf 1004418178778546244) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 765702101975515172) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161576584) (lf 8264843985735028801552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550600218) (lf 963883577471844430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564909216) (lf 7231790284410349322248) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375425) (lf 7231970444888118886438) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 1098979471933440056) (lf 2483200005)) (node (lf 4362346513) (lf 963853888912883736) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 860278798225293332) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147479) (lf 9002749775282748817420) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 107214866432044) (lf 9003074065242245660740) (lf 1155085)) (node (lf 59927477723179) (lf 963865983540641836) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241804309) (lf 1098983323579875366) (lf 6241804309) (lf 6241804309)) (node (lf 1007711) (lf 828743700665794580) (lf 1007711) (lf 1007711))) (node (node (lf 86321931657363) (lf 10939727936) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443187365) (lf 95665565597742) (lf 16443187365) (lf 16443187365)) (node (lf 9224371956933029675162) (lf 1098987168514752575) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 8707691955289546227748) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 8264925050528321617936) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 1008923971792142422) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 6936723444023752441864) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 8117540261217354580006) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 8117450201319434911804) (lf 4765048839)) (node (lf 1400995) (lf 1008889886931681304) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 1004421474092253204) (lf 14832672909) (lf 14832672909)) (node (lf 8389615707) (lf 9002839847275296391180) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 8053424163) (lf 972888576092667978) (lf 5301723147)) (node (lf 91277957943849737030778894) (lf 927843783054671916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262711205908) (lf 1004421476105519154) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1958111) (lf 882786896194338836) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 117660831318102) (lf 12282175639) (lf 12282175639)) (node (lf 65424633258023) (lf 100063612108854) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 120952655151184) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260711) (lf 8117450188125295378468) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230805) (lf 8043708236831480463376) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 860277697908342792) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 8117396129536604045320) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 8707709972986590625834) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 981891931351760920) (lf 8707809062073997606972) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 819740901605031964) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1004411579561197604) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329366109) (lf 1098955282677628940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5435957261) (lf 1135014320159031342) (lf 1062970465587003472) (lf 5435957261)) (node (lf 7583834157) (lf 113257751363628) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061571222) (lf 1099000916973879352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210772) (lf 138551552344176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 113257751363648) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 1099000919121363032) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 8117513238520078680100) (lf 3359031) (lf 3359031))) (node (node (lf 270363) (lf 702645107706527768) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 945860934235734024) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 8707745983091911983112) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 9002920932959310135346) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 9003001997752602951730) (lf 155653)) (node (lf 778267) (lf 702645112269930520) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 1004421473286946824) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211053) (lf 990866690986868744) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731907719) (lf 1135014318682636312) (lf 8707854098070271393852) (lf 9731907719)) (node (lf 1515687) (lf 8264979100320919928860) (lf 1515687) (lf 1515687)) (node (lf 1071978770998018190) (lf 122606553006116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 114852675792889672658288700) (lf 9003074034455920082956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720655664502898824) (lf 927848737836482614) (lf 9002984000946279481426) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 119854284357676) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120901719) (lf 122608163618876) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 9003074038853966594068) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507029) (lf 6715299469142098378768) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515703) (lf 1008926169741606976) (lf 1515703) (lf 1515703)) (node (lf 106390194929471084095537232) (lf 6789032397843495747592) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3277113) (lf 9002983975657512042532) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3219847) (lf 7969885253729721565240) (lf 1597579)) (node (lf 1564815) (lf 7895990173451506008088) (lf 1564815) (lf 1564815)) (node (lf 1777861) (lf 891789698409218060) (lf 1777861) (lf 1777861)) (node (lf 9224480056519836713138) (lf 6125057699778824273932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 107212853608476) (lf 990899676335702084) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8265123215508996046876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 882810541465698342) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445872513900345131228) (lf 9002758786880050085908) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013756563) (lf 107214866874426) (lf 12013756563) (lf 12013756563)) (node (lf 16443187379) (lf 1008901980485582894) (lf 16443187379) (lf 16443187379)) (node (lf 67626206978123) (lf 1062972120760156228) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293461) (lf 9002776810074652622884) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 837748699420786704) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 981897976518230094) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 9002677715489687502856) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 882796791798988838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 89619861700624) (lf 8117540271112959230008) (lf 10000375941)) (node (lf 15100813469) (lf 1134990677303099416) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 1004410478975811604) (lf 14698504331) (lf 14698504331)) (node (lf 16577650871) (lf 765688907835981836) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 113262784528428) (lf 972886377069412422) (lf 86321394720907)) (node (lf 4094009357) (lf 1135002771930857516) (lf 4094009357) (lf 4094009357)) (node (lf 7852499033) (lf 891806191083634730) (lf 7852499033) (lf 7852499033)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 10268876933) (lf 981897981551394894) (lf 10268876933) (lf 10268876933)) (node (lf 16443023509) (lf 981884780365217846) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057755) (lf 972888576562495562) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490079) (lf 846766895268331556) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 819734305072136208) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 1008926171352268890) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925227) (lf 6789203534629336137736) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 6936804527508742930474) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 1135014318145765392) (lf 8707755018878469062716) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 837755296490553372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129755929673868) (lf 860280998322323492) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980599003) (lf 7969840193544191967244) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745239183) (lf 138551552344108) (lf 9002956974950468698186) (lf 11745239183)) (node (lf 1071961176664260774) (lf 113254932676652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 1004411580903374904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067569) (lf 9002893894868871446548) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 119857707090010) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669491) (lf 102262634971194) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 972892974609006674) (lf 16980386013) (lf 16980386013)) (node (lf 3309867) (lf 8707755005684329529380) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 8265105194513416765456) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 860288693024784392) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 7453331357280361742344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391835) (lf 8707836073776157229098) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 7969840217733447778360) (lf 155659)) (node (lf 1319067) (lf 819738698689380376) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 1062972116733624328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679219) (lf 8117513223126915891208) (lf 7852679219) (lf 7852679219))) (node (node (lf 1122439) (lf 819744752848519196) (lf 7748524331441874059332) (lf 1122439)) (node (lf 1515657) (lf 927827290380304412) (lf 1515657) (lf 1515657)) (node (lf 62127843434513) (lf 1004421475165995044) (lf 62127843434513) (lf 62127843434513)) (node (lf 139105067245805) (lf 7231862348601457147924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87970662154376) (lf 100066497790006) (lf 9003002018643323879512) (lf 87970662154376)) (node (lf 16308953267) (lf 123153356161068) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882073) (lf 891820484734795844) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 684626315713904656) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 123153356161088) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 7969624018563054534664) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391803) (lf 6789167522324991524902) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3441021) (lf 7969903268128231079992) (lf 872488965)) (node (lf 2214830105) (lf 819738699360550936) (lf 2214830105) (lf 2214830105)) (node (lf 118760544960648) (lf 972854491702034444) (lf 118760544960648) (lf 118760544960648)) (node (lf 8121131109) (lf 7231862344203410636812) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624254603) (lf 95668450738220) (lf 8117513256112264724548) (lf 13624254603)) (node (lf 4094009387) (lf 9298167905236374257692) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 105014501179430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9335178535360133824700) (lf 9002776801278559600660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1220629) (lf 117660831105088) (lf 1220629) (lf 1220629)) (node (lf 12013838485) (lf 8265105211006091182126) (lf 12013838485) (lf 12013838485)) (node (lf 67626072629275) (lf 909835982755938374) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424537) (lf 6936804524210208047140) (lf 3424537) (lf 3424537))) (node (node (lf 85232590957988797898440714) (lf 981863889644126224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150619963546) (lf 9298167932724164952142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 7231862342004387381256) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 9002893904764476096550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 9003002001051137835064) (lf 13221666949)) (node (lf 1008894837687255184) (lf 927825093638864920) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14832722117) (lf 105013293219860) (lf 14832722117) (lf 14832722117)) (node (lf 13872528070710259515480) (lf 9002812825677532119052) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9731940485) (lf 119859854393388) (lf 7969939304621831503942) (lf 9731940485)) (node (lf 59927477723173) (lf 963870381587218476) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852466197) (lf 1004423674591936554) (lf 7852466197) (lf 7852466197)) (node (lf 2056439) (lf 846758099175309332) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 113262784806990) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476094877844) (lf 7896134305132256542774) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 68725718605853) (lf 1098989367538040895) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227941) (lf 8707709969688055742500) (lf 3227941) (lf 3227941))) (node (node (lf 85835946946058649289785356) (lf 963849490866372624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 105014501302310) (lf 12685107357) (lf 12685107357)) (node (lf 7181262891) (lf 6936804508817045258248) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 9002839863767970807850) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 878301993096364056) (lf 8707773033276978577468) (lf 13356032135)) (node (lf 1368103) (lf 1008892084880769052) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1004403882979688484) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250203) (lf 9002893890470824935436) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222791) (lf 927848737299611694) (lf 972892974139195472) (lf 11745222791)) (node (lf 4362461229) (lf 7516717100) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748119) (lf 1004418177973239864) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658034785) (lf 9002920916466635718676) (lf 8658034785) (lf 8658034785))) (node (node (lf 31337759301641) (lf 123156241973344) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 8265123232001670463546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 1098993765584617535) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326257) (lf 9002920925262728740900) (lf 3326257) (lf 3326257))) (node (node (lf 121508719730829) (lf 981863891120898064) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 1004410478170505224) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 8117414143935113560072) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3318163) (lf 8117414167024857743410) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7305793459875714990136) (lf 1204357)) (node (lf 1826977) (lf 963853888912719896) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 1004384090159480844) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846332147) (lf 9003001974662858768392) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268844169) (lf 89620667170844) (lf 9002902928456405270596) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 85769960554524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884099088) (lf 1062972118612672548) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 141304224719069) (lf 8117306064141126238228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570207763) (lf 102265520652346) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 138546787581996) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769369) (lf 107758515519556) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 7231889378995314442276) (lf 3260681) (lf 3260681))) (node (node (lf 7969714099905612644488) (lf 702640711002193936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 67623924949035) (lf 138546787582016) (lf 67623924949035) (lf 67623924949035)) (node (lf 1013431976714764448) (lf 6272559592575707807752) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178813) (lf 828753596270444582) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 972878680488017976) (lf 1409392645)) (node (lf 2214797329) (lf 837753097870065688) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 1099000914021089292) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 100060054863916) (lf 8707836088069808390212) (lf 13624369291)) (node (lf 24741897609229) (lf 837765192095219756) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973368853) (lf 990896932522786854) (lf 5973368853) (lf 5973368853)) (node (lf 1056863) (lf 7231952420594004721684) (lf 1056863) (lf 1056863))) (node (node (lf 1946361877) (lf 123158389325888) (lf 1946361877) (lf 1946361877)) (node (lf 12685090965) (lf 981880383795314734) (lf 12685090965) (lf 12685090965)) (node (lf 121510733439131) (lf 1004421477447696454) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375389) (lf 7748461263454904713252) (lf 3375389) (lf 3375389))) (node (node (lf 14698127515) (lf 1134986279256424464) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 8265123247394833252438) (lf 35738222026781) (lf 35738222026781)) (node (lf 133056612024482) (lf 7969732104954111623176) (lf 133056612024482) (lf 133056612024482)) (node (lf 3227975) (lf 1098969576328790054) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 927831143100301328) (lf 882808886426894396) (lf 1006706695)) (node (lf 417827) (lf 963853890657894424) (lf 417827) (lf 417827)) (node (lf 14832722061) (lf 1004418175557320724) (lf 14832722061) (lf 14832722061)) (node (lf 13872528070710259286072) (lf 828739302619283468) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1171471) (lf 10939662380) (lf 9002983994349209714758) (lf 1171471)) (node (lf 3154468903) (lf 100063611633708) (lf 3154468903) (lf 3154468903)) (node (lf 7852302357) (lf 1004410480989077554) (lf 7852302357) (lf 7852302357)) (node (lf 2023663) (lf 9002857866071852417044) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 1008923975214694486) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 8265123229802647207990) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 118760074313808) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 882795692287361060) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 79172890787856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198940) (lf 860268901815189512) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906726059) (lf 828737103596027912) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 846770193803214890) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271621) (lf 927848735823216664) (lf 990895278289190972) (lf 13745036271621)) (node (lf 12282355879) (lf 783712101364776988) (lf 12282355879) (lf 12282355879)) (node (lf 100949364644900102929465358) (lf 1004410480049553444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727732084845) (lf 972854491232206860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1187857) (lf 95668451278894) (lf 990910671452045392) (lf 1187857)) (node (lf 7583834159) (lf 981897974504865836) (lf 7583834159) (lf 7583834159)) (node (lf 118211661586583) (lf 1062954527768805432) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 1098959680724140052) (lf 8657838145) (lf 8657838145))) (node (node (lf 48932092846101) (lf 1135030262339436640) (lf 48932092846101) (lf 48932092846101)) (node (lf 1515577) (lf 981897974504865856) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1004423677678944344) (lf 778327) (lf 778327)) (node (lf 3277107) (lf 1062939679261327396) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615939724) (lf 9298167898639304491024) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 105012487913480) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 7748515291257270468616) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 9002893911361545863218) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 8117450199120411656248) (lf 1204359)) (node (lf 1826971) (lf 83570937135128) (lf 1826971) (lf 1826971)) (node (lf 13356277897) (lf 860288693293219852) (lf 13356277897) (lf 13356277897)) (node (lf 16577880243) (lf 7231790286609372577804) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 981874339434151964) (lf 8117477227315245695044) (lf 1138699)) (node (lf 129204361715851) (lf 8265069172313467502620) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 860280998456541222) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664527069) (lf 6789149498030877360148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013707411) (lf 981886984287633466) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 837765192497971246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272217) (lf 972885278027612228) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 7748398213060121411620) (lf 3195149) (lf 3195149))) (node (node (lf 7969822190145161560200) (lf 702640714223419408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399648939) (lf 963883578008715342) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 666607517010395144) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 8117414160427787976742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 7969939296925250109496) (lf 4630683653)) (node (lf 6509830161) (lf 981868287690801176) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 860288693830090772) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 6936723446222775697420) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 4295327779) (lf 909835981749305414) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 981880382318559276) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852417093) (lf 1098969576328912934) (lf 7852417093) (lf 7852417093)) (node (lf 974959) (lf 7748461254658811691028) (lf 974959) (lf 974959))) (node (node (lf 10268876947) (lf 13087211584) (lf 10268876947) (lf 10268876947)) (node (lf 16443187349) (lf 1135002771931398190) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029609626) (lf 1098987168514957382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 9002839860469435924516) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 783705507516235792) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 1008923972329013334) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 747672310303211528) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 8707836071577133973542) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 8707746011679214305340) (lf 9597689991)) (node (lf 1466531) (lf 1008889887468552216) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 1004423673115541524) (lf 15906414733) (lf 15906414733)) (node (lf 8389615675) (lf 7231970430594467725324) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723143) (lf 10939727916) (lf 1062960569982255178) (lf 5301723143)) (node (lf 96218744414351) (lf 1008908577555300396) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262711091220) (lf 1098983324385181746) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 117660831383638) (lf 14429659287) (lf 14429659287)) (node (lf 93694038668630720082395158) (lf 1135007169977909302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977949) (lf 122610311200848) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309863) (lf 8707745998485074772004) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 8265069165716397735952) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 1004392885984198664) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 8707691939896383438856) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 882798990822244394) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188963496369373188) (lf 1008913529116033048) (lf 9002956967253887303740) (lf 1188963496369373188)) (node (lf 819750800901554310) (lf 819740902141902876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532684431) (lf 909832139095752740) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329366077) (lf 7969939272735994298380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5435957257) (lf 837769597188259894) (lf 1098999263142838352) (lf 5435957257)) (node (lf 7583670289) (lf 1008923970718318636) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061472918) (lf 882810542942093372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 8117540251321749930004) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252196339615170568) (lf 138551552344184) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 981902372551442496) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1062972122370768988) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 8707809048879858073636) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 6715317487938654404632) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 945830694914506760) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 9002893888271801679880) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 945853783786258482) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 9003074055346641010738) (lf 286725)) (node (lf 188431) (lf 702645112806801432) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 990866691188293640) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584194641) (lf 1062924286098538504) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731907719) (lf 89620667007004) (lf 9003002003250161090620) (lf 9731907719)) (node (lf 1368201) (lf 837755300114546716) (lf 1368201) (lf 1368201)) (node (lf 8781650092016033906830) (lf 945860936114782244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 114852675792889672121417788) (lf 6272631656766815633428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 79724123619464) (lf 963877534855512118) (lf 9003002015344788996178) (lf 79724123619464)) (node (lf 11289920815357025861650) (lf 119854821228588) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973401625) (lf 1004418178241675324) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 684626312492679184) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 119854284357696) (lf 12416639129) (lf 12416639129)) (node (lf 106389051217826615441096736) (lf 6936606350433440595976) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3309881) (lf 8707854084876131860516) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3375485) (lf 8707755016679445807160) (lf 1335443)) (node (lf 1826959) (lf 8264925054926368129048) (lf 1826959) (lf 1826959)) (node (lf 14564237449) (lf 76972189941772) (lf 14564237449) (lf 14564237449)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 107212853674012) (lf 1062957271447371844) (lf 9597722763)) (node (lf 1053944578863022218) (lf 981870488190664732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1004410480183771174) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445872513900345131196) (lf 6789167512429386874900) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 14161240211) (lf 14161240211)) (node (lf 12685041829) (lf 95665028333614) (lf 12685041829) (lf 12685041829)) (node (lf 51133398212635) (lf 1098986074036666436) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326229) (lf 6789203550022498926628) (lf 3326229) (lf 3326229))) (node (node (lf 6107144219) (lf 79169132527632) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 9298140911126400680014) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 6272631650169745866760) (lf 942187) (lf 942187)) (node (lf 3178821) (lf 7748515307749944885286) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 107212047745040) (lf 8707836081472738623544) (lf 11074117765)) (node (lf 10805780625) (lf 7896134288639582126104) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 891817739512496148) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805928128694) (lf 8707628891700623392780) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9731940491) (lf 117658683621420) (lf 990900775847329862) (lf 9731940491)) (node (lf 7315365933) (lf 837769590141796396) (lf 7315365933) (lf 7315365933)) (node (lf 6241853461) (lf 93464864358442) (lf 6241853461) (lf 6241853461)) (node (lf 2105583) (lf 7231970434992514236436) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 1008919577168183374) (lf 10537312389) (lf 10537312389)) (node (lf 846777896962130068) (lf 1008906378532094006) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53332555816989) (lf 1004421477716131914) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522847) (lf 7748479277853414228004) (lf 3522847) (lf 3522847))) (node (node (lf 51129237020685) (lf 837748699823554576) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696767532) (lf 9298167939321234718810) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315742795) (lf 7231925392399170682888) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 7231952432688632627242) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 878287699444989976) (lf 9002902924058358759484) (lf 13355835527)) (node (lf 1315106069256880132) (lf 85766202294300) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137682572) (lf 860285396368900132) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980598971) (lf 8117414146134136815628) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892722831) (lf 878301994572759086) (lf 8117540281008563880010) (lf 13892722831)) (node (lf 1071961176664260750) (lf 117653516058668) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 1004413779926663224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067553) (lf 7748524305053594992660) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429905047) (lf 119859854573658) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 1135009369000771642) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1004421478253002834) (lf 15101304989) (lf 15101304989)) (node (lf 3359023) (lf 909817290051633188) (lf 3359023) (lf 3359023))) (node (node (lf 103914386137229) (lf 963849492611383312) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575929) (lf 1004403881100640264) (lf 4362575929) (lf 4362575929)) (node (lf 13429734148749317144620) (lf 846751502105542664) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490139) (lf 9003001993354556440618) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8117414170323392626744) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 837753097467297816) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 1098983321566609416) (lf 14430101703) (lf 14430101703)) (node (lf 8255332403) (lf 9002956938666584981512) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731907717) (lf 878301993364799516) (lf 7969885260326791331908) (lf 9731907717)) (node (lf 101166211170440) (lf 981870486714056732) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192721) (lf 990896932388569124) (lf 62128917192721) (lf 62128917192721)) (node (lf 139105067180221) (lf 738671708118220820) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1204243) (lf 107214598438966) (lf 9003074076237361938520) (lf 1204243)) (node (lf 12550824083) (lf 1135030259721961516) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 1004411581708681284) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 684626316250775568) (lf 119309428007061) (lf 119309428007061)) (node (lf 33539064487979) (lf 1135030259721961536) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474265) (lf 8117197971152999383048) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440955) (lf 6936741474914936373286) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 8707773031077955321912) (lf 1409359877)) (node (lf 2214830097) (lf 8043600154838469885976) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1004421473555382284) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 7305649320498383061004) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 107214061027372) (lf 8707809066472044118084) (lf 11476787339)) (node (lf 3020251149) (lf 85769960947740) (lf 3020251149) (lf 3020251149)) (node (lf 6241853523) (lf 945860936248999974) (lf 6241853523) (lf 6241853523)) (node (lf 9445872510601273245884) (lf 6789203541226405904404) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15944596496403) (lf 119857706909760) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443138213) (lf 963865985285799982) (lf 16443138213) (lf 16443138213)) (node (lf 104575551798932480008470554) (lf 108858027147334) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3490073) (lf 7231952429390097743908) (lf 3490073) (lf 3490073))) (node (node (lf 10537361555) (lf 1008885487811002384) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 113257751642190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 7305649318299359805448) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 891803991053746214) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 878304191582781456) (lf 9003074058645175894072) (lf 13221798021)) (node (lf 303139) (lf 9298086838244058185752) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 81370236452884) (lf 15906463941) (lf 15906463941)) (node (lf 13872528070710259515448) (lf 6936804511016068513804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537279629) (lf 123156241842220) (lf 8117513257211776352326) (lf 10537279629)) (node (lf 59926403915789) (lf 981884780365135916) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499013) (lf 1062954526829281322) (lf 7852499013) (lf 7852499013)) (node (lf 2056431) (lf 7969840197942238478356) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 113262784872526) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675118133396) (lf 8265069186607118663734) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8389402717) (lf 1099000918181838922) (lf 8389402717) (lf 8389402717)) (node (lf 3260709) (lf 9002857874867945439268) (lf 3260709) (lf 3260709))) (node (node (lf 85837127537679366701088780) (lf 981863889644290064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 115461539487826) (lf 16980091067) (lf 16980091067)) (node (lf 16040960235) (lf 7231952413996934955016) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 7231970447087142141994) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7305658333200028598407) (lf 878304192119652376) (lf 9002920938456868274236) (lf 7305658333200028598407)) (node (lf 10846928735012479320070) (lf 85769423519772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028331806795) (lf 860290893927120932) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250171) (lf 891789697402585100) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706439) (lf 963877534318641198) (lf 990907372917112912) (lf 13892706439)) (node (lf 3154485265) (lf 8053588012) (lf 3154485265) (lf 3154485265)) (node (lf 135804250415303) (lf 972882535221231672) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658034753) (lf 945837291111841812) (lf 8658034753) (lf 8658034753))) (node (node (lf 48929945346057) (lf 123158389456992) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 9298167921729048674362) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1098993770618060882) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 945846087204864036) (lf 3162419) (lf 3162419))) (node (node (lf 6936696433977169445004) (lf 9298140877041540218896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 891787499385962504) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 8707709954294892953608) (lf 16980484331) (lf 16980484331)) (node (lf 3375457) (lf 8707709977384637136946) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 882806687403638840) (lf 1335429)) (node (lf 1269911) (lf 981868287690637336) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1004392886252634124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443662547) (lf 6051198665889813790732) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268844169) (lf 107212853215260) (lf 909834882237677636) (lf 10268844169)) (node (lf 90068884532266470469812234) (lf 1134992876326354972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271053890756624) (lf 1098983323445657636) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141304224653533) (lf 8707601874500905631764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570453523) (lf 107214866481210) (lf 5570453523) (lf 5570453523)) (node (lf 133603213631667) (lf 819750793988456494) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272279) (lf 122608700489796) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 7305676355290286866468) (lf 3293449) (lf 3293449))) (node (node (lf 7969822190145161576596) (lf 7600761199080276983824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67623924949019) (lf 8043744299713359953998) (lf 67623924949019) (lf 67623924949019)) (node (lf 9445746397716005191840) (lf 6789068426640514777096) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277117) (lf 7969822193439333613606) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 990893079265935416) (lf 2483134469)) (node (lf 4362346521) (lf 9297996766251510611992) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 860277698713649172) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147507) (lf 8117306059743079727116) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624500363) (lf 107214597963820) (lf 9002983993249698086980) (lf 13624500363)) (node (lf 59926403964965) (lf 95661806960684) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241804357) (lf 1004423674323501094) (lf 6241804357) (lf 6241804357)) (node (lf 1007735) (lf 7305739396888977145876) (lf 1007735) (lf 1007735))) (node (node (lf 1677893637) (lf 10939662400) (lf 1677893637) (lf 1677893637)) (node (lf 16443220153) (lf 1008901981559586862) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029675210) (lf 990900776048754758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 7969822192339821985828) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 783705504295010320) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 981902374564741206) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 8707601867903835865096) (lf 7852630117) (lf 7852630117)) (node (lf 3260743) (lf 7969939287029645459494) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 927848735286345744) (lf 7748515319844572790844) (lf 2617319431)) (node (lf 1351843) (lf 963853891194765336) (lf 1351843) (lf 1351843)) (node (lf 15906463885) (lf 972882532805312532) (lf 15906463885) (lf 15906463885)) (node (lf 13872528070710125068344) (lf 7969822179145682452492) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 3154255887) (lf 7516741676) (lf 9003002008747719229510) (lf 3154255887)) (node (lf 3154436111) (lf 1135007169977434156) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262711205956) (lf 891810589130145842) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2023647) (lf 7305793440084505690132) (lf 2023647) (lf 2023647))) (node (node (lf 10268893331) (lf 1008923977362178134) (lf 10268893331) (lf 10268893331)) (node (lf 65424767508531) (lf 1008906379606097974) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492374438441861148) (lf 118753631862864) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3211559) (lf 7748515306650433257508) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736230924) (lf 1134986279256588304) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 666607518017028104) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 7748461248061741924360) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 7969840210036866383914) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 963859940656201752) (lf 1062952873400860732) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 783712104586002460) (lf 11745419399) (lf 11745419399)) (node (lf 100949364644900102929432590) (lf 891817740586237988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727732084797) (lf 990868890010124300) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1140957193) (lf 107214061568046) (lf 1062968266563715152) (lf 1140957193)) (node (lf 7583686673) (lf 1008919572671741996) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571270) (lf 1062972119954849848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050849) (lf 7969939277134040809492) (lf 17249050849) (lf 17249050849))) (node (node (lf 48932092846089) (lf 1135030264486920288) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 1008919572671742016) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1062972122102333528) (lf 778319) (lf 778319)) (node (lf 3309875) (lf 1098968476817162276) (lf 3309875) (lf 3309875))) (node (node (lf 8117414155484147122316) (lf 79172891181072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 74773166686216) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 7969876220142187741192) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 891810588123512882) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 8707746009480191049784) (lf 1597575)) (node (lf 1237135) (lf 1134990677302935576) (lf 1237135) (lf 1237135)) (node (lf 1777863) (lf 1004403881369075724) (lf 1777863) (lf 1777863)) (node (lf 16846315731) (lf 666609716033650700) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 981891931620196380) (lf 9002920942854914785348) (lf 2885787659)) (node (lf 129205167022219) (lf 927827292662120476) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953375891) (lf 860285396503117862) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664527037) (lf 6936723450620822208532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161191059) (lf 981891933633462330) (lf 14161191059) (lf 14161191059)) (node (lf 12685090995) (lf 927837185984954414) (lf 12685090995) (lf 12685090995)) (node (lf 123159866687640) (lf 1004421477313478724) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244301) (lf 7969759141945038684196) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 702640714760290320) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9298122896727891165262) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 7748299118475156291592) (lf 876645) (lf 876645)) (node (lf 3440961) (lf 8707709970787567370278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 878285499884830736) (lf 8117513249515194957880) (lf 4630814725)) (node (lf 6510092321) (lf 1008889885857677336) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 1004403881905946644) (lf 15772278987) (lf 15772278987)) (node (lf 7986667575) (lf 747674509326467084) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652990688889487364) (lf 10939269164) (lf 7748542346939895201862) (lf 9887652990688889487364)) (node (lf 4094009381) (lf 1008901980485435436) (lf 4094009381) (lf 4094009381)) (node (lf 5570600981) (lf 860288695306485802) (lf 5570600981) (lf 5570600981)) (node (lf 974943) (lf 7969822183543728963604) (lf 974943) (lf 974943))) (node (node (lf 10537312403) (lf 138549404860480) (lf 10537312403) (lf 10537312403)) (node (lf 12684927125) (lf 837769590544482358) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956382669815962) (lf 1099000917913403462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359007) (lf 7231970443788607258660) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 783705508053106704) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 9298167937122211463254) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 6789167505832317108232) (lf 7852564517) (lf 7852564517)) (node (lf 3195211) (lf 9002983976757023670310) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 9002893916859104002108) (lf 10134560903)) (node (lf 1351717) (lf 83570937692184) (lf 1351717) (lf 1351717)) (node (lf 15906611341) (lf 1098983322371915796) (lf 15906611341) (lf 15906611341)) (node (lf 8255135803) (lf 7305757406889440149516) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301985295) (lf 8053612588) (lf 1098989367538090058) (lf 5301985295)) (node (lf 131403384971431) (lf 102262098051116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 860290895269298232) (lf 1761367) (lf 1761367)) (node (lf 9445859000902036996286) (lf 7969876226739257507860) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 1135024766928781398) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 927843783054721082) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 129749620613200) (lf 16980353243) (lf 16980353243)) (node (lf 3326247) (lf 9002893903664964468772) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 927820695592353808) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 860278797419986952) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 9002839845076273135624) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 990885382684540970) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496839159814) (lf 89620399128600) (lf 8117540273311982485564) (lf 1188963496839159814)) (node (lf 12416508069) (lf 837755296893321244) (lf 12416508069) (lf 12416508069)) (node (lf 1071978770998051014) (lf 1004413778584485924) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329235005) (lf 9002956940865608237068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 79724190736521) (lf 878304194132918326) (lf 1099008059235991632) (lf 79724190736521)) (node (lf 7583834129) (lf 117655261069356) (lf 7583834129) (lf 7583834129)) (node (lf 9076798001593970114710) (lf 1004410481660166204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 8707836061681529323540) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107210760) (lf 5756068777307456864272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1405158271937331224) (lf 1008923970718318656) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827023) (lf 1099000919389798492) (lf 1827023) (lf 1827023)) (node (lf 3506487) (lf 9002956954059747770404) (lf 3506487) (lf 3506487))) (node (node (lf 516129) (lf 6862891440528599253016) (lf 516129) (lf 516129)) (node (lf 1459221259480481796) (lf 1004418174752014344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 891787498379329544) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 972875381953134642) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p35160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc24342a184b60a82152c25b05490a8e12d82a28a6f15ec29b444b87f2112a240c57f090111fe2bf847e890b15fc242436d87c60db21b8c3e306e10dce1f18372894b0fec25243af87c20eba1d4c3e107510e9e1f083a684fb096413e42a784b60a9a253c3fb094d13fe2be84fe89fb15f427e44fb8afa13ea1b5c3e306d50dbe1f1836e863b097418e42a984b60aa220bc3f7082d12ae1fd84aa89ef15f427b44f98afa13e22cbc5790b2d14fe2bd853e8a7715ec29d45398af614e229ec57b0a7916562bc85948b2715e42c945998af21662907c3f7241d47061fd91c0a34f096c8d351478afa451a8a6c3e322991cde2b885890fe220ac39b83db034a45140e980d50176040a90bc17b242b1fcc396c81d0e591d063a0820a8fbf1fe43ef477d903a1df2909c0e51f5b091c0854ea39d463eb2908c2490a3a066a907c06d082d483607680e90055482e2b886f50b11482637a85110aa204d48f19179240d3e9e7d384b3099a132476e4fa79f4e130425e8ede9f4f3bdc26a90aa89530fec2544ea3a4123a8c26a8fa6a413130425e8ea0a40f08c41da9205834a0742901c4c121594806376857523f2126c3f187e5106a20ac3f787db232207f427251ff8dda143c2a891e323fb08cc3fd91fb83a21cf63d2873ca3f306ac32f849b0a6147de04b91f5848e064a8f9c667075147c614d83a8a36b46d47ab8e8d09763d6a8f7c50f0a0a2dfa2c6c5710b1947b6289850f0a0a294a8f5c3e302b60daa8f4c2330aa2479e2b886ed232219348f2c7f31037207440d51e38ae208cc2a88588a3c32e0424d8b86a3bf04343d351dd9dca42dc25a90b0a3b73c0c85c84bf220d476636286cd0d4912a631184a8a3af46ec54a8a89076629c27d6cea51f7212fc7d64ed59daa41f425f905ea3ab092428e8196895304a425451d3834e126c29751d187f2177c2da51bba3762bbc1da8ae0a39f15e428e82490dee165a1d5c3e10755473610682170325472e28e82490b2d47268df8241042e07ca8e3c11f095547162be85790a3d470e18e802b053206ec1d651c18af615f4252430584aa0c128dfc241032546f617b8b28a3770ee41df8b64a3730fec08f84a8a36f199c1d551b5a36a3a4425b8e94a36b134425f8f7aa3670fec25447178fda1c5a8d8c247033546be2da85cf0d4d425684a909f08da42a28d6c24307a215ac8d443ad87c20eb28d5c3e10cce0eb28d4c1b303e9469e2ef80b7054d0ba61f282e8a34b0b948d1c5ff0b694686129809f052d467e8cf817702e638628cfce5702e238828cec0fb01fa36128cdcdbf1d4e05cc7e451998dca1a128cbc15d09f51c261f885cd0e12464a8cac20d042e06528c9c253014a0a5a3d6c7ed0f593856106821703351c963f687248e4f1e643934e0d9c1a385425e8df8a323143c2c4518f8dd20fa28c6c3ed0b720ffa8c5c09f22b51e262db8788a3130fdc2bf857d082d461e12591708edf05dc0b98eb4821b208c3b74107821a08440835185a30a16fc2dd90baa30b3d742db8f5e833b067485385bd21fd06762db85b9215106660cc820f033912b609484ac86bf0f741af518380660ffc03c91818e221ea28bfc03307fd0c66015912d06320dba8bec57d225e00ac0d782288ecf20d43b3517b8ae2162c0e791798fe245de4158736a2eb05740cd51738a2a44e2330c6630cc216d28b8c0e5021545be2eb8602890715fc0788482a2db1e843fbc7f90fed07e602286af005507de0fb820d03f145ae2e1805b081945a6132916780f645963a58711904a1c428b1c0f7017d4586402874ca2bf1f6441a8728a2bb19ec2f5515b805a03e405f4269849e00dc13451598b8e179a2f4c67d0bd1455e06981d903be08a28aac3ff0bd6454e3d58805902a20128a8c2d51f91453e0e1814884d30b3c134514d8c8a059c1b747bd8f7a208c3d3514b8f7a208c3a45149830e060c11451478c8a059c27d51458466082c2c4873f106a1fba8a1c7bd10461c6a8a0c14f0c7644fe0bf913d8caa44ee39787f9103d44e61ee814d0c7a0d8432a91378ef620d440b51358cca14ea6c8d13505860b046c851359b060b246db45ed8156034a2cdc5790b3517a62f6859f0bd11d962e385ea86771d9476a833b1d651d961a083331d89001e1a083271d610016003800522691abe08d81190451120e300848285cf0f9417346ad8d5a1b0c35740098012000c3b251358c1a0c123dfc15b070e064a3afc57f09051c36386875e8f731fb43dc47b190461ef237ec6fd0f611ece22e8f748ec3208c3b047018e021efa3c4c67d0bd51dd60ae82288ee31c343c447058e0a1dd2380c7010f651d962e384388eaf1d5c41287708e1310e43848764a26700c40168e32a26317ac3de882310011f0e412875685c70f941714773883639ba384c7090f851d5641187548ec71dcc40a8762a25f05840b2802aa25b058c0af802aa25705640ab802aa25315ec21e8482a24f1e2c41a8826811f0214047802a9c8f0b0c16082ab1c8d44967c182c91c69448e7c582c91c75295e288850f0a06295a890c20f042e07d288fc211043207d288ec4cf096e410a132c24f04c9446e36586c303660eaa88cd1191272214c17b88eaa233446447b82f310c5446617a82ff1091445e36586c9222b01940348228937f0bd417f89bea22716cc2d8808d012600aa888c23f07d1) (ReplayFast.packedGroup 6 0x1794345530b82ce13fa934c23924d14c2611c817ea60f18ec3285305829a053c5665303829a4bf2980c1af03dd4bfe093812304514bf637682390a2a49a297dc1b3079a07ba8ccc65b0a92466297cc1b307594bde0da84430a794bd618791b6a5e7033c0834bafa5e62f244fb848b175d4bce979848f091a2eaa979c9f309122782978c60101e21212977c0d1028e07da961c15525854bb605592e8a5d7026408552e98baa0a92947c3d1251d4b9e2b586aaa5cb06cc8db52e381da09ec17452e18082034a962c60125894b7e171821f06e54b762ee82a6a5b7196c34352d982fe1cbc3bf524da49a075a95dd2bb03a14b5e0af836aa5ab11d43e5c7cb0fe94b3e2a78239259d4b4e0b384fca5a3057427e52cf8a224b362c4918b0d094b2e13b9264a593483417452c787f60fe429c52c581e20ba2961c63f06bd111622281bd0a794b0621e92c0a3d347a40e652c18d861b1c29e92bf84321d7a95ec83103a54aee39d8790a57301142f652b790621a1295ac04501a5492e92581d2a56705748b952b1834e14c2957c2190a794aae13a82e505c61b5495552ad84ea0ba4955c21f06e1474e07891d2a55302fc39187aea54f1ebc1ff405d8086017401552a5881e11fa951d18b0b114a8610c810aa4631994918529f88221202946c2330a2204d494691e2a53b06fc1d55249854a0a842ef9248a537469c2305299826a073a94bc7e50fe14a563ec87ef0b1945f6065917ca4e306949385293835e06c40155271877a49c2948c14d02fd4a3e0d991aaa51b48540c0528b8d8a1b3435548098e462022944c6f70cce1aaa943c6410dbd4a162fd84748c3b187436f52838d8e0ba2940c7a124ff1fdc2c6527d8072030293dc66f075949e637d874904c949de0d283b503a549d62a986e70b1549ce0d292718cba0e6a937c5d505451dd62be8774828320443ce413b828204ec015526d85260e6a935c0cf248d48e637b9238a4d3163490a817ea4cf1bdc2b291f0a4cb0b8c17485ff054d498e04a824724aa498610f8192a4bf0fa48f3817ea4bb44b41b8525b81be11da92cc6710a7d495e09a817aa4ab02541238102a4a7056c1b7524f8cd6493a928c0e30215493e0db831b075d493639c872d02f5492e3f18734a49306fc29e4741a2ee1d02418c73d1061491e04c8106a48b039c085524381760b3c15a8467234e3f82920c1ab0cbe0e6a91fc211043e065291ec0971f5948ee211810aa47309142b48598a46f15942cc5235836a14f2919c21902091086210810aa46310f429e522f8b760b3c916c269245745842f5521f819e090c90f5229887a120a913c0cf02111d0e1228742a44b06fc338853ca447103c2405221826a074290fc0e70211487607282e6a43745e40e95219a2da162a900c1a503a547e6332853ca3e3092c2cc51e9a2ee1caa8f3c72f0f4147760d3865b093614c28e9c60105cd470e32d8530a34b20443ff5191843e066a8c7c5890d0e462e40887f0a30714748bfc2490b351d0e2b3859880bf1d143f7405d80ba017c11447078e0e1d0a8bdc20b0ff945ce20784fca2d317b406980e905c5457605d81068e6f08cc39b515784ba470a8aac04522ad0c661f18318a28b15c48a243ed87da45528a0c63b240144e628791e6a2230f948d2483d846645ea41dc3ed230520e60189168906f14348a048358a1e47a2419cfa723b920ae2b991d290531bb48c8482586f644e2411c5b722b920761bd9172902b15cc8fc480f87ca47c2384c0a50e111fe612c86608fdb0f648c747e787da45fa14bc2bd2315001e19f800684c3093c130425384a60a5a14ac2530529162e2b8858a881b0fbc206436187ba0d82139c25104e509c6128827084df0944137443987e210e21b1c3dd06c50d761ee835c85b70f7c16d4267849e099a131c24f04c50c1e12a83068f4b0f6488843e987b20fa21ffc3ed07fd10261f7840888170fbc205452f8ae614ba23ac57708e91cfe3d2873e8f471e943d147938f4a1e4a3c0c7a50f011cc63d2873084171fe410547d78ff21f5a39dc7f90e751f363fc87cc8f331fe43f3472f8ff21cba007c799001d1db63cc876c8ea71e643a947238f321c8a38cc7990e311de63cc87788e0f1fb438347218fda1c82406c80f10191f2e40787ca8fab20743ea47dd903a1f72408c82b10511f9641587e48f1b20ac3c64745906a1d12385c8350e151f8e41a87e28fb320d43ec47c7906a1f1a3c5c8350f151dee41a877a9017202c40847eb90161faa3cbc80b0f2d1e164058784835b20540d647d1902a1f423e0c8150f811dae40a876a8e3f205438f47cf904a1f3a37dc8230df51b0641e86c08fff20dc36047fd90761b023a3c8390d811d1641986c08b531ffc2d447438ffa16a2105c74504151cfe3a3820a8e671d0c105470b8e7e082a0d6c7330359003e385800e8e0f1c1c00747038e06003a37fc6ff001d1bee37d800e87330f6c1cc439b87b60e6a298c5730a61138e2ba84e289cb15d427244e78aea139a23bc57708ed10de1f8843688770fc421d443587e210d22c4c5710b1116162b885848b0f15c42c3520b847e482a8f9c3e123e544d62bd9134a39715e48e551978afa465a8e8c25b23a146de1f091b6a35b033c8d651c787f6471a8c9c5cd232512b631184ac84d316ec134516b87de45aa172c3e505c90bae1f282ea890f)) (q (ReplayFast.packedGroup 6 0x32721ebc5bb04ca45843b24395994232d41ca8c3b0cf60f5a411d35f26da318c2dd8ca1196a0e5461d82cf04d21d3440285eb10460f5e3408ca28187328465a83951876030c26783d69947328c1a18cba994332b49bf936d18c632846528459089a116c65c8cab183216ec9af803704d20284657c7490ea21d343d88721100a10e405f848d0bcd32869bf936d18c6327e2e08797807e4d622d0c17700f90f5e65d833d06864df465043c981424d421cad375072a4db4631803b025a088436986cb0426086c1e485a1196a13442638ca51962109c1eb87510e4a04e40e481c70aa2152c6518c19066e11440c9853d0b3229622d0c3c9072a4db4631803b01864dfc9b987490ea2043439281390f2e0cdc1928ca3193e0ed41e183070b42182c9a986328f2f04b49b68797194a12fc6578393068e1a849164797a69a4dcc3a8872126fe116c213879718314d369b987510e424dfc65884cb194a116c60c84290f2f2f7c2268cab195a02848ad45f9814203021e4d381066e328c9b38325193e04d49b68c630da61b2c9a0874f0f2e17e465a84bb195e185c31986730d564d3c1e445f9a6da318c9c0833719464d9c9a0874d100a17e4339869d197216ec9a65381825a4db4650817102ea2f7c6588427194a134425f8cb5195e4e041c98346a7031a842fc5373a6fe4db4631803b26e609929bfd36d18c60f849b383cb1946327415b82b51972306435181ed07a90f5e9b68c6307ae4d029acd35904c94dde1de8ad8a6e31dfc397817aa6a31d4439080c090171d3c405862e8c930f8c1f28b1706f6288a1ebd36d07ae318a061d36d18c6030c1ebd37107974db4631937926ca4d42061c3cb07ae4db463185bb1972170465280c30c92116465a4649a6da318c2dd8cb90b8232940e3845d18310f5e9b68c63079616ec65c85c1194a030c096821304360f5c324937708ba07c29bbd36d18c60f2c9b9c5c1194a16ec22c8cb8a63f07bc22d81f28c934db463185bb197217046528a9708b21b2c1098cb50a9e166454843d7a6da318c1e585bb197216fc65d80c3025a084c10d869d0d3e07cc53343cba6da318c061803b04ca1d3c3cb83d719764c7c32493530796328c9aac3d314cd4d4e9b68c63007609943a6880526aa328c0e48cb50d3a4d4a9aac69f26a732e49a6d35f0bd54c7e339864987ae192465d522d897e48b22fcd31f0bf232c298fc17309964d345ef46498186192465884b5245b32bc5e6c6170c65192606185f98c66185c65784bf26a50f5e9b980c2872b04540898caf193e0e4e1f083e306af04a4311831c818730ec9aa8cb926da318c0618343197616fc1c9835718320b3c9164393868632ec1f086730cf60f540f58cb486af30ec9aa8cb926be030c1948c9f068632ec306936d18c60cd465083b1179a1b4c1f086cb07ae0f8c1f280bb03ce4de41ea8c9d0d4a0adc2a08ab711822b645648a67072a0e4c1ab81d50e6a2bbc2df824f0c921d1413185f9263d4d569b68c6326aa4d949b8c2ab19394d5657780c3068632ec19a8ca107c618ac5648af106f61a8c5088cb526aa133c65240c38186327c1f083e3023a0c743118caf066232ec25e84b326e148b69af936d245a318a9afc5c926be3272061d36d18c64e0465c85bb19464d9c13187490ec24ddc9c08cb919464d9c9b68c6307c20f9460c803723422adc56c8c9d01864d7c17b937ea7034e046515383a6da09846315381a6ce0f8456c934fa6ca4d3a9b3d36d18c60b34159936681874db463185bb04d24d7c3a8874d0e42201406183bd0bd54dfe9b68c6304d21d3440285bb0bcd4dee5c8837b16914dde1f08ad926f24d3a9b6c3e126da4de464e828b26ee4dec61d832d067e327c651838f055a2b629bbc28919420f9c9bb8ca2a6fb0f9c651537b825a4db49bc8c9d0512328411083e104260f945ef819302e228d4511829314214de61f083e526ad4db69b69377867e30ec1a0937599764dce26684d526e34d4c658536f82e226029b6cca318324db41448ca1044a084c1458bdf02060f9c07b89a6a6db0b4415c9366a6d70f8c9b4caef06ee2b529b3ccb9193a4d961f083e524dd4d8e156838f15c54d8604f80c0a6bf0f841f285c50b8e0aa405b8caaa3430e3c2e491a0a6bb1c7c3a6535b84ce4d663a887ad07fd4d5e05582a0a6ab0884109809b084a066a9a9c42519494d4665c82cf18314d3e1c78c9ca69b10a4652534b8c2e471a990c50d26414d261ed865d0e894d1e3bd879aa68b096c12c82e48c43128427f461d8c4218729a1c65d0d0d4d0601d8260a67f09240ae85970d8a13f2942c0df25094cf60ae8194a67702c40538464a5ab08f406c92d50b194ce6067824303e94cde01885bf266b01f4999d16504cd4cc689e817aa65f06fc338853aa59b1b9c966532d81c2038c015532b849248de37b92368733069432e8398a65309142cb53278496166a88bc6c7222e0ba2992c63f02aa0d82939c3c5052649ca991c55303a54c860a7863b09c94c7e3a985a8a63b0c0c313834ea637122450946bd8fe61fd440d880d0caa1af430447818b1a4c4c3c087faa633033498bd12d00560c2c1b741f98156096c0fc521b8466069c2a3921b0b114c0e1bd9302a62b2b4c989c37b029a18f41b0531185920b0c714530f9cb20b0479d4e218392072c7105125a24a0b0c1608e82a61b) (ReplayFast.packedGroup 6 0x1b9c34545698dee15a49944ca18ce206fc1d64c9787860ef451a460f8c1e19741834c8f8ae2153c315882923ca1942645c3cf236d321e1c48370990308349194c7d80b609c263bc0a10b8e32ba623cc47060d31ce05080be98df06d429f4c6b8142171c21c4c678c8a4c2a3b5c0a10b8e44c421c475984e20c043b587588f871f0c3a54c65832a0a340cb4c578dde31361f487790ca1311e086874898831c2c3cd4c3da456099a61bc5c1007e0992619c355070130760b9807c983700341834c0f8ea21eb4605c5c1007e0ffa600c5c90bd51de63d188208b530c1c3bc85a897f70f0c5714bf58b5618ca5f8c70d0f5d2fa63aa827097b70ab45ed4be58b92179a5f1c05726692f8601f935a80ef015c0b8807697bf17242f583bd23252f6e16a8bd587ce2ada5e8c3e707051f86131871da2c2179a380c73f0fc24c8236cc0a108711b4e17782f9164d192638e871100f5168e38d87b108710f2e3808438822b1c849b040c385ee0bfc511405381862f7c110821305060a1c14286490326014c61b811518e61354643411584421b7411286cb04261b6421284fd19161214640810b0b3647b45d740538c92030c1f183e504fa014c142828705062f6c1e585c10b76168c1308751022a1c5c6208bd5187a10942d08c568b47030c9b382c10556323c60d845d199d0456061864907c60f941e585bf0da616ec2e085a305060a1c5ed824f04fa007402987490ea22f8408a8be918161bec22e844f17a202845f84be18e2e32e2369c285050e2f945f086d322ca4d025f0c28526d50f2e0618283050e19245ed83cb04cd2f6e01d8ca517a90f2e1e5864901860f8c1f2827d003a0a1c5ef82210db21d443d68bdb17aa303c01d83ff17d2109427e8c01096a2fec1c9c61723650456089811507262f8a5edc0c30c921d4438b86d307c60f941418ca504fa014c5ef8d79188e03f462646d387c60f941418ca504fa014c1428bda8797192406182830da6329413386490da61d443d687e70e2e0f8c06183e50506329413e8053050a0f2c5edcce900f50f2e1e586d30c92030c1f183e504fa014c6bc8c4087971b4c32480c307c60f9413e8053050a0a1c1418627084a2f6c1e546d38c92030c1438bd509aa2fa42128be08c93030c14382830c921b4c2df8bf5183a319c5f44c1d8da600c45fa86490b7e030c1f183e504fa014c13387510e2e1eb403d87e718ed2fd632486d30b7e030c1f183e504fa014c142842517c200c413387510e2e01ec03e8ce902ee03f46aa4be181860a1c600828517ca192c5ef86dd044a1b2c10984850216166c5d78bf497b705dc99b46d38c92030c1f183e504fa00740298011050a0a1c1418bdf04421b7411286cb042631ac3698c73084a066c645864b02921214640810b0e862eba369cbdb0b7a32841ff87af0e3201ec07e8c808c93030c1f183e504fa00740088285050e0a0c5ef82210d96084c36c8c65084a13f40cd864917b631ac64b8c8b02ee0d0c0a48c6f07ce1d0c8f78a428c930f8c06183e5050a0884109828704fa004463284250336007400d864926ce1b4c60e834317c2052260ec2c118652f86109821b03ea116472346d3844a084c22e810b01a6079c15f82c31a15192606182850442084c1438c65084a066c1128be108b6117408583e307ca09f400d8011050a4d9c06981e70d961b4c35583e10c92337c65f8c1d19e633d4340936297c3030c14382250426040c142822118ca10940cd8be10c9233e41a18cde8c930f8c3248c7d05e62604656c377134531f61f183e514160ddc5594be1850e08941098103050a08840cd936717c230741f38649934e19245084c1d99f20cc46684be187c22f841f38be5183a32fc07b838f13492f86110821303360f8456c8a11071e32fc5f081771995319663280c3050a0a0c6398ce11a4e323c1988cd3068633f41f383e126ce2b641c78cc098ef03f46894c6598ca17040618283050e319e650935a98cb030c1418c9701860a0c1988c6718ca0d0c6374c6581860a1c1418bdb17be31dc1428c6b07c21b74112821307ce1214640810b01fa271c4e5838f08da31946568c7c994300fc0198bda991f0aac9b38cc087270f841f18393063a18646b74c87850a0a0c61b8c9709a212fc6478c870726185c650536b85564d9c65f4ce981fa33a2324c16b07c619249b5936d86f60df4564464987ca0be417786491651311e03d808100b205c4623536787c20f8c1f28395872a0a829afc35106920f841f19353823a0c729a7c14f260e4d3689d817aa4ff1a74319522d80b201f26bcc03b02e24cd265dc059197305c403e4cb5813e02fa658c7ad0fcd32b61f083e50bbe02dc1544cab8fbe1ff2654c5cd08713296018802f186d328e93f877e99430d1c3508632993b16fc1334c63a2ca01f261dd16504c930664c28379130d2f7e1f183e5104701b413e43cb9af2300462b8cef191605c499b4395803609f2061c0c3194a4db463183cb006e306422e8cb90b764d7c1ca88230f62200461d85ea9047030c652936d18c60f2c01b8c1908ba32e49af8451195600c45ef8003195a10e4236841d19510f2e65680c3194a208c65c845d089e306465580a1079632743a8872101f602fa64ecc1927060f2e9b68c6307960ad464e4823818632949b68c63104630642288cab072a0f5c61dc3cb056e))) (q (q (ReplayFast.packedGroup 6 0x5256315941298fb170c63e5493841e13f2a48c20f0b35523e0a192b4a91b0c0c1f483b10755513656482ff1345512ea26944aa91708c41e187eca9131f943ce4cb5806e32d49aed35d04c9521e0d392bd25b55216018805726674ccc03d4c478c1a311a967d26716251cf62878b1083fb0e741a641d583aa07ec0eb41818ae21cf4967417d830207f40be5483834a47faa40c20303a151fe00083fea8fb142c5e0547b85f60bf44ea547985623c4292fc1b7011d26de377925e8da71b4c17d82fd05e226da98cc0c7263151de5c594659526486c5c34e39a8ca38e292fc23724bd51d60549448a8e727dc17c8b90a8e33dd41648e32a8df157c352546da8b2297c2888bc8a8d7290c2888b8ca303460404054699f060ac478f47798ef20fa2a33c057280138e679182af1c7150a60749428a8cb0b241588e26a68f1bbc11b9346a8c70be4a30cb7909162e2aa2fcf7505623c6aa2ec23728b70fa43bc8654a8b3144c2878a5aa85f18f464747cb85f22e2c5bc8b91047a036424586ed08ee1f2c2c64703843250bc17141ad835a1c0aa2bcb8b05da2cda4dec72d275d1b4e36989d305da26f2a2ac70f00f5514e28a921aa8a31454585517b8c7a05348bd544f8dda08e428a858c99c30044670544d8a2a143457e544b943a2c342858b00a893077406954478eba1ee48b5544580660fb2a21c23f250151064c082f7141550fea0a8095272f284417a8a0aa6ab0ec45088aeb15e249542c283cf26aa02ec3f88ad922ee06949cb543da86a2bbaa1dc50d22d54d1e989934707d150e61bc8a0ca86f507404a8a1ca86b0bd45615433805e36b2a18c81710421dec3d1836103fa0fa2a17c3a101664992a16c3a1054d50ae0738faca85302ac17154278486092c5365425a42e1632a11ca1105fe260298ac26d04ea4c52a10c21f020545b6905916d0f494a0637a92810f49507e02c9400a83b2bbca0dc2ff1365506632f805ea82f0084069524d845a4932a0ad41505ee0bd44d35415956e0bfc4d0541395e2504617f89b4a81f059c13a8370a81b09d4643540b8e4231caa04c63d0ca9501e3f98cdf8c7a337a571c3b515c550060199400a80b03f47a2540389162be2a00c07b27ff46043f353fd83660eaa8b0d1610ca94fee07282e2a7f31fd44068608a7ef0bcc56053f5a7e24fce5c882ed16754fc617d82f116514fbe16f8602a7db03949f5c24302154fa653082f514cd4f9e12181eea7cb043418353e3a34e11929f0c60d02260c1a9efcbf107fd4f769ee82c7058a38e29eece2b05923d329edc24302054f665898adf076e2bb29ebc6cf07520eac16f936b81660a921f9c3f326d51f862dd87e0a69f14349a743198b620c629e6c64127994a5e2a19296a64700e41ff4c8f8dc6323a96ac48b25a94c36372930ca59f08cc99151ed8dce4b3a8a0c509228121e6119887894af47b452b539b8a8e4e6a94ac50925294f5601d8266a7a716e43b251a18576468288bc0ed222d47762a591dc9057152c41548298ae220a240ec6ed1039027e15e809ea767058c9d94c8782b6321a310c6410c414cfe28c933e87330ef41cc52f78ac24bda93ac23324e948c62af9230901f19bc40747a58dea1e929e8c20d0432042214ac2bf05563f5204fc09f0b920a529e7d26505414f362d985b1225e00ac20984fca79711040758480a5a719149694c8f8a1e323a9e4c63d06bd4f1e05580a705cd4f162c587cb08ed4f0e22e8106a78306d429d53bf848a16529dec44b08c14eee33481b5093a158429d53b98b9e16d29dbc6dd0daa15f40b284fd276b019c11453b384f20dc29d8d3b101fa03ec6c653b19c0603dc73a53af846e05ea43cc5470b1121de43b88790b694eb6118823b046e25fa9c8c50927212ef62b885751779297628885511df9295e52b8a5d14ae141c5de53ab8bfa16d29d4c559087a4b042cc820d042214f4367875ea74f036424685f508ed4e9630c8632a74702ac15353a18d8e1b3c352539f8cce0c241e783ab042e0daa931c24124c6025406580c52256064a9cec4b5099a132c6958cb91a354e6e0d39396a52f140c40a92970b0d4e6611981d0a72f08cc0e95277846249da9cac2fb05fe26ba9c9c37906ee29729c8c6ed260d4a563768239252a4c829c7c1e725714e363ec8816a4371bb490d538b89a6131c6bd5389898e12ec6b3538783de15b265dc02f197535be2be857b1add149e2be857f0a4d4e160f392b4a7070b9c13e53818eaa1c3a9bfc0ab05494df62a78ba6a6eb089c10a810aa6e705ec8f383e8a6d7045c30885a88e7b1cf4360536385aa1d629adc05710714cde08b8306a66b11b4898532989362c12985c1c3254f19cc2b64cf383d615e42bd8cf2a4671754153522b86aa329a8f7c18f2389149e653920f1a1d1496293852522f5470665b920f1a71462601c80c10e464a9a8b2c5d50be1458640d8746a263016c2e1840a9af331041f44d6f894e00748c44d5584721bb4693c58923ca1952689c7dd0e65342e38787130dfa2014205859d0bd533f619e819a87db16e41f64cf98af615fc67ac0b70bbe112a679c6a10ad933a619b819699c3006c0694cdf90361952669c36f061a16d2668c079017a333e38f8712999730ec0404cc185aa09c265fc57d0af632ba61ac4d5097e30d46158cb98c2e4702657c11f094d12b61fd84ac994b) (ReplayFast.packedGroup 6 0x4f3492a439190d216d40ae83fb07ee13fa1aec6f10bfe18042f986d5283a5264a11812f0912146ca0692d1232e5134201849d06ba08fca6187f31036549a1aec9a715d208f406c8543278904bea8a82ff117e230c2da40db87f60fdc27b4055847205ac37886012a5a037406d930528960154244951b15ca526457d8acb00e20394a04810b103e208412187f70e5e1e8c534920b02f607243d2405582d6036ca25952d260a037411c86f10ae217fc30085f3298650943f987ef0efa04bc5778b0115aa23741ec82ff288618fc961860b00aa1d14089839127ca1c3a097c16b01b6512c11c94c30fe6206ca9686f101ba502411c95071599036e28886012a5a1e0407280dd0de2026409780da81bb4db49b440db8472530c3f9877d0c0254b43c080992a3a039406d86f10bfe1b3c36a80dd15de238456a88dd288605341d89425025a0d749fd828f116209ac188829906960eac8978617041a13fc21084fa86bb0ec413693d706ba2b8418183b72a560d2a06ec23929861fcc40d877d0fde1804a9687810132547407286f10bfe54cca9388b7159616d4a1380dd27f51e06a0e944d06f654ba06dc5110c0254b41ba952f0132039437880db025f12240858acb04860534a8f8a6881b71804a96837504721bc4a6187f31036036c57d94091595036e300952d06ea54bc04c878127f608e4a6187ef01ca03d437885710bfe1b3c0978aef11be236c56a88dd07b24a040a683b1284a49a401788b106220eac0cf81b30e16036c53848b1a3ae4e8c9ed412f8c0254b41ba952f01321e049fd823929861fcc40d877d0fde547407286f10bfe54c42da95332812037611c928107620f643f187c701ea15c436788b1116a54dca1292fd005e54e418883ab033e06cc3858a6301b7037406d812eaa732b1c9d183b50206090c53155378d9e1b1c2f986d5040e052c1018477080613fc24c849d0c2e2b3c2a185310cb62b5ca9ac6a70d52117c08355338de25024564553184721b3c36a83fb07ee009446188b709fe4994940814d042e0ec49e4830307551e0611c94c30fe61df40b583750de217fc300826d04fe1e0494083b1284e2b5446e814d06ba4f5ca12830315c204b41db834f2a5718c458a542784724a041d882df04da03940b585ff2a564c4c9eb8ac7076e2b5ca13810aa7af0c449eb552f84721bc4a0e9499289a14542449407298554b613a86d5070a4aac1b6825b05c25276186830923460094932486b84ba0fec31185b480ab512c11c930524d25094017807b00aa016402b949c90d321a443585b491bb237447085b491a3233c46885b4aa5754ac8d188b3194621a2a95c86b194622daa94c30d06dd549e1bc9408aa4b156429b55178c7e055436786d50fba1df4a8b5523861a494a9e6c6dd0daa146c8cb8775267a128405480452799548611c8515280e53f2a83d4fd0fe6206c28a9506aa3f144411c8135242e478a94ac511029e4a5498384c12849547612d825927f5546e11c86f109122bec41b8af2aa3344bc27e551789ca4b0c24c86b38606189232bc5130a1e2862329c6570d66194aa8ac847108a16d2a83c63b0ca9517ea838b2a9fc33f84a2f5513a6fe0a940579254aa2308cc4ca550f8abe14f2a34c0af05493f861618fe09fcb3f94a34550d85863dc2a85c65b034e5426342883190620742a83c62b16513f867f082ab1ee954161e0837d0fd93f9615582c31fc9391e1e18a6c99bf337c3a34e399c8e38e2a81c49b21e5540611c8c8f0c561adc8f654ff93060bb44c35235826a07522b1c5632469206640c8650a69b4d3432854fd8a2a1bb42c6416f840605bc0e79179a2f2161aa7dd2170b0d53e6184914ca547059c1b94ca5845a1b8c2a9851525463292a7bc097285553d60aa84e4a9e750a493254f1961a0dec56851fda3fa162aa76c48f29d953bea0189b0a9db12244d44e41a9da38a41558e40a9db0b041578f10a9d726eca74c2fd05ee2afa4ddc9bb05e226baa23d44718f9489e1219226a9cf263417c8a40a9cb15642c954e386fa0ddc5ad54e1857e0b1471a54df8aa60f0c8b654dd870a0d42a6dc48929b308e4a5754158da65052a6bc30919155356101883ca9a7085c1b954d1829a4f22097c12f00f61bfe38886fea40308cc1dc9200a99f14f429b81b9236553364e182f91691532e5c88b8b285e2e4a90cc6f524321e92a64cb9114822e2ca63c6ed1945531631d84e69033204440c4ca38472328aa61c6f10b1953060a6817aa97f1bc42c251e9845a47a40bd5483826a0ee4a4154bd8dd62092a5dc55b0a79509e1068247048652eca138b0d14e2510c1d891ab237552ee50c89fb28860ec41da91ab141d509e121820d045652eca138ad126261dec3cd83e907620ed48d58adca977510c2c683b10fe646ac3be931314c60ed4563478195d6284411c8a1115d62b245728aef0de212243c04ca3a626145465154b98da650544d893f7a7ee2bb2a5bca1114160bd450d54b5a96a0bc417d8a22a96b29041768a28a967033489654b18c7a0dec32a54af8de24fe42c6549d8b1a1fcc3f7877d0f8e11dca4e8afa999700c466554ad824a08a2a55d13b02fd52a6340867d2099529e57594a585ea2afaa51cab706fa282aa50c17f22761942a4fc16706e152769898acaa93700fc1334be997d21d22a4ccae505fe26a2a4bc5c70fc1)) (q (ReplayFast.packedGroup 6 0x28a2b4c2f514c1108602a86c70472144437886cf0be61b542a8813523c61fcc3f787f10faa1e2c3e39177070a527c8a6825906060c2421082f511862b642da83990bfa173c5788ae5034a122492d81d108060ec463386a70932189c26d4421956a482455b43738fe604de40d94b08147505402ac05505a6028c07a83010ed20434072813706e648f450d437396222bfc2b4814f0a0a180457c857711aa23648d186cf0d8e17cc11c86ed08422b4c1bd8373116a547c58987f314de18c42c483d30a821aa2210c8d511b2237c8d141378146039402a88d511b2468c09b8421143504de02a80a311aa23648d185ff0daa04dc2b4c39716150dce289814d0c7a0f74469881f102e1cbc3bd874502f64f24098860e826f2c4437680e501320e44569814d06f6547c9f58a6e814701544d88373026e015436380a322fe286a0d6c3110755028e02a8b11026e180457c80d90aee235446c91a30d8e1b542898235022206b457f814f014619dc5898ad30ad20f745378aed0dde22d439981a70b26156458241ad80aa044411a8513026e180457c80d911aa23648d182d30d8e17cc36a84df0f022b4c0a681ad01fa166c2c98aed048a15944db87c994de0f0c58941ad829a18f428987c911a62c4c2b48a6f026a05ec394877b0f8e06b2469c6e30c5619423e4c81f102e1f343bd81ad88ee511c1b0413780aa147450d80551622140446a88d923461b3c36386d5046a145c57f811101462c4c33b8ad315da1bbc45a879f0c620fa41d885650d51028e0a7823500aa235446c91a30dc618ac051930701fa52aa088c37d15d9028e31586e30c76053c11a860115f203642bb88d711a617cc46f8ad307ba0dec45a934f0f921ccc3a38111026a04dc23b84750146196c32e84070359237e36a867686e701541b948db8aa204d42c3921502f10dce4d88b0b047a1804a778af901b2235446c91a30be61b5458886ed0a1e16343f987ef0f8e11dc201837311b6286ca0692d115da2b4c57f83791169236e3008af929de26c406c85f31622143c11e86ed0b1a1fbc3e384770fe6206c36a88db15fe4a541bd867715a5236e58886ed29de0b4c26f878115a6511c65143738c022be458594ef136203642f98b110a1e08f4376858d0fde1f1c23b87f30efa235446c91a30daa0dcc50d940d15da2b4c1bc88b50a362bfa1b9c40316220b4c0b593150a3e137ca23931315a6059c1b98c669163159c8f843f3a93a0db2097d13b275d015602a812f072f02648c3412f80aa1b1c0978501072e45fca114397a83a144c097c0550d8e04bc8c19422825f0e5c17f941d07e626ac36a85ff025e053c1be86f3046e19dca2682ff00aa1b3c3638743132204d445893af269e17c439686270aca1e7c35483b107d10fce1cb941d0daa17fc09780550a2e1e04a26814d06fa1b1c1f948b18c7a05341be82370de61b3c3638135275e1cb4397879f103e0fa432883b10786189c353941287e708dc17f87430b2626442b2813528264ebc1e191e70fd90e5e45886d50bfe04bca0e8ae70cee513406e89a7117a1804a4c80550d8e17cc1cb81350e86299a1cbc3dd0c76053c06c8235091a1bac2bb817b269e1ca4316877b0f8e1f643a2870b27924e9c23a93210b960e5c20283f28cef0e1433b48b59036545c3139306916318044589499091a269a458c0550a2e17fc30086d5293204bca0e89a70f020374a26863d116a015436388b0916b1bac31386170ca213dc40f84030f9a4e9a458c59321f21594a4a478184ea059c8a383738c460dca3abc4991162189233bc2750f01015602a8aeb272a026407286771f5a286233bc05515d64e5433b816b28962c3404c80e50bfe234436786d50216041c107831715a20394085820d020e1bcc3ab486981320394085820d020e1d5e063835e862f09d41b993fb062e4e8a33bc055161a2bac9ca809901ca1bcc2ff88d10d9e1b541c88ad10216041c10680c70a260d7e31e814d06fa08dc412952704da205c41092650ef61e8ca46835e8c1701140a4452d8eae0c1a1c8c09904ea059c9fd8373062e4e8c083435d8aa220f202ac05506ba0e44072860b0a5a19dc50e94371f5919de0728509247a2852305c0e50c02122404c8fad142514b62ff83910a5a182c33b823f29861fcc07286f1013221a47d68a1c91630c0c1888363274609b49fd4869903618f41bc86510c4e545c7d68a148cef182c2ff83910a5a08fca6187f310360e4407286f1013219dc7d68a0c8cef1b54a068275143a285431d867706ea1e06186836c8cef1b54a0686551439182e1c880e5247a2842296c0e5247a21a21c8c5ff0c021b54a0e9499284604bca06944d0722142457382ff13550e4631e84890de20e4417f823f06f226aca6187f31036545c313865087230f7424486f10ae21b3c2f989a715ce08f406c92d502aa530c21787f30fde1f743a2870b09ca067c29684990a7e2ba21aec0550bfe1b541ae860b01ca54741c884210cae2872305c50f28390d7602a85ff0c021b541ae80e52a3a0e4430584890842284a305c05506ba1b542ff951d0722039437884211422287411f94c30fe61fbc40d860b06ea0de4a078a0c8c170f6407286d50bfe54741c88421143a02642b886cf0d8e17cca2183b10c16283431e87450ca2189c33b9535143d182e36a8275070a527a210c099048e) (q (ReplayFast.packedGroup 6 0x1b1c9d38631011e4f3453c93c507620b1435485412a3e04d40b7928ca79b08e4a7e87f3103614543789408811f0f4c04753c5aa3e080c8ff53a781321bc402a82fb01ca17fc36792bb278a0ec416382bf055a4e9c9e68243020603149eb93a324ca3f2c13f8f22a7af0c449fe53a7878a4e9a9e2c2fb01ca4f149f593cd847253f43f9881b0a2a1bc4a048a78a78b1bc417d9501274f10845a5431781ca042c083820f062d47fe09a91fe990f01549d39473274e015464394e6991f1604a2c4c8791be4e9c1f98055299a18f41bd8c87029a323a9d3c05528f6015417e82fb130e237c02a82fd05f618044e589c109122ae61bd8ab891bf237c1f94c8f84721bb436786c72a3e323c4ce89f907a615ac31886a8990f1bb42c0860105a617cc17c823d28c62904a6494fd0a2a1fcc64387ca90d315443b443f380aa4e9ca8e91a307e64f1443493c905f60de448753c990e60dec4814869a74e21a49e2d3a72a3a468c9e2805490d30fcca8e91a30c02015436786ed279224e448788810a2a21a29e4c6ed05f624ac4398903091254821f9d3a72a3a039436a8275070a0fca9e2c93d05f625e29d3c055272e468c9ca8054a72f4e5c43082f9126d4e5e17d82fd10a14e569ca893905f2218a9cac2fb05fa214a96fc25b04b2097496f477fa7921dfc3bd87f70e5e205c414817b09a619429b5c86b09fd044620b842c80ab015408886c723054da609e8192a6ab096412b828e8c1f0e1ca9140a3847a122c2c640558222028c02a88d511b22c4458593f71362183c53792638716050c931460f812a091c576850f0dda1b548f185510fe61fc440d91770716183ca938ad28c1f056c9298193061204b49038ade822304440518a1a822304440518b108223183c08880a300aa1b1c9fb88b113614b3e2d586028223044430745fd845a17f41f452558ab214ea088c0a300aa2bb49fb8a6f022226c428992cf23cb04d411b83c30aaa1fb42fec79f0f421cb439d85fc91af053431e934c8c1f028c50d80a31622028c585925523ca183c1e980a311aa2364047c0cf0ad64ce40d881af011e3202307c8d701ba1bb4051860f14dd235e0518aed06fa1b5437680a314de0e14904951f15be052c46b51e581464794585531587524dac1d551e581464792979ca1510514b9e0dd82a4a3cb145411c86cf15da2c4c1be94df2a02323c53793d90c7a4a545694ab9847253f48f28ab8a4ab028c4d8805501464fda643c8b5288d2ae628a86ed281123862aa950891af0c241b746578cae28742888b0c8c1f2b4c210c14d2a3d028e36380a300aa10848c19396814701540518421272e091ca1f838b0c1e4fa40a191bf0e67087c085460f80aa50f43998673294e183c98a863d08424e5c28786f10146478c3f987f5101a23841bc883529ee2ae424488d7190d487e12386dd0db609f4032815924aa08a40c980bb033e04b40e74c878d9e1b1c2f986270d4e178c30448d7a94e15449cb838b0a1e19cc3788247287e0ec41e7935511ae087c0d28193025a47fa470c81b00aa502498a460f80aa10849cb838b0146091ca1f86d502b6321ca91925303260cc4194860e8e670154a53805511c2028c210943f287a487c02a80a3084250fc9cb92e70c56143c37886d523c61fbc3c58733262a18f441a473382b61cca973c37507124c5431e8c8f0466487e97993e895732ae45724ca38d9e1b1c973473399460dba210c0a300aa10842d5860301ce1ccc12592ea8e67015421085ab0c06028ca53921f00aa50f405184210b56180c07386d50e660dd49b6830d06de083c975473380aa4fa4a1e86eb08421b543999315070a0c341b7814b2a3d4bf611c8c8e8843028c02a86c7084250f406e93150e66529c4588055287a108406e93150e66529c05193e925fa499c47052fd80aa1ccca53863d029a028c363822d0dd64bf4315934f826a4d32399c0550e660534375951ea62b2acc17a8ac8a5fb140499352bb8b9e17c294ec551026a1da255cc2f515714a560d983cd06120eaa940c25904ba0db2934c5d926fd328e18183090732235a50ad1e50ca51da611685890fe61fc439691770bfb52040bd44218bfa01542108769287a028c9f48a150c4e18cc5709267294d2b8631d8834942b01549f48135045a50f421087690c761bac0518a15294e2b849a7837d156e0f7c9348ca3118622fc36785f30ce646bc1ea8ae9061206fc1d785d90b6949a665185750d9e17cc2aa91af15d249a456c8309253949a69a4865d077a479e4138684a35f15d48ee865b22ff1f943ff4ae180aa4fa4051862b15c20df4651d26715e12b8609a822d029e18ec28986eb2661285602a93e9026a08b4a1e84210ed2053c31d85130dd6547c8f1837d0fe61cb43ee8179264201c424c849b15d228543158834942b230c45f83850d9e1b1c36a8af1142a0a3c1b693b915770c9c3534a158d9e183c2da83b10bae47fc4dbc19f0a7d1da655d82f515cd108602a8421294e1da436388b10145238657882f515891da602a8385229a0c2418186d5293e1084a5380a30ed2499c319476980aa235c9f4822d026a23843b4860e91c315543c048d795b20bd455a478187320ef40d292ba8ed3028c93383d48843108402a87338bfa4fa2307c6c70d9e096402a860f05ea230c8d78af08c1f1b1c3678259115e46bc56245fda4d6) (ReplayFast.packedGroup 6 0xfcc176839102de2e445c986e304861b3c289862b190e2e2c11c854f23da16245b187f303660f3497c92950e5a176446f817e83af01541f991ff05da0e445c88a93260e1b540eb8b8a862f4c845c041d7862e0dd446f81d717264c34a418b62a61b0c24645821706dd32960d28b6283af145437691e30fe245dc2a88135045a0f143158ca50592075a983c05505da1b1c549930724ce2e4a983c135045a1b8c1e2862b0aaa542c8f88559170d4bae0108148852b0a547a282ad1e354a8610692a0969708641d74b3d86f62d2a1f9d1ff02de0e441f9926b14ed0fce1c8816f25d62cf48ff9267072205bc59d805507e60df459352eb872205bc59d9265164d4b2e0a6924c99bf18f466f51ed8cba0eec8f6526586fa499293ac55324e649d43c882c90e764802511d4ff05de0be45115275878a49cc8939342a4cb144c8f251ff80aa05bc36951a58a221544a7d48798ae2506443c51998a8e069c8a2417f8dba1b6c15280ab01c208a4081814b00e205fa4dec3fb265e25aa1f9cb37062f1bb418b439182de50541c8926700aa0bec0b782f1165250544de837b07e62c5a0e7c2c5039d26f60b7805505e20bec1c89415137a29d417d82f111d623a404749bd82de015417882fb164a2ca4375831687e71b541c293b305f60bc447588e901320fca1c8c16f00aa4fc402a82f102de0bec363941507222cac8f888b10a821564a2f8a75164608b41e281352332069c418439182de505402a82f105f61b545928b2b11d223ac04c839106ea0dec58b93b307e74c64083439181320bc417d86eb020e033c53a83c527890c5e28a82390aa24f1409a91e32a3e0b143f8820322ee073a0b7c05502de0c5c1c88a4114b60be41cb898c87230c5c0b7805505f60bf451f8397130d0c5e1c889bd24ce26f41f9816f00aa2f245c5809906fa1bbca8e896f234617fc36a9459046e0394085831704862d5c555814d077e04d49b949bd87220fcc0b7805528e626f43ab49c7803603b493249bd8daa01549cb93952346271c36391a505f21bbc28982370aca1d0c4ce8593077e04d428b83e913ce1e7c0a789bca34b1b5402a9397272a468c4e386c713a608d428985650e8648dc5498593041a04d428b8b81029e05ec39487d92642126489a91e08eaf2e2c17c89f087230e441cb839107e6015436386d528e64e549cb91a3138e1d5c17c89f9046e54143ce88110f3e206c1e086ef0a2618ac8f288d3260e267435b89e7048a1a1428b85410b2d271e33b88de8eaf0e44363874307e62e4c02a9397272a468ca3986d5152619dc46f8b4b16910e461f9816f0bfe015436a8bc912de25b45e58b8b0dc6468c1e082f906fa08dc4f883e90f3e206c37194590c56234c983863d17760e445ab43f387e6271c93389c72a3a015417d816f126a468c5c683f30bfe1b5428980e501320c5c083810b168e031c066820d297a09b493287571915271e02a82fb05fa51ec0b789d107e61b1c4e387431329271e02a82fb05fa1b549cb93952346271c2b28135045a144c37586c70b26145c4e68e238c76053c99849c786f619dc4e043f3938e0fcc647c24301ca4baa1f9c05505f60bf44e3816f07e627424e3c9c700aa05bc17d83972a3a17fc36a8b8d152224d45c7822d23460f1428981350c561554986882d105e1cb439d81d1040605ec0bc837b00e20c5c5a349c780aa0bf417d816f28f627444eb8995045a0f1428981350c561554986882d105e1f5439d84db03a212640d281a7138e273c2ac932e990f1b1c4584b4b8dc62d2a5aec2c30582388a5a5c22d0a2604d431588d6955f08b492b4a058cb646921f9c6c70e850d7e02385ec82df17fc02a86d507e6321c072816f06be297c5208099062e042c519824306f2323c50283bf14f715448b6435f82de321c07283f30daa0d7c5c886f5013219dc5ad94e3029a042c121951f155d0d7e643809902de0fcc36a867706be237e1bd94e316910d7e64386cf00aa0fcc0b786d50cee041c072810b0486083428a86ed0472031c066875711be29ec141835e967f2cfc16382ad1f952cfe7e282b1202129ee376828f04da20745a48a7b077e4f1246fc0e5020e031c06687570216090c10686d50cee145437682390d9e0a141afd2651916237c1af8a7b29be2d7246fc58129962d223abc5b30b620c4c18892cb00550d76988930e82df015417d816f148605bc378805505f6321c1f985b30b6218045bd809909121d5c0478a950c62041c05d88df079e2d940d2813506b9237e36786c70d4e117c354475780aa0bec0b785f3190e18045bd848901321bc40728b950bca4fac8ff8a9482df1bc402a82fb190e03941f985b30b6218042f988df02de28b451c863d0912026459f8a45011e2804287823307ba15c42f9858d0fe61fbc3ee877d0e8a18c407285ff0d9e1b545a58107147605543ab84e4967f49d459f53a7879a4f5a93ac5e50de247fe9fc92749697042c1068b4b147a197c9d38a34969712742af853a967f4fac500416f91be1bc402a82fb190e0394300851502de12245a0809906f65024085881f04861fdc8f18a8c82df145446f8055190e0fcc2f9816f167e0b1ca6c4b3f86f6015417d85b30b622d2c0478a7923fe067c0d28b3f274f0c446454b4b86f614542f98b4b0bca53620b7cc8700aa0bec46f82390de20fcc2d985b10d9e))))) (q (q (q (ReplayFast.packedGroup 6 0x440c85a90bb096642ba881d103096213248845103a21e12f488146dd84ba1b729cac17129694dee2e0941ea6e7188c7ef53698076366a9a1c5bb04cd4cde1a386a106990f5e01d83d6a63316e48c24b6196c22a42987c05900ae3eba501d471058639e416094708f97280c3e552e781ba28425b0cb6107722baa8b3c25704d600aa558c0dd28722872503c37b11ad27f64fe8a0693db51ac289930e8f9727b43e54a87a5ce29bc1d98a8693fb0df44fe4a31a7262ac41be8a3094ab459c52a53179df212f47705311834e151c9cc530f8a1e28fa8b3d16706fa4f2296cc11d0291297609a8a5c950b4b6454283b314d94c1e0b98eb2a5cf0efc1da8adea5b30efc1da8adca5ab031ca594cd3870a4a046694cb5870a4a040b38cd2856b0ad465a52cda3e64b9c8db4b718c76138a5b7c3f707ea10b2501c9ed046e08c45014a7d94fa0edc1e18a8494fb2dbc1da8aac906319740d2868790621a1a503ca7d06ee281a5acc11f0c492ac69c98b5894ab29544414a8995620edc1e18a8895632ac41da8b70a56718ac287854f259949d672a80f71ba909ce02d8272a4c703f496c52218aaa488292fc313069d487e42f88f305e624d2909c237045a26528ffc23f0b191b7636e802aa393146c95951bd85aa3a9a7efc129095530ee0a191be983315b42304b8ba926166a4eac63d06f23f7a4c7c98f183227161be837b1381263e4ea898f06ee2712597c20d0b31273637786eb13a5105620a806e93732cbc4e689b893772e2c4dd4b2f965e0bdc1798b80971753a45c54b2f96420bfc59749bb937627c24e6c9cd05ea279a5c5cb8b05e62cda4dfcc3b137e2e441798b3a937f26fc8de4c3ba39227da4c1cc3b00f9030e8ff80c3130e0bd44c151ff948226341798a28a3db145459251c9937e27524e4ce03139240d28cbc60d266d45be06f82da93fb28041bc89fca2cf4f241bc886c94ab24f41bb89108dbb1b7436d8121295928960dd925e916b1bcc1f4480d8dde0fa2304ca9116c20ef45c743f3823e0522115c60907e608ac406850914a90fce30483f328fa22d2304c609045620342848a3b05ea2892115c5150a1a08aa304c3f3116a142c304514581ce1202384c38f0e113f8637686ef17153f7e377945a994b038c0374c87a036411c6ec8f97170f16e4a334a3394660de45204b7fa9c64dea5abc6ef28b92d4e018916704c12cc62dc941e963716ec3cb4abb8c7618f45a949ed847e27b253dcb8b268e2d5a4f6c233047228024e7d3b3262d27260b88ef08ed31bc43b449b7841e508245aca5f14860bd4515480d94b628fc17a8a2686334ecc18c47f581b65462399c20f0e651f2e51f822d15211cde2dd8cca8c132cc417a8b82845708ac59646038b7250021f9cbc9171a0bd459c422b97760bd45bf41cf8152029c11441b18092034a0acc5d90549028e0598228811f023c363918300aa023c0d893970da64e548d186d5281a1b3c05182f905f627dc4e187570dda0de411f81590f4a1e7c3d087f71052143c2a18551116a27b44ce93bb13cd05661df83b3133a4e9c4e440a3811e0e2c02a81b1272e1b4c9ca91a30daa503430086cf01460bf4a3d89cb1382274437684890c7a026c28781cf139a055439b826b0c061824a6183f3083e08ac0ac819a8e6f0154369860105fa272c24485ff0be60a3c16f8fe1052a178c2f883d32a2252ba304c6d5281a27040aa850f0c7a18044e584890dda0e2c367826b0506180c1f9815901da01ba301c6cf0d8e17cc36a87f30fea1f7440d880d09ca193430484990c4e18ac2f186251576275a1f9d4c3297e08ac2a08543164e11144e741cf85fa057428d819b0332465c1158241025a1274a618995139e1fc42a881a722ee073c0e840a38daa023c02a81b10da6503430086cf0be62e445c594cd13a62de4376857107ba18f411e80d90a1e028c3e592d50fe61fbc201842f0fba0e245c0815509ca1c2c24c89b723c10e2628d92d08363023c3639183011e0254909805503620bb417d808f012a091c36a945711ea23dc39b805505f60bb459d88f711ea023c58d837924c629dc1df850f14f506c60478095048e1b540d88603281a0e240ad928106de23ac1f946038362023c04a860324262c92301c08f03622e1c3014b27a2564da40154603811e025402a85f30c062c9c5948b1711d623a4375863d24c629d4a158b1f0912143c2a891e30fe21fd48bb880d0c1220d416482b1058e517c9cd8fdf0abe2c8a5c3c095242506c60478095048e015436a82f1126e24e40d887378712056c1b783f3832604740858107008a4cb20d8c08f05a6180c02a82f11722515c3768571127224dc1ef8b49036218f45c99263152649d4119855316c60fcc41446038bb2544a1f9c9371272498c549838b012a1b3c2f987ef0fe21d148bb865b243e2e1c14781bf19420e4619383ae83630154178808f16920254a15808f00aa0bc45c882d328ae1bb41c88b810a1206c21c8c38b012a091c0ebc51b22e906c616980950c0617642d5916f05e22de406f89371272498c54983df048e1b3c5c0815523322e1ca678541036245146508ca483630ec41e983cf15262d8c2a8873682ff0b0c7ed416f8482050c1c591c903e6024404481af036200ac12b825d068d023e02a816f296a01541f982ed072247fc49b893903ae023c8ff81d700aa) (ReplayFast.packedGroup 6 0x130462152bf8abe2efa957c47f09021b3c95745398a6e14e436792bea27f124c3cb85770ae244fca884c7798ee09a292cc1bf24b144fe249812f0ae215dc2b18a9d0aea2e6428d85710aee14045258135175630841be8b76a26f157c29b4c25a96244dca1c4befa7522e7a249c5170a021e5c2b985750a3a124c5db8a510c562ee491c8aa1026a30841be8b7c8927145c09787970cd24ea42bb8575092519a637b8668965f15dc2b994fc8cd3156c597944a88f319a433685b4825f04bc21e8575184a15dc23c857117322dcc2808797173a14742128a4717de34361be8c20984b3094097843d0aee15c428b8baa984b04bc21e844308f20fe428087970aee15c428b89472a0a146c2128a4b17de30841bd8cb5169d2fbe26a84d31a4104be097851717dd308635f820104121ad49984bef883e15c42b9857717424bc4599cb3317860bc45814b6d81ce1212097c5750ae62df42808797176e15cc2b88575176a1afc10486b50c562ee4995923914a22a8409a837d025e195223cc7970ae615d42b8847916da2ed42b28bb917d718ac5db4b6d8aee15d42b88559087a2e62249cb9d0c562e7a23cc4790aee15d42b8844d08aa308420f842b1a1a2fac07c8059092653a420444798a2e146ca898c2516da11543cb85bd0aee15cc2ba857114b211e403887e719021e9c4f594e30dfa01cc2048bee88f315cc2b8951314b230945b682170a021e5c10082090d6a11e409384ab09aa05e4397881f178a44fca588375287e2d5223cd51329fe30945b680b50896086410b8478984b544c2bb85730ae2083c10885911742309423cc47929c6121289fc6bf0402082435a913e88f31b5423c84fe984b544c2bb85730ae216445d0821109d22f3e047848496db544c5e793730a8214043cb8573040208242b8851709aa146c52c8bc50c562f1c2b58c8b154a2db4612817b06ea54561bd914d16a930962b985710e5645dc9038b8497df309421580f917dd2f3ea8a951329fe0fe43cb85770ae615bc2b88455097a2f3c614851712c22e84a8284412a2e13fc8978043136e2ff407c89eaaa2f13c423d8228aa2b1e5c25e879718a7135462955138f2e15dc2b885590abe10f4a88cbad2a1318ac5d55507802e009c0a452eb80264baaa82c6410b6953fe22187970aee15cc2b8843f17421594a7ecba50c562e9aa7dc04701a5000e2bb8573000553de68e8c2d0f7a3512a77c2d3288d2f5e60184cd17ad53a63e887b48f7b00e469487bd07fd538e2bb85730aea15c45da840f1741536637b9326a9a300740a454cd859a1e2221bc75304d1000e3da86fd0f821e9c21b800307fd34a62bb8573299932f60f492b489231ea43e78607092130462bb85730b8e10d23e9c07b0e321f4a3cbd4d1182215dc2b887970f6a1f4407e84928f2f534460887971a5215dc2ba8cbca9a31e5c2148d28a99b028421b4cbd883632f2a65c11f005552ce1be934c9a7b145c5cb4cbd9a7a326602c84088f2f32f464c85c10aee15c460594b30f521f3c24982fd0f2d53263e8874ca96715dc2b894b2997b0a2c608803301fa532403d8057050632f2a64c5770ae2531638987d109250c1630883048a6b14d425584a70c824b42041c083236152fe016807aa97b0a240cc54218836508290cc23f24314b761248594a22b0f4c356461fa22a09f21d1c3a325b9186e30f861b0dbd52ee25c8f569ef712f47bd4e95899e135474a54b3981652b42485127a24e0e6a938c6e30cba49c48938684a95b1f443d554ab8c2a184c36f54a78cb615243414cf1827e051c9064cef99e233bc114515f826a141c0bd915f09c9527e81e9049097a406aa4ec63b0a1a1952a4cc40f22e6525610f8484a28731cc8a18c6a8b1b053c28694c480ff1bc403f4081881e4bc203fc23d091e1632000c081000201faa49c5d3089552369a2802b241a018417442eb84b20baaa41c15b032552065fa85f0a8fb0fe41fa85ad0be21182a39c617094951c64fb82f9162151ae2b393bea8c72bbca3d8b90a8bb159c122945b8a3a1652a2cc351068e186418e4a7d8ba217c2304ca7d0c11513637886e717252a3e2a88543151d2a9e2a88543154d01de0178076a283150c8a053ef8bb24fba9ecc1e927b14c662f19318a42708d49094fe18dd63f82a25c665297550fe32195288cef190c33b543986f6534292dc5fb24b5183e321860ea74f19ac9d345638cca158aa1bc645293d18860b08620a5ef19b497b52e587a24b92292c5730a4916a612a85a897bf0aec5ef542ba66e1182a13c6ed0b11200e3e78802a84311348a2541d92b6126c4b3541990663e9c26584b11df53f7e8a3830d1fbd504e2448a38a7cb469c2314be18b822f82748ce9127ca3a62748c4bd09aa3a429fcc30923e5469637893f90b1517f609a85fc96c308cc09a91a4950b2a145b04ca9814a32a2a07c4b5098e441aa06c4cd098a12cc77c4a65871e29929feca8715d94fee26784b71c1d1c1e02d8706a3eb44ac8fa53f79d6a3b1425e8ebca7e30d4496c8348a7d34fa426a84bf20854fa681084c12031367e9f48d9b1b3e12f46d253e9a7d2135425f8e0ea7d337f42608df4a7cb12fc7bf53d9808a0fca9ebc7bd08714f367ab8e8d09823d7a9e4c49b026a3bba9ddce9302e23cda999c03126654e6676f817120354606895819aa2071f9c0199180a15f)) (q (ReplayFast.packedGroup 6 0x193c96e85410d6605041ba879786f2494c5a846b38ae615d41d883c3076e2a8488d8b6882831a140a0880c8c9f15d42b98bb716fa2ee409186270d7e080435a8b2d0c9e20843d187ed07860edc55093a716d114e601381230c2e1b1c362847a892711240918617004e1b1c36285730aea15c45da847b881e111a224c1230c2e009c36386c3087a11fc23d875e888f2eec242412f88f216d4223853c804f04bc24986b3247214e4097844909261acc3cb81230c4e25d436789710b3208341248b2f258e14ec30b91b3004e4eaa597c6bf0ae6080410486b50aea2cb49a78a50965b15cc2ba8b7d06fa29424bac49312e2164c2cc8211083e12124b8c6b30aca124a3cbc5730aea1404289859b0b2609242ad8a508d67124c3a18493025e14e424993a90892124c09785730aea2ee45be92652306294229cc5730aea4ea45504493825e048c24986b30a711e0630a8617278114e62ba85710ae62ed421e8bcd0a711ace2a084490246124c09785750ae22efc2b98bb50c4e18cc30b843d2452158492c8b2d15462dac1de927105262bf2249c5730ae215d40978bb50246157c2b985710aea2ed4332843d299e185c29c447d837e19c41d54449889204bc5de4449825e15cc2ba93a9176d08861e18220825f04bc1088449092611f42b7c5730ae22f12249c449025e087c2b985710ade258c4b0840f0d66140424946b38ae215cc091812f089215bc20780e713d60844359851b165e4d2c04d933c8d67048c31386bf0ae6080410486b50ae229643598b5506f603f4a5046b398ce4dcc1c2914c8adf04bc108847d8a2e166a224c449087a4a92224c6d5025e087c23e84ff0246185c10c92310c6508862aa92b7244104be2078bce824704bc091822129ca11241108123025e1e5c36286c30ade1654106820f0a7a13f420d8c528adf048c2ac822089471b1c36294988893088409185770aea11249d48b9c88930884091812f0f2e15dc2ba84490c56128c2c9859b0ab608448948b9e89471e5c3158221024615dc2ba86f717dd11261108123025e1b1ca724221824604bc3cb82210892314c251808f0ebd128e2b7822101d615d42b886b3081e255425183fb0822047c015814514a62ef42b7822101d615d42b886b3081e255425183fb0822047c01580450f2e04bc091844918a618b428994f68adf04bc091822109460fec073856f0d661e5c21180fd17ad1ace1108797025e048c2248c530aea15c423f84810daa087c8b9932b177e18ac5de44a38f2e04bc091844918a608844ba8797025e048c2248c53044214e42a08c43025a15d42b883f7081e255423c847b18de2a8c95f85750ae2255410092590ebe2dac36a93ab0d661e02224c4a308521122251c12f0246088421e841b08fe120436a821f01d603bc8b9822107ea048c2ba857112aa4eac2518401005515be2ba857110ba2794207849d12e111263cb812f0246088421e85750ae214e422d8449180612cc2b78bfc9807088409785750ae2300c2b7c41b284203e459789e4889330a42598c2c8443112420d85770ae204bc09185751732251c4a482211a1a15cc23c8d19093a16d42e2856f1a66300c68e8d448adf048c3cb8221098a34842b78c069a4315dc2b8812f024615d45cc8947129211246868797098a11e468c849d0b6a171420d85732226352469b8d1d80b210243da87c1086915be2b885770abe15bc5d64d198a7e085c20d84f8837306e40154d0d8aee15c44a489470aea2e640918d0d093a110c2da4d0d8246112420d85770ae225244a38575173204bc27b84432a091126091812f0f2e1124629cc53099213142598d210a663462629cd1d097a133c6b285331ae511262bb85710f2e1124a88456f8aee15c4a8444498aea15c42bb8b99024611244a38949093a30842da44498aee15c43cb8123128e252423c8d0d0a6d08863cb812f024610a42bb85711292251c2ba8b990ade108c9988c5309f213dc6218217041e08840b095050a7e112402e4c538126048c2bb8571266215d45cc849d1292251c6298217225e444c29e84490b694cc62bb85711292251c23c51138ae215dc3cb8d0daa22157c0914c538f2e04bc09184290aea15c42bb8b991292251c27e9505175618ac5d68c218886157c2f7846092e34eac23f84470b6911ee10c847b0a7d048e09785770ae615d42b8812312e22ed45d094e3165f13e427b821f0daa12124b8c5730aea25c45db85750ae630844b88bb90c561e5a4b8cc21025e1e5c4b8840f165d30860978ba297d7144c6104123825e15cc2ba812318a62fac5d18bb897d715d4629857317d61e5a629c12f02461e5c4b8840f165e04bc0918ba38dee15942c94b3385fe2e8a4b8c5770ae625c410782110492091427e86d5090a2dd45d28a49153604d42898d0c92e3166c36286c70dee13f4a4a8b2e824704bc2b885730aee2e84a718575176a25841fd93cb0926048c89784ab0802444c2164493a2e61b54320847f087e16d2097c5770ae615c4097849312e22e842418b329887310c6298d18988712f4621513f88fe120436a8bbb843e13fa4b8c12f227e25c420f897588fe120436782190a7d25c689f812f083e11fc097913f083e4abc2af913f092604bc3cb857112e2107c2ba85711776120c596914505ee27924b8c3fb093a4eac4b8862b12e94cae2af92ae9887) (q (ReplayFast.packedGroup 6 0x518ca38947b28352fa680c84b320412f5e77284c51dc12f3e5e78eff09923c125e7c4cb09aa443a5e2c2a505422ef62ee83aa9777177c23045e9858e17a25cfc5d5173d2ee69d28346976f45447cb4ba787ee058427d84a10b692e965d28ba71e020cfc8414ba7868a0d047674ba59f0a3d241a18e9284a70e3c60d8252973f48cc15180af05d129362458a4c973b0394174458b8466151c2c54b9b8baa4e8a5bec3b1057e4f725bac64525452dce2999372857b413c15e8e5a96d705dc91645a180ae16825b4c27505d12d561bb929096a30e3c16a8ab4969b46843b0874904d1027e16a809e966715f49434b2f8c3a0c72596c0bb24ed297e5bf8a5e95e7010ca654ab1842e0eaa0d6c66b03590af615e8fcc9533189c35440a3854202bc0514a599d8612fc80f48e18b762382523d3e927ed28f69b98c66860b045c1824a2f88c6524c23449f185a238a24f3d37326960d224edcab125cd25d606d84fb0452047c9964971a03640f425f8ebe91c300dc1678c768abb157484742eb84b60baa410c30b06d51fb636783aa8fcb14743edc09b03311c1ea0587508c930ddc50d456f846e08ec4c542b58ade0ad4691456f9aba089c2bc857d042a15bc228844f186235f42128d75021203ec30389e70a0627c22b7cd4b0ade35f420d8d391aba11b42bc857d0afe181c4108b9a8adf117420d8d391aba11b411385790afa08542bf8c31021210a42128c091aea03e432442b5856a32443ed8d7f068a32e462e84bf1ad109461288706856b1f94691841b1a721f9469182b51aba11446a5856f0afa15fc2368af3056a1f9469184511a96357423685790afe1fb4410cba9084a140c6ba47ed9aba1fb43038d7c8fdb1f94691845d05691f962e0803f0ade4d6215ac2b518121fb43f28d228fdb0ad42148c088fcb1f6c6bf8cb91ad212c42158d748fb7135425e8c5d197e35a23cbd2a90fcd19264ee850313b10ad661880370ade03dc15a8d4b014202fc3cb8648856b33e466682b50b8216ec691844f1af91e5e2be857f00ae01648e046bf88da26a22b7c6bf0ade1e5c3f28c090fb6348c2e086db044e15f42bf92ed05d2483c69c8059280203f46ae47e58fca108c69c47e58fb6348c1608c311aba0b0c6be84571a9611b460587a70dfa44c41438cb68fb715bc22e86be8f2f0aac6664781a7ae302a35fc2c1186115be1618d7c8abb435425e90cc8ab72fa413242218a922052104c54b2561048e3f287da81070d0c67440278aee048c01385730442020c2ba8d3c824708842808083004e048c31386bf0aee080410486b50aea156428b851d16e62e74523837d12e24d343288a99025a208412281b503e61e8c5cd83b11169112628b851d0891088604180270246189c35d85770ae6081410086b50aea156c5cb8b750aba15042b78ba7174a159c54d83c3044223840a08a49025a0dd40ae91d48adf1594041455d8aee009c2b9808316ea16541258b3313b5156e041855d0ab6009c09186bb0aee081410086b50aea15bc3c08b730f2e2a622aec55d277d1e5e5cf86270aaa08841e18a47173a183c0a0837916991e0609186130c2e185404184fb042e49522b7c0830ade156e37b855b0b2511265b98b9f148e088454c41bd8ab644d2041c027024615dc2b985750ae22e845cc89471292112404184130846107c0de8a4b0f0206e40a291948f0315dc2b88027024611242ba8b990106107c0de8a4b02ba1e5c27d8947129254142b98ba108f21e023cbc5710aee009c0918083083625244a385731742185c2da8c210c6506f62bb8571037a2a723c0c4430a7d06f62bb8571175615d45cc86270d7e080410486b5026a25c428983750f2e31645a78331229906e60de81b8810715c4013857708922a742ba8b990246189c35f820104121ad404186170c26319c1c48975169d020e2b880270aee112454e8949128e15d45cc85731742048c3f68781145e05741c484f90d8a18cc20086cd093e16d42af84430bde111429e84670d5600ac19b8083289128be2bb85710aea2e649698b4f153a189c35f820104121ad44baca4b0f2e2eac4b8c1350a264d323c0c5750ae215dc5cc86270d7e080410486b50f011fb62b880270aee112454e85751732048c31386bf0402082435a87ed0f03140428d8bab149604d43c047ed885a026c01385770ae211242ba8b9925a62d3c52587970aee15c45258a9d026a2fac5d5479786f62eaa224c0270aee15cc2b88ba10ac211220cac24103291e06a598b768c9f0d0419783aa889315c42bb8027128e048c2b98ba10f02252497b85b4888f4af43424027888e1124013812325821a54319447b88f6147a223c0270c9e111a29ccfdf2299111e01385390f2e15cc2b88575176a0dd436386c5081e47242238a5926e654523cbc539004e1b1c36281230c4e1afc2b9820104121ad42ba85710f2e2ed420784a3239212142808a5901ce528407e89ea8f2f009c327c6f7089215be31981228a7314e42b98575176d14e62b780270a2e128a249c24b0b29112601386c70d8a048c31386190c2e112424986f70a72140423d864e8d671acc1be8379145d1ace51e837b1689193e36286bf0ae6080435a857517722df45db86b3189a15d42b98b7d06ea1e5c5964539804e124c37b84490246186436286270d7615cc10086b50aea14e45dc8b7d176e) (ReplayFast.packedGroup 6 0x23ca48bc2ff0bc924462809199101b1414870458b87ee140406d86d507f20fec27c821f090e085c366853f12220f7431a8fb70a8240f484791a522e620344b98969129e25f44bc89170ae2196c24487fd0fee162a406c22d07ee0fe424383dd0a2a0dec4b1894912de25dc2b981a70bea196c8bd874501be1e6c40688f2a34b0fd41fc887d10ea08cc23285e3234a2202441c50f110546661fa83f7233144de17f82f7226d43361fa83f7219949562b38956a44314144b951fd8a06141c43e48a78ace229a8ccc09b085944de0ff88eea1c3141c44150cd812e10b284dc51310f9423e28080db0d8a0fdc1fd949109f120360ff948b101a0efc47249118a020fdc1fd8fb718ce21b42898910a07b14047db903d1106143c2b2887ca07b144c288856512e53f7e11881a703a13ede1fb83fb21a93da606d8f6389f21b14a484d49859e3d225f8c3f507f62fc46a484bb09a242aa6bfcf79097a3e125f8c3f507f63b7c77b84b71df92dc62e0949a965b12f47bc4763897a3eda183c117071e0c1c3b19192956306cc1d34847908e23161458b6e915f093c01b80a124f1201e1f385e4801316e42e385e71002201c3d887ad00120ffa423cab107ee0fe464f8f691ec63dc423688c51ad224e4457884705ee2362558c05507ea0fe484d83f7211e428c23f846d11891c7601885bb0e3a09924a0c08f243924f61619496926b0c241b6836b0d9a2ac2496c5b90fcd24ae59685e4922f17dc2fa894f1ad223e2481c3f507f20fec84d84bd21c123ae9ff807c84e7170c13948c398fa2fc4605489787ea0fec7d390b710e73c0425f91048fff1b3435347d99226319c4af474187ba0f7c47345e5918624d42b8903d0bca25040ff88eb07be0fd41fc89391256037c48b87ff1262225c11992710fb2119449680bb1f9a240c3a08872926335f401283f50ad6033c51747d98fb21fbc49e47ff8bca2504012903d127235f449888c3126a0fd42a085470ffe28ba49ec5e5128235f449888c3126a24f42a188288fb340f449c891703fe23ac49580df118624d42b883df0fb21c2c0a78872922f17944a08d7d126240f40cf81a70356225c48b856b07a24ce23ecc7e30fb217944a0903d127235f449881ff11d624ac06f88c3126a03d41ef816b012e2dbc280893d219a1bb424d91410a862dc448b9271227246b444b919907ea0fec10181530a5e11b487885b71ae7380441d90a092730fdc1fc914492070fdc1fd8c671f9a240a461d03d0bca499c4a048538a0250623ffc0cf112d179649c85ad0ce60fd41fc85e5112e3f7c06791e68f1b159ca3e45e59ae607fc47583df127a43343718d7f10a624d42f291370ffe1e3493988c2a26f15cc2bb8931275224aa2f2c853126a17941168873226e24b48eac15d23f944de49e86e31afe07fc47583df219a0fec1fc891724b246bc49845e59ae60fec1fc891724b224c40d3893d0dc643340ff88eb07be35fc2b986c110a624d42f2873f226e46bc496513782960fdc1fd8c6723fa240e481814d10e535ce1fc83fb0cba35ca429cd7f127a1b8c86681ff11d60f7c1fc83fb0ae208cc2a988530b121fbc3fb87fd269235ca6bfc1ff11d60fdc1fc85f30bf611fc49548538a1214544968fcd10e517960ff88eb07ee0fe406b80df10a6451449541ff9afe48844a081ff226e24e46b4892b0b5a0fdc1fc88c307aa17c42f2906520da11b483b41ffa26e35fc910894112721b946b4892b0bea15dc44b85ad07ea0fe41fd92591262196c2a688c30be2179496d882708ca02eca4381ff0e8a433449e5137a44235fc4a08897078a230a894d129226e22aa6bfcd7f2442225c92a89350a8e08cc8ea8d69125649c62f18939234b17d424491a4a4ab499c81e51d5a07a499c8ea80bb126a488444b855104660fd41fc84610abe24c492a939b22ee1fc4414893ca4ab40f407288c32442225c1dc8917011e0ba4136809925423eb4a6b88731206207449e5221991e40f28fec3f707f6146427c51e78be2119243dc87b24b221ba8eac3f507f211923a0c741253147264858c6712ad47064258c6710b14686376944f0b0a20fc2848fcd10b146563be9312a2e745cc4b986f112f145ce37586ed12dd44de89b8976a2a3122c247894c911f223c633889aa26f151c4b55129a25215342a98962a253228c2a2889ea22715542a788a2a1ab057427c50cd87ee0fec31e863b1206319c496503d92723f7e42982fd11853f361fb83fb1dc3057428d84f89aff24c46bec3f907f6199489b4d758ac235126b4c6011ad135ce48b865b24b224c26b4c3f707f203c42434d65842e083c0f94d5d87ea0fec6a5d101216612f48864d4987ea0fec88090b3097e3bf26a2c1b5258d34f6645866706621aa269cc241028607ca699c5e308c1348e32d91dd0dc618ac3f191e69a4306bc09f81f291af18ac28988d683fb07f41a84d1d876e4aca68cd4ad0929343630d84aa99d3428c87c84d51de13336119854723f9310677a84bf21e522d662088b4996f0c741a345cf8b9e174436f4c918a2a05341bd930898ef185c1a74c5da34616d42ea82e698b30c241ea4c538d861892626c5cf0baa4872621cf4905823992618c9b128062c2a616d1a705c930a609491469837157c89a4c098c2e12aa603cf33058640e2601d3c725c12ff6a288a1a97df26fc28980c297d7)))) (q (q (ReplayFast.packedGroup 6 0x216c0ff9349127223c42fd894487371cc406b88dd07ee0fec455839b18ce257c3c68977228235d44b5439b81ae1cc4455839b0bef1e344bb439b8736035c39888ab0cbe237447783db0ae21bb42fb896b0a8645044af88630fde1d1436089511ad221e2360c5fb11f607fc1d988e48737035c39888ab1aea0e6a2fbc0d70e6235d4455439b81ae244c39888ab11ba1e8c4bb896b07361bac4bd439b91ee23ec2fb81ab0ae6197c47783db01b61b043fe87930fbe0e6c476829312be145c42348f791de35a40ff895106f223dc3cd83e9046e517444248f78ae6197c1ed87450bea25ea3d1c0d712d615cc48987311156197c46e88ef07b61bb42a1914112be218c3f787fb0e8a21e43d181ff06f21e9243cc5f711f5218e41482391f9a221232fc3f907f6196432f8c6f12d51cc62f288dd01ae21e439889770466036c37688f70b121fbc3fd87a310c619641fc83fb0cbe25ac29f87f122ee0ed490487a5240e22141ba812d01364732431c78b0dda15c447781a507b61d142fb88fb03fe0ed43d2837907360dd44898291255517de2fb897a8e63237406b887910c61cc437785e490c70fe41fd86590cbe54944b5473191ba0f6c06b887911ee23bc1fb83f907f61cc44a88d69275223ec4bd913f1ed225ac2fb886312bd1cc606b887912f615dc46e83db01ae21e447b88ef01b60fdc1fd85f50d821ff4398879928fa15644b5881512be319c8ea8913110a0dec48b8aae91f314748cc48f787f20fec2a0854b0aa225ac47b897690f3155443c48f7a58e14dc10688d98d86166243cc5b101ae18cc46e887907ea0ef431583fb1daa070c452c38d07a921e632e88dd0dc60ef43158685105e1cec09692070bc9035e6be80d690c745fc40a45fd8dde0df42fe40d781ae21261fa83f90aca488423140d791ba0fdc1fc83fb22e6035c4b789672282150c4ad8c67121e212443181ff11ee17ec89f894c90c7036c1bc916d07662362424c3f707f645044ad8c67121e18f432f85710a860f6c06d83f910f21d1445287ef105208f489f893110c5035e06b85e505f6233206bd17307b623741fb83fb0ae6197c06b909b207a1ff43cc88491256242c63389570936082447c492b8ae645cc81e88dd21361ff43ef87450e52036c476895711f23f3443e837b029a2aba47cc8a30b6216b4498885f05fa2342476c49b29e921266b48939211e23ca06bd17311ba036c06b8849127223e42fa85f711da45042a181ff12e60de4a03920a91f345cc06b884911f2122449c865f0ae60f6c46e80db0a8616143f787451262220c11980db0b0a1fc48bb83f507f252bc2f1892b08c923e649c83db11ba036c8a089730c7a21e449888989093197c2b983db11ba0fdc1fc83fb2282150c42c89690c7a21243a287ef2342122489f8856909317d42fb88571ad2212206bc1ab0cbe0f6c11e848f252e23742b9913701b601fc3fd87ef047a0fdc1fd88f9240a1d1431a84ff02961cfc06b80d912f148162fa85f712f325cc6b4888e91f3036c03f87ef0c7a1d142fa85f711f20bfc0ff48f987ee0fe41fd913f11d9237646e920511f123764bc85b10b5a07fc17d88dca4e7036c4064ed788da3b5a938c3f507f6428426a90f2a4ab3bd425e8eda9daf0fd41fb8ee9097a3b5a773c3f707f20fec7758eef08da3b9a739c4d51ce607a4775524ba3aa0522910c025003248e493380d2a42b023c5ce52058b6216b446e82ed0bc947f611c9424a3bb023c23f51c9a42a509a477c3f707f618ec47750e187f20fec3a293490cb643828e0c14f275d46962d885ad07ee0fec31d863d10ee319c436511981ca2da2866c81b0c99426e1fb83fb0c7618f48e44f698aea15cc4a94b5786fa2d5a4a7c0d901ae253a43dc3f907f621ea4bec3bd240925ce1fb83fb120a319c4a1496987ee0fec8e0495da4b224a248bc3f707f6053c0a687d892231bb406d83f707f619449c888ef8c7a1f62447c3f707f6239c63388ee91070fdc1fd863b0c7a223a406d20b0bc9162e1be85e481b7220c28083f707f6203427c820f0b16036c362859721352036406858b0a024b7448b92211221245e28189119222226c406858b0a0216c41fc83fb1ed2255c12485970bca1b8436186f70462257429b895f0c66254c1e185550c56503ca854911901a24440a185030b1616c41fa83fb0a0a214c4b991cf0c6524464068f6928ba255a406c5b10b5a20349388876914f220417f883e8b17162c28088a7122225bc866891710bd244688c85031221229e2c5911923fa24422c5d1191222162c05d8541234a229c2ac856512d217944be81a7046247741e1924aa34b44642828910a23314041fb83fb09f2087c06d86d507ea10b4143809905d24462488c5e5234a49cc4889254a4e749cc4af8f690aca255a939d1a524e624444ab527391360f0c37485ad0b62469443b82370a82140401483f500320fec0a481351f4e542c2ac8952a4e3144c4ae51a58a024334821c95b226e21625f4cbe9099212c48214fb78c220c1a2c5c58b110714042818f691f6e14444414f698a1e2572488c5810b6216b48fe851110ed162e8d289110a0246647b4895d0b16229a7b4c5010b6216b41fb83fb0a263da443b51a58a0248844ab909b9f6e426c4b9517b87b20f7c0ff88f2a1c3258c92c8920a11f0bdc42f503d8bea17dc4a7c9491ad2) (ReplayFast.packedGroup 6 0x11bc236874501ae23741fc83fb0f26246492c81908f270fdc1fc91dc8e8b16c431980db00520fd400c83fb0e8a1e4c25b8d5d07b6476a3c9c0db005200641fd9107220a13441ed8efa8e8b16c431980db005200641fd84cf097a13546ae83db1df111be1fb83fb08de133c25e90ce88df0fdc1fd90d1096e435a0c8c8590936251202fd47d0e62035c46e85410ace017c31584bd09aa24a44bb81b3079a06444428241028607bc0678896832323bc06d83f707f608e448b88290fe61cb43ee817b09ca0dec3ec405f8ace1cc436085b10c66237406d83f707f20fec02f910521a211b423781910a3e137c89f897312a225243c98874832300f409683fb01b644140e185ad07ea0fe40b587451c1e064452391e707f607b4403907c8e8b0fdc1fd90d100b21d1473f845f221216e407e883a8e8b0284238c0f919a111be39883f70b6218cc1fd805f21a235b406d9105038615842b385410d820fd41fc8efb03d239fc23280a10072178c238816b031a383c07c805919a1017e2b085670e621b042d8863311ba12fc02f888909361e6202fc5670a820fd41fb83f908da34ec77481e903d6119483385e300be25ac2f283c11199017e23780270a52126c3a288ef12ee257c376805f10c51d1601380db0dc6529c41788270fee1d14406909a8e631cc4a3e856128fa1cc436085b10c6623741fa83f707f6222c315896b0ace25dc447908d08da254449c889790ca123c4bd488f8c5615041fb83f907f6130424d895f227e1d1c76b8950911716c431983f507f642c4398947d07f20fdc84a88890936159c3ccc8dd0f3221664a88973128625243c98fcd10e91e661fb83f907f624e489f88590f32255a444c3f707f20fec4a28567127244fc4b1885b0f33123ca0e47318d8216c431988dd07ea0fdc1fc83fb0e621e64444888b0c5622ac4de854b215a424424d846d12be44fc4a8488b87ea0fec85c90b10a46227c2aa89bc911316c431980d711ba0fd4494891f0c56152485c47998b6218cc06b88dd07ea0fdc1fc83fb24b24abc49489190c564252398c5b10c66035c46e80db00520fd400c83f907f61cc485890ab0c5624a445592590ada14740a48885026a3b72398c5b10c66035c1fa83f707f20fec39890950f3215b492c8919124221e649c87a3909e123c492479981b60fd42d886330e6242dc1fc83f7212a035c46e8029003215643bc87a30936227c28e81490f3221ea3d1c0db07ea42dc2d880290b5a006444d851d029221dc3ccc1351dc91de61fb83f907f6137c89f91d512e6254444c8b3d10e91cc636085b10c66035c46e802900320fdc1fc83fb0c561304494925912d615b424d895f227e47544a881491dad1b062d8863301ae237401483f500320fe41fd87312132427c31584b9098224a43608ed924b225ac24d895f0e8e492c2b6474787ee0fec633891301b6159c0a18977110a218c11c891706f6485a398c5b10c660fe41fd87470e62439425b86c10ac216c431983fb07f21cc487284b70d821d1c2b385b10c660fe4398874707f6439425b86c1097e3bb40f5906f03d20fdc8608d4d01b643a41fa84650bc611c40c78807206111c601388dd07ee0fe41fd851f18ce44fc3bc86e30f32426c4b1847112911e6646e86e30f3221b44848239294e462c414479991ba1b8c01380d70c7a1e4c43a887b08e311c450294a68f2718f43c9477981b625dc44289130dda08e450347318e8e16c431988dd01b60fdc1fc83fb0c5618b42678903097a135436090bf1dd6159c398814312ee4c8c442851f0f4e137c63388630dfa244c3f9916b23291d1e2d8863301b600a400c83f907f61d1c3cc84cf120612f426a86c10ef23baa3ccc7470b6218cc06d802900320fe41fd90e521d212dc25f86c11dda1de61ed856c8e8f16c431980d711ba00a400c83f907f6496449488930c56155487590e50ab212fc4908eed046605247e6891b0c7644e2398c3f907f612f473946c187ea0fe41fd909d21c612f487545858dda161232fc3f507f20fec84b84bd21b10f6e28e8148873718f41bc8650871f06cc1e88d3885530fdc1fd891b18ce23fa0fdc6cd0d51035e06b81fb0f1a07ec46e839b0dc61cc406d88830bca0edc154886706fa08dc3bc88d28553035c2d886330552036c28e889685530e6c2f283b711ba18ac2d880d70c660e34014801902920f5406d851d210507ee154873111ba0e6c451862b22261b8c32e838f11120eec959868503f6449a1c7c73111ba0e6c451865f03fe222c149888885530e6c3a38d450552258c2a483da85531d1c6a288dd073616c406b8633071a00a401285ad07ea0fe41fd862b0a9e197c8ed86c103fe0c7415490051fce0e3c84381e708c51e4e1bd92fc8e8f15042b088dd07360f6c2f2865f8cba08fc68e43db8736237432f86c10cba0f6c4b1890b0ae625bc84d86e301b640f43a3881b1f9a234c1bd887c8cbf1b041cd88dd01b6197c4ab909b12c6242c110c8ed0246088232fc39b11ba197432f88c907764acc11f85e48d830fdc1fd8c671ed223741cd86e30cba0f6c36089572136258c11087990ffa40f44b746c18736237431583f707f6319c1a986e30cba197c4a981ab11920eec9598685047e209c0ff878b24da223a32fcf69073623748a0865f0776233232fd1410c7618ac371865d25661a1411e823f104e)) (q (ReplayFast.packedGroup 6 0x1bb441491e3047a210a06fc20901be007c6be80d709360642104c25105b5063e00f8d7d01ae247c437849b1f9a246a06fc7f122ee1fbc3f187f3003e35f402f80d711ba037c4908893123e21bc37681a704123f3429786b7123606a40c784d5262217941df88ba81bf037c16dc83f0bca0bfc44040df81be09467e69042840f0f3c01285ad273e4fe413a82a48353206c46e80db0c9905460a8887c81bf1fbc3f187670fe61f7400f8d7d00be237406d863b09ca081c0aa80df10fa228c4b1890b04121ae402f801f079e0e1c9cf93f904da0a4416d827511e5037e00f8d7d01ae037c0c8c1910bca0bfc4b340df81be1fcc06d87dd11ba18ec27282030fde1f8c29785310b96063c316815302aa138c0d480db004a00641fd88c521da3de423680d30f02028473e41a988560fec0d48e01006623aa0d4c01f079e16b423681a91096215c1848d69259906a600f83f707f2123c8a88481121e0864a6b418f8c4e237437680db0fba18ec272814b09c6137c40d87d500be0fd41fb83f907f642ac26c851f025a49c4236865506ea10ac0c982110902454442b40df81b61fcc46e863b0dda433202fc849003f037c02f801f07b625da02fc0df035222ac00f8977031e017c2d8863300520fd400c91d5110a052409a92551dcd06a600f85f701bf037c46e862b00be16c431980db0351037e06f88dd0c561b8c00f818f0aee017c2d8863301ae0fdc1fc83fb124245ec84d925912c6529c865882721c211cc86f40df87f20fd406f85411a6506461fc83fb10b6496442740df91ba18ac02f85b10c66036c06f819103530f6c28b90f88323237431586e3003e063c2bb80d701b60fe41fd892122f6426c92c89630cb61a1441688271036438446985fb06ea23cc0ff837906fa242c43e830904ea47aa06fc0df003e16c42d685e5078223420a8cfcd12ad037e2d8863311ba18ac23785170a3a064200fc05f0b6218cc46e80db07ee0fec2c086ed02a212442a785850fe2204400f8c6703521adc06f86850d060e1c28f846e8353036c46e805f0922153c2c287f310360544376864c81bf0fdc1fd8c6701ae237431a86b70c761a14341891b08de0c24929851e803f036c46e805f0922153c2c287f31036035c00f80df11fd007e06d88dd00be12442a785850fe6206c00f80df8c7a1014469401f87f60fe492c80db11ba017c248854f0b0a1fc440881510dda242432d8685003e07fc1e088b6803f16c4319815111ba1bb424880db00be153c2c287f11022529c32d87ef0f8e1fcc3ea87f70ff6063c2bb801f07d60fdc1fd874104fa239c2fd80df250a496c3fe8433086218d431d86370c72241c7e684ff10da052c11c873f0a5606a426b84db1f7216e401e82508923054446e80db00be0fec1fc80d7125249644b585430b0a1fcc40d89110b6218cc1fb84051226319ca81895e880b0de42f2415191ba1bb42c0818f0aee017c06b80db07ea0fdc1fc83fb0c5618b4314892911de49644b585430b0a1fcc3fb87dd0cbe10c40a8891307ba23b44af8405097a14a484584730ff910161fd83f901ae24a492c818f00be16c431988dd21de49c42b687471dcd05461fd83f9125249644b580db07d60fdc633830912be126c86184e51ffa10140a885a888df036c42388c5059a3e120c7c46f00be16c431980d711ba036c1fa83f907f6124485490f321f212dc25f90fd24aa1574371818f1232252492c8585128a15b43f881e9102211942f194a6831f0fdc1fc83fb090211fc89f8219043e1b3c28f853f031a063c360cc3b0ad915761fb83f907f624a44a89259227e25ac24d895e8923237431589511ad224e447d886505ee25ea237c8dd07b61e343bc43db91f2064602f80d711ba00a400c83f907f60644315892912be221492c878d12d605249e488aa8323017c2d8863300520fd400c83fb215243cc25f84b724aa43f42b3814880bf16c431988dd0d821cc402f81910e0211bc248855907b611b43bc88f901ae23743a2889f12d6157443d47458b6223742d6849b12be226c43b855da4ca17921edc4bf01b600a41fa801907ee0fec2ae83db1dd11246398846f097e1c040c8805f0d8216c431980d711ba00a400c83f707f20fec2b692591126248443c891908da3ba40a48fcd15c2246a237c7010322017c36085b10c66035c1fb83f907f64344236846f0ada49644908919228a1e8a237c8dd08de1cc41fb87010b6218cc1fd90d10d8211b406d910500be06443bc851d07f600a400c81491df600f42c088dd0dc60fdc868846d1ada150406b85590f26196c3a285310fc6209ca53849123191e4e44f813510f51d16371802707ee0fe40d3865b1132219c441889b08fe4c842f98caa88df0fdc38085b10c660fec86886c108da064402f80d711ba0fe449488ab24b215b44b581a708dd1c0602f88dd0c5622ac1fd83f901ae24a492c896b034e06442b6873109aa12f436085b10c66036c01483f500320fdc237846d1dce0f6c2ae446f9156009c1fb83f90ef225444af8d69228a120423f88fb10ca035436383df045e460c44289170e01064602f87310d8216c431988dd004a0fd41fb83f907f611bc23687450f26064431584bd09aa254477c8463228a4ad20c8c05f0e6216c431987450f260fec0c891068f27035c1fc83fb2252444c4ae41918e62017c36085b10c66) (q (ReplayFast.packedGroup 6 0x5fc011801701e2221a105c25d04b6035c8f9817f092222520bfc17f04ba096c06b91f30046005c105884509b203c2105c14b24ce035a0bfc0d905e603d412e825b01ae47cc48a8023002e034c0bf88be8297052c23b82ad055611d20a5c181119e060411082930ae2097412d80d723e603641ef825704b222fc4438491047e1bd40d28f8f1f820b5c0a5820b0f420fa41ba82eb81320a3a149c0d909ae22fa110c18104ba096c06b91f31171060606c82ed05e224da0bfc3b90861035e110818101ae136c23b80d902fe0a4c2aa889082ff16bc23b85f108e6095c12d817e844311cc23b822105b34e5c23b418181ae11dc06c818105da24520c0c47308ee036412d82931fb20b640c08fda85b3096c12b847708e6036414982c31e25060622f843081af11dc06c82ed04b611cc23b825704b2138c06b82eb08e611dc12b825b030205fe0bf8f1283030b5406c40d784ba096c1d381b30176225426d80d7125e15341ac8901041a067c1d486c30cb211cc06c83df04b2117c2cc8fed1fb23e74499835b05b21b9c0c044e388e610c423b447389b611dc12e825b07820f142398ab11129136e23b80d905da24fa23bc8bf08ee036226bc2f3108911de17a88d488eb036412b825904b63c4c16a8f0887f3009c681435984ba096412d83a9074e1b34a6942eb9f1e3c2415b8f9e8443033c21840f181a610c206cc3f904420364a8e84d701e2122c43040d987f20364a8e886110a20bec42240d987f203649a286d525be240411080d9126e1bc4175825904ae0a3c04d807110e24c0c49d42eb86ea0e2c43895211275036611083f909b60bfc06c414b84ba09640a5835911660e141b540d9871a03c417580d9047a095c12c825b268a0b8c36a85f30d9e086410f92df121a11d41ba8377051e026c43f44758dea0f643d2921928861e842a085010f9a11dc23a8403085e13f429e895912ca18fc0aa852489b70fe417f825d04b2096c9a282e30d9e2d2c49140f181e2252a110c22107f225b4a8e885d05fe24ca26bc22107f203c426d84d710b9136e11083f901e2123c246894689b3214442683b51081135e24488548923124444383b5117112461d983bf112111ce45f893f07762452175c8d5126e0ecc49140f181e21804175422187f24d14363874307f24d1412c825b05c6084436382210b31048e091881484430fe4a8e934504b2096c17182110daa4b7c12e82190d9e0ebc36385f30046005c2cd8501246e156428b80d308e612444468891113a088445444918922247447e8923124e0f7431f86e5235d12462d785f104ae096c71c88cb11c622cc110c63f044111ce12b825b08de38e4463446f8b5e17c2219c41b08c110c612b825b07f6101671582af1e250fee15582c11c850fe645688e905f623d206bc1bf01ad0fde34586b10d110fd631e814d0e5a1df440d817b28721944096931c87d71704a4243db8b7a00cc1aa93df04e50e3e1d583a705b717749bf42a9a93a4e342c642518a164702104c0590b864d8a103c2b126c507fe26884bf207d07367d3883310a621ca0d4c2b30e1106462e49444831f132425990ac82a7131426184af216105462a585550aa22f1a06dce6320ea071c76640d784ba096c33883ae80bf18fc47640298f6232a2012c6cf0d51007e38587350399006646e80190b160fec1fc80d724b200a400c802504722374376805f01b6007c44181511a4d007e06b801f25ca0c0c00c802511ba036c06f80d7003e199c94a91ad116e212c17c85e481bf08e4376863d029a1dfa06bc0290032009411c88dd0dda05ac02f801f01ae036c1fb83fb1126037c6be856b123e150c41487f30e5a206c0a9817b025a2fc428f83d309be359415484ff0c7a1b143668a990ca1054e00c858b11b9037e00c80d7029a053c154402991ba00642f2837d11ba0094376801902d6017c06d83f707f6478c3f9881b2a3e4a340a5807116de147c27f86350ca900962f2805f0049006602f80190bca00964b785b10b5a0bec468401981be237437680db004a007c49c893110ce478c3f9881b0466017c6be8151005200640a491a507ea0fdc1fd91390caa3e9c28f8c6714a9037e00f802501be179404b8fcd11ba1bb449c89311afa017c06d815124161fcc40d952702a6241c95094d682a7017c00f8d7d004a24e449881510bca08fc46e863b2272237431d805f003e35f401289391262054437680df01b649cc3f98153103619541ba85e52a4e081c484415389362374316863b00be007c6be8025127224c40a8809701be03d406d83fb0fe61fbc3ee87d510361f8c47684e309ca19540a5820302a60dd48fb852f025a136441d8e0108da081c48240df804a007c49c893101ea35f402f80d711ba036c1fa83fb1242224c48f886f031e246437691e31f9a025c3f987ef12361f743f1863b09c620ac41a840708da18b46b94025803e35f402f80d711ba0fd41fd80df0ad60094490891f109e21bc0c786ed0a8608f47e690ad1052246c3f9863b035213540a18ef8804b007c06f856b004a16b494782a503fe229c1c7801e81bf007c6be805f01be05460a885430aa2227a0a8c8a30a96258a06fc01f1afa017c46e80db01be06448bd909b10fa217c4518963129e05440d3822f0ae6082448588ed02aa344a104c38700be007c06b8921273e09d490f419181b6) (ReplayFast.packedGroup 6 0xade15b8c00901b0d54182471d819e52e2355c2c30e390ae61138223042a087415c461180b210ca270c4e122d5148e2ea869f0be110ce07e9332857333bc602817118b50ace31885b480fb148c41085410da21b2415986ab00fa12ec25782b9084a0d0c62d42b980fa12dc25d86d110421b242a082b30d56148c1a18c4480fb1b4441086c90a820acc3558523197201f468d84d1057101f62918cb9104201f436886c90a820acc35582b98686315203ec52300fa209c65c9389084e2ffc6a982b9185611446a1846d083234c215cc2270af208542bd80bb038e03e4082899b0a862662159c07d104e148c65c82b30572346c2278d431aa611b420d8d3085732084291869f19720acc683807d0a821b2410e84d118aa34f42bc857b150a150c2a88a8f14d60ecc54142b3904217bc291869f00fa209c368821d097612bc25b82b9101a00842198345023a0eac153882919fe344463a8cd5198618441594829883610946a38d5908da34d2406c4bb096e0ae403e88270a46203420d882918a2312c2368c48905310a41118215009a109467e8148901b12ec25b88210a461a7c03e88270a821b242bc821d0af633fc6228d171a7a2a142448aa685732084291869f00fa1b4410e8cf908ae113c1d68cc319fe311461183310572072c5328cd48a4720842a086d10d9215f42bd857f0d4a2034a49844f0042129c2918d71096e34aa291c4b90a45208603e85790af6054441085430a922ab2410c57b0af20544554854f1549203603e8821101a20a4413c8270a9620b2406cd4f09722032416c5790af615fc54d8551174120a62368829097212bc25b8d3f1af61064695480d9a8632fc406482990521314267880d197e359c69884191a3520a66b88d6f1a7d209e2bc857b0afe2a742a18a9a904320846a98cbf1ac62036269880c904312e46b1480d90522032219c4af096e209c62d407d8866208465c807d2712316c2578c5480fb10cc03e8821066e20ae1118215238a10ac0c94821904210cc41484d309a21094695482998c2133c413c42518892086219938b18c220362628c5a886710cc03e85790afa079c19f8143238a295c61782c11919148e2678d1a886701f42bc84330a4615241e98b0e8a4710cc2bc857b160510ce03e857b07a6201a03ec57b00fa10cc29188078a9e150c5844523843a150403e8433267215ec2a78543060e0be45c444338866148c40688071a0920362bc857d0af62bf424d8b02900f01f4291880d078215242bc857b1709148e2198541042a08740f98cbf1aa510ce03e8541042a08740f98cbf03ea4ce440388211a0e10cc2bc857b16062f1c1e08b84886715e42bf8549175a2c3c4138d4308da34c4219845d1a36130c20f852288671504219482799f2115c66482bb1ad5208610e8541267201f440385790afa15ec2bf88211742126c5cc482180fa08742a09339100e20342bc857b0a9227ac40ac48d178520362bc857d0af62efc24d8bc6900f150c2bd857f060e122c9be43078a9e27ba03ec21d0a8208540f98cbf03ea1b4436486ab08ba1aa41a2880700fa0c1c25b8d1e860f150410a821d03e615e42be81430a3d0ace159830680fb32fc2bc857d1a36359c64485c1007e0ffc20f842b0f5e34c428f8bff0e3201640b5807c900f12bc2618d1a8a47351c2918d668a5b039c91d848489cf18fc96187f909ce18442968c7c8ffb08dc4ea47fb992e27fc1db8a008ff318fca7a47ef8a1e144451547e98a2614445d547e383ca17b23ecc14303311f56332946e80d701ac9da41bf837e19c499784a907551f3605b85df05491f1e187802a8f4b03bc01547a3834e0f0c8e187a30fd205d48fd47a3834e470ca44948a8f330b0c64f4707858203dc018870704d11e4e53c8a0115222ae454a45fb8bf645ba3c6cb4f13aa2eaa105c6ef04160de431e94308f034cbc22a9258825f185c274806d241e51cc0dc812e8eff00bc60e41238246017a00cc01918b91de600c92c88e8f0064579412f803204ba23cc01908f11d1600c9504837300640dc47418032523239fc01922f91cc600c92928e170064678470980324972380c01923011b7600c91f48d73006436e46b780324b52358c01919a51a2e00c8cb48d1300648b3468380322892330c019139d197e00c8b2682df00640b7465980324eaa328c0192771193600c932c8277006409d41f9803207e231cc0192345017600c805c8c6f00648ab462d80324442314c0190ff1180600c86608bef006489645f3803244aa2f2c019225d00ae00c802a8b6b00642da45cb8492516a2d9d12305820b0c742438784ba09641c391ea8b6316e441d45af8a7628ba1adc51106b5063e262818e863316cc18c45ad8dea47fa2d4c6652a1d15be11f856e8b1b057c410458b8dea51322c2c0ab074515760138c4e8a63009c68a452f804e2fda295c0271ab514a60138cd88a4b009c663450b804e320a272c027184d138e0138d5e89b7009c6a044d9804e354226bc0271ac112460138d2e88eb009c6ab447380320b4c06c920c8863237c53d43f5877a20c21adc22d11b50c66321831886b31bb49e242d78bea536a149c4cd281d08861bb934684171bbca93417f830211da06bc2d51fb5008e01182d9019e0b6401180d70ad64f4499c414b81ce1d7a078c515289e0dec1fa87f28047052c06b92670416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c489d8c908af702cc10e4579870a1982293c62914f901ae035852702ee05cc74445279b5205d46c9406ba77636d2006c00d00d5138600685ce895b003468640a3801a028a238c00d12e910e60068b2e839f00340e743ef801a186a15cc00d29550ade006861e856b00348a44297801a18720fcc00d03f1095600692fe80bb003402e4229801a4552113c00d0d5d088e00686de843b00341144215826a144c503419b88da01643e984948317181c355413384b22102082c39d06124e0a03ecc8b0c65003603e800c80f3169421c400d80f20034082407997c201e2082c10500f21b442588c8c820b01e426584d5097e01f46bd8cb91acd0036145800c80f301e400681050856347a082c2b9197201e468d800d0af215f403e8d1f020a31142118d0f14ae0cc40c588270eee0a1c3dc84e1194d041603c807d273a347a03ec42b001901e6214800d801a01e40998c0480f300342128bed17c201e2006c07917c2085468b807917c208540828d2b0b7e066c03e82b501f2003422f8c2283374ccca4280590a4d0036006807917c2085401881051a5616fc133874d100a1d443908717033601f415a8d25043a195468885c7083e53346878cff00b248b465d81ed266605ac62292eb01ea32f210ecd2518460a5c2324215884a066e03c807d056a04cc5f08d1f08b61164226821c820b01e4082821503362f8468f419b833600341ba807d056a088c2bc857d0af61a742b68c3b0a3d066e03c81050336085403e82b519e615e42bd82270caa07a42b68673006215e42be841f0a3e05ac5f08cff1a4a34446878d170b8e0b3423680591a1648b2113c079020a066c10a807d056a33cc198846519f22f846618cff1a4a308c5a68cd4842b01f415a8459089a116c212821c8337041403c807d056a066c22d8459089a085410ecd771a8e30bc4708d58842b00341ba882a833701e45f08105001a0dd44158d1e820b00341ba883e80f3041403c8c8d026700341ba8223042a066c3644079820a2f74006837500fa0ad411185790af6107c63d83ef00b201e461c86d1238a10940b58c75190a12f464d833118d2095408b81330b72325434e86c0826700cc03e82b5056e305c22f8c950b620ffc07a87a70df6027465e4079801a0dd411185790afa085409681930a3d0036082800d095a01e42128c7480f315fc082800d182e2f74256822700fa0ad42bc8215043a15ec8f7841f18f6016423885b90b7a325464d83370d3a4e1a006c4ad044e20a4006807923de170420f813300b211c68e2816b0dae0ade07c883a8267312426a84bf1a7e32e469840798afe089c256800d23de30d460a400d895a089c006842523de3112006c57f095a20a40068833184601f415a84531a2202841f88031049e345c07c841f1a1e471402c816b08e201e409986fe801b00342128c22801b00342128d24801b00c42bc857d04d20b3c3a887250e420adc0e180c1001a04e40b5851e856f109403e82b50af215ec95382b6852f33e466182971a2d0ade134874d100a16ec15b922f1986171c67c8d10905315fc03e82b517a620a45f6844d17e620cc60688e117f120a641484ad044e47bc5ec482989aa12fc6098cb917fd15fe256857f044e01f415a845b1a2e47bc36bcc51097e354c65c84d51ac515fe2bf8655020a31fc03e82b508b619545f08d108cab01f422a82b48aff12b403e82b508b6041420f857f17da31d4687805901fa2d4c161882d1a4915fe082857f17c22f722bfc105095a4dd407e841f0a0201f415a85790afa15fc5f08c7b00b211b44ec89dd13c2117c31d86ed0caa325440f85b10fee08e42c444ad8dae20a468f8d59020a323403e82b5095a30bc421844d1a8d210e03e82b511c211646bb44ad905212b468f4829820a2f8464646db834e333236bc22707161b22368cc89197e30e2256c07d08b60ad215cd39d057234ac63084b1197e35c215cd39d099212cc6228cbf1a35089e10a8223057204b40c982270446085410e84ad19c6109467786c98af215f452b44ad897e33b465c84d519f50ae60828c6d17ce00c411382230af215f410a821d187e0ae4677851f02d61094671841f19ca48b4388874b16e1126e0188be2857332fc676810518da0ae42588ce2857301f415a844d08b2116c6738cf7183e23846754105820a0a2411185790afa0854414849b0326147c52b82b90afa15e428f8a5704461b5c256832706de336c36d8227050632cc17489db06aa28841768a2c895b15f42bc851f14ae35ec62d857b069612b42608d66893720a40828289044615e42be82150dae15ec65f832d067e0dbc364819b14ae359c66d8d09050632cc1aa83e71686126c5a246c980fa0ad465f86d70da20cb4312833f04ae1b242bc857b238a050c2b686a7108317bc2da4829820a0a2467d8829084a338c42084d5187d210665f84bd19d920a61448227044615e42be8215043a066c52b8cee820b210465c8289068a20ac62d8d67020a12fc68f410585120d1441582b918b630141a08d09042a088c0c9807d056a089c10e845b263e30bc0828d59038a20a2420c289107f088c2bc857d042a14040cd8a56906b06b42da447180fa0ad42298d11014211c468b483380fa116415a4831859e327a417c021054d20b603e845f056920a607c897e904f338c66a828724560c12410c10d0609) (ReplayFast.packedGroup 6 0x2dda12ac2551bde170407a8853283e4192429c41f210203d48818177050a404212ac2df01ca02ac1f2804100c204043a081f904aa3b4c25f907a8eff0b0c15f82ab010a3f6c1608e690052214c962907710be4174024842908a217b46f7906d08b603f43bf485f9f3e0b4c2e088571bde015c42ec0fd2801215e21188c320c9214e1438def20ee03f45f0905d009217b4228845b090641b43bfd08520ee106c212906521021a0e9df846d06fd0abe055822903be01a40fc42218442270a042c029055e03941fd82af010a175401480230be20264923827725422e6c05591b706370334015831b0b690fee04782e8855f02142ea82bf00520f9401182af173611742f8845f17c2416c1fd808f0b6a0ba418a821920be46dc43584b920ad0fee2ea85f100520f9401182dd05be006418a828506220d2218ac69305710abe04285d50be20b0415f80291cc60c5472e841b08521094227845925e2361c4298ba3055e399c07e837f8b06277218ac2c1057e00a416985c118161e9c3d787550e320c546c380fd2802000402c80571cbe38f420f885302ee0a14727431585820afc2118e5f050e31f471e42958b062ea2042c2bf07f60aac22e8fcf052a0aac15f83fb08ae3f4c2e08c0b0f4e1bf40428dc101fa0c54a00910300b23f4420f8fd702ee0a147e2408585560afc2118fd1266a0a1c7c74029a972215c0428029050a491c1bf8683055a0b1c79187cd01560a847b58db71e1e015c07a80231eea1ccc950838f10ba3d74024841b084a3d946528f83266a00ac3dd811d0e321dfc74b485d864a50042de8f8a8d0702141bf8f4d05623c4ca5c924726fe17743e680ab10ae36ac01482851e12015c04780f51e8a052c30386030e3a3cfc20d842508b6213c9248f4b09262a9c5d4437f810a52e492392ed10ae0dfc1568da701ea00a4341828525da3c1c02b845f28023c842de84d11e4a0cf4743437f810a52e492392ed00520a1407a88571b563c2478982d506fe216e02b803310b301ec38787190eaa1ebc138859d0fcd215e146802890ab00bc0cd484f9e8611b47a04405880a0ab41628e268f8f3cfc1568f148d07117478a437f88ba3cfa18ac2ab057e0a546e080fd0629021616182bf0052021414682850da603d418a87cd25da41b46f790771f3e00c402b807b0e1e1c6437e87af266a419420d8c0b20b90c5616182ab057e3f6c14a8dc11f1e00c402b807b0e1e1c6437e87af18163f3c227841b1fa64cd47e84085851a041ca5c402986fe021401486d30d06491c9768f4d1b561f347a180f51e8a1ccc3038315083e10947a08f3f0066066a341c0990da50dfe3698029010a213c04c924725da0b0c6f780f50e660dfc20f842520ca4dec82e437f9bde46c414f9080855f398472f846d1cc500a6369809906fe02146d580f51e260abc71582b11e9a3d143998315083e3d0402c84571e8611b401484251e7d00a6019807b00521c3a18ac0851b56213c18a8f48890f37048d8829f1fad0dfe155808505863f6c1fd845d17c23f3a042c6d3055a0afc04282c51c4e0b1c791884f07ce023c04c8f1b0e660dfc20f8f1716da115c78c846d163e0bc45bc437f9b4e3c7c18ad1b1053f05dca5a40858da60214120d2ed248d04ee59482f1172102165be80ab054249a442782bf058e1f341f3813b01ea02141478db704820044022827d1d2e0d4c0b8837e84830b1c15f8f6b16fa0f9c12080e304f201b42438f650216091c7ba846d16f62d041bd8a388483008c015827d036e0c541c7408581560a840118041010a1a0c3e3838e82772df405582a1004604ec970804103660e3c04687c682772df405582a126fe0b1c15f8c93109e008c1478db7048204ec51181711d2e4ad402281d9071e187414f82b68277215406985f3036646fc30e813a90ab0044022948304f909065be80ab05420b1c15f8c93041a083c108838f04523a5c0b88a23048217b4008830904f9213e42782bf055a0b1c1628f111e764bb47144853a9c2310a428c11d0055213e79682ab05860b047e2901125da393a223c1a70cb6111a426c4790eed0f861f0830f039e00aa3c6c78d16ed212e4fe8a8c9093543487b429f862a0a7c0154847934e268c1bc89b2908b04840b44843a6a2098241fcb7f1466297a41dc6810cfe43fa02ac05505d252e2419c5bf27a9168e16085a2904f181c07d82692992125a2d1c8270b3e168a416c5bb0b7e3c12413c0fb006e4d7441345a381f602842d188269057181c49e48298bca13e2413c03718e51f4e063802a8eef176c2254725a06e402c34090388dff3dd47b986811e891b7e23c853c8daf0b34368c2cb1d0506ee0dd86c9836e00aa360c17122051abe016916282bf057c09546ab842249821f1c3e302b60872330cca126e5195609e814508e518a63a287f48c3f47442ea846487ef18ac2aa83f684df09bc21290808c3b01a4032821c85df12244c5426f85160a241418def20223e7c02b826f0eba1d6c38b87850efe187c769864b068a4222137c28b1bde0a0c7cf8289202205dc13783551fde0cbc1969089099a3b4a137c05704de0bbc176837f800218741bf461f82ee000417c83828c3b1e1438a461b89aa3b4c25e84cf20f64f6484245cf83b208722d8c5b10b9e3bec2678edc8b9f12dc25c8ee48b634c5c781457f8a26495a2bec5150dda)) (q (ReplayFast.packedGroup 6 0xab695080f50db200a401182ad074e0cb436e94b510be10144308dbf1b8636541f381c914e9218642d8860880b0bc4176840490c33aac0b88fc690bf36e47c681711d352166023916890af3e3c1588f9e90a702ac1c782a08f9f45945cf830f19151f1ea1492e0874f0e9c293c52705f62a1a360c0230432084438581ee86370c6c34442c58d820b1c1628e58863748cc0db831a8f671ecc17d94e68f7305dc0b88efe8f67261c17e8a408f5320fc17e898e8f0337ac3bfc1711d9d1d766e6930720191c361368053052e0da427085b48db30a0c01446c19c9e0b24808440d907e0bec2064683827e19340814527880a0bc42934405880a2a4a293cb1d077229d2206c13b05e20dec58b4405878a0ee45c991ab16c50c6e14d8295804620d20f9cc7d19621d720cdc01d0e8104062dc8d190fcd02160a6823d0a2a498c9894041843208440f940298052066c080804108a2021416982951e123d0c7a2837f08363d0214ac45d05a60b1c7878f6b0f660dfc20d8f648083040414a8041010a00a4169831b058e36ac79f8f0900ae5014301431b9eba36dc787885b01fa3dd2157c0fd10b50a560cd845f0052040404286b90baa2e6c1fd8219052a45948db886b23690a561fd92152852008c38592b4820300a40808041033602148c382af08ba114422d84830836109418d82c71e8a3d2c7a4884f0c0e0a5218dcf751ed63e1c7b28f8308da160c4298ba8855f040402080f5010a0c6c29382af081a36ac2028f4c881b02141638f5d081a132c7c1440d8052021416380f5008236dc072923d230e1032293c31b00520404072923d0082461c0cd80c7019e033407a80850046149c6d58f451e9a3cfc019918d0562181c3d48f130f9e1254341842d1e9201b4015811f09623d1a341c46b083e213c1f985a48a4f0b1c6db8f5d0a4e10b47c1806d0056047c2588f7c8a4f0b1c206c41f1eca0164019940100f6167438786fd081a137c28f431b820200a402080e503364a84626808f05ce2e6c06380230a4e0eac13b831a855f021474b82c71d1504be05582af2569040608080410336021401486c1025e0ab41638f751e4636dc2f680fd0db2114422d84831ed63e1c20d84251eca1a0c7c146d980820404042812f058e36dc01483e503360ab479182dd0d8217b41578e97005e3dd407e8f5d09963e0c20f8f6500b2500403d859d0e1e1bf4205846d09a23dac22a8f86825f1b0408080410336021401483e5004636ac7a28f4d01fa0ac43038f1305ba17b41578e8b0db2114422d84831e96134c26389df09763d3c7a4884f025e3d1a36cc085008236ac01483e5033604047a682b11e260b741578e8b1e8a03f4202c4051e7d1b0608080410336021401480450092034436082ad058e3dd47918db71d2e3d7407e86d905f6132c7c1841f1eca0164a0085bd0e1a4bc47c585a50c2e4742386cf7509063dac23689ca8db326741df89d28d8336ac7a28f3f1d163d3407e84058b721b041428f2c8203066c01483e5011e4f1c08082dd0db2034c15784048db3066c0228101080b175401482dd011e008c15f828506a104060cd8029011e4f1c22e808505ce1f1c10c82110202034c239845f03e6047c20282ad1e4212dc78e44059e9612dc7a341018336021422e87c7008a040415680451d0e117c2688f2082033a2c268845f1e9501060cd80410052008c14394290202066c014828728524b1420282c7010a0b4c35c86d91eea3c3c2118f65288e0dfc26f8f6b0bbe469c2258455037d1b66014819b050e50a402092e108be0fec1088d2108e51ae604782e4880b066c04284051e9a0ac478980ab008200a401182870db204060728101010e53cc174802b036e1b3c35c46d9810a0a1c784802905a6108c2158f411e92511c2828bea8b4b02ac2ef91a70f02112a202c0851e8a066c01482d308463d0422b8f4306fe0a1c784437fa66a1eec3868c7c84ab0844690419ba48e021412a82c51c664f7420285d50052066c7168429083610946c18e2f25e203f471a8e33089e17c47188459174611b41bf8e368337021412a82c51c66066c6c180fd0066021412a82c500520b4c2d28e2500ae21622d2c08527ba10142ea8255058a00a401182dd05be0afc71d8275050a16f48818e29138a2faa0cdc08504aa0b1401484231c5e4bc40428255058a38cc9ee840500520a1c71282d318fa511c3ae84df0f724cd40cd8e30857f0f9400c83150be109560428e2b1e8a03ec12a8f0927ba00a416982bf1b56015c42d94bf1e7e1c3c20d844f0dfa3d044279130857f02149ee8405005209547a28f09258a0b4c2118f4100b6170c63e875d0f720afa12ac085050e36ac12a80851e8a38ac01680f727ba10140148f4125e2016403d870f0e321bf43d887af057e16942ce93231e7e113c7a1884f0db10afe7a0840d0816137c0cd884e84ab021420f8f4927ba10142ea80230b6a00a416f83e50be20c541428beb1e9e192c796419b816e524c8d38453037d02160148023057e0aac16182c1010a39a47ed877f01ca066c17482550c711ae635c83aa84ab039405593cf04aa417421492a1035909567cf80f505a6170442b94671bdd066e014877f01ea0b0c15f82ab010a3f6c1608e6904aa417483b84291bde461c0188451090641b422d908508361094832908108da066c2c1885385f6) (q (ReplayFast.packedGroup 6 0x219a314c33b0426023c06692a10302031c2f2802911ca0a145ce94b5117e18a465287f509f210b401586cd023e04a4228845b066e17849ab838d117620ca45fd4b5011e06042f280290836104c0158335063e04ac2798ba711be22fc45d8fe491cb0cec10980cd2542031c0c0828f04da239496987f5085a1b34228845b0a7a239c424c0290762212447482fb0c0e442c823887507f523a641f8431154e4112472c08f0302033406380290762106c209802b088e09f490e8585117222fc3a284f30bbe118435081cd215e04b416188e511cf51b417d89ec91cb3d645968ba4917f2e9c3488bba91730f5445f829b0e89111e614914c8677023c06692a10302031c2f280bb01ea00a41d88333050650dc5ce94b5053e0cec993926709261b842a0845b0ab2321c47182fb05e222e4a2f8b23165608b422348e38a264fca19dc28300520ccca1b808f173a0a7ca5a833f0682084c05d80f50676329427c842d0d12127c2288855117722eca364855939240948168ebf1bb2230c42a433b850600a41999437053e0cfc193808f03020ec420d84130d1204ac2798ba711be1a4419d48df87aa19bc45f48dd8bc21d12419c86711ba443c7c190031066044c62348dd85863e142698f80919f1b3446746b38d6648045b245278a4e028a46dc4eb02550b061608e8091a713842f848d1a8ae0bec1788b248e7f031439f48cf8bc221ca466c8cd1f960aac79d48cd858651e2465c5ef10e5227606380cf00560f540db889c82d3006c0b448c9801a105a220c4410ebd231e59b8a77166a2ceca298a28918b4a8430e48c380520ec417d82f1117204ec592921b164522fe04786f9044522ee17d82f123da04ea162c8b9058a2a4a45cc2fb05e229d2444c029076251dc09d46918d22222245bd36704220ada459d4cf09491efe10886550f7d066e00d819a90af0cd40b98856915b51945c848ab81fa3242160c2c11f0122a626884d51f11229e04d889a914713442d8489f8b6213548ed489d861e0eba44dc38b0325226618f83ae8ba3174433585b4833700440cd486f966616d2082c10510dd0fee5a383fb17191286250851e860f150c18348978472261a44ad24f075e224e33785b4912303dc00047b98f72368c0ba8e10911f467c6c081751b19187e2d5861e911b14cc67a488b8b62367c0b88a468ebb1ecc5f587a904421d743bf48898d36088a443c88705920c6a443d19f1b091ace90d86b2910b07b42f647e385a603649e387e30cbd220e9788cf490c707b460142f990c60be417d89f88ebb1d5c28a875c86770cec440c88109a2134c8104881a03a1354826433b86763ad443fc4cf1d8121f626a84d3216521ee26584cd098e42e243cc3af079e29f243bcec1209a130481f4875951e0bec55342fd932a0bf454948738c8616d2438c479037214f2277c4ef241d21be15385ab063921b61a188568bb7176c11148679dfe0b0c74948658a26234a431c9d705fa2e4a3aed3130ef6205c7f094088eaf1d5c17d875c90c3409c1618f3090bf2f3c85a485796ba385c1648e968863296c2188bc88f9f2e7c17247818baa16d20b4c02102d11dfe4e082fd16911d7617e89d0844300a41d882f905f6088236ec21f0432121c20086d9825611ca341c223075e0a5c32345ff874202cc919452787420872243c2d301b20f9434c85ef07de16d2206c02907620be417d87fd13851016347869904450fee1bd8a3e874f0f1452241938422087c32a819286ff17fc31c93a7054d08960bb877e8427084c112810a81e702bc07942c795260ee45b142c585da29da14fc40d296909be0c281890439035e10892828053035c36c8029004609ac14f828b011e09bca5c82430d060a52158c13f0c9909be011826f027e1de214fc02904d6035c15886d900460b14145808f058e0a7ca5c82e90ef20b9410c82110d56163469087cf0f52116c7c98dcd2022402c804805701fa180a163c08f00520a2c162826b01ae0ac436c8023058e0a7ca5c82d307f61de4172821904221aac2c68d210f9e1ea422d8ddd1f32407c157903886373b0c6ee8173208d0b1606b813f005209ac36c8023011e1de438e42b1851200a214fc0cf01ad0a5664093e684df008c174877904224c0206bc6d900520a2c14480d72972216404782e901da0b9405782110052008c135865f0d120c6c2c687a90589035e923802904d61b640478b9d05120a7c14a837f00520a2c15886d910ae03d406b873304de0e9a158cdef05623702137cb3f00520a2c13784250562121a06bc05710b6180c06b43a79f9e0ac482e437f80520a2c95086d90046214c0559379065a0a8436e830f296a1ccc326802b043a3294209824b083e08ac3c0875c852b00a414486d9011e2e74135829f05164a84163837f0a4e0eb4337829486ff00a414592a10db2008c42980ab26f20cb415086dd061e52d4399864d0056087465284130496107c1158e11055b1ee4823429fa5da115c047802905161b64063845f08ba1ccc0a582ad074e101414f8dcd1bce37b46f2837f1bc6107c24991b11bd608ac2c19437164a4e4c58c440580520a2c39982f105da0b545bc8fc51faa3f4c2368487083e3f4214fc02905161ccc07a885b20124154829837f20a2107c8d8829f20b10e9e36c8029004636ec7c98f9b1f3a0e9c36e93951d3d0e9e1a284cf1f41) (ReplayFast.packedGroup 6 0x414161851d05910bee1458283067e1aac17442c985860e2c1648095020a0b0c5f5802905f644941ae864b0b660d0c3f242fb85160cfc0cc42c9820a0b0c124808f07c2025416c8029278e4e1428e8c65043e17cc1748091050a0662161c2c305fa38e4164810507c20e7c14292c505f50e7e16182fd05920f8404a835d0f5209d41cec42b051d0bf616482c3020a023c1f08283258a0b9417dc42505f3119423482f18ab233d2164c2c3012a00a43d982c9224a0bc41ae828d10ae3642178c0950f662fac014864b02ea21b42d942c980520ccc145833f05910b0e1618105012a1ecc1788517084a00a41f0808f050a0b942c2809517d6140408283e5070a10343bf82f92746469c2d586470446163c23042f9812a00a41e683cf05f22cf417e42f1812a1ecc5f5802907c20b0c215808f05e21404147826d04ea08843d4877f073e209460380fd13990bc6141804710b20b941e68885234e0e72161c029012a023c1f093c7270a041417d83a105e20a14174821105e202545f587b3012a00a42cd85950d360be419b85130c563e14161910e85e3025417887b28743300c43193be85f70a0c023885905ca22149df4105820a0e2c04a83e1020a0a149628beb0eae1ecc7f0838505f50e76212846085f7145404a840d0efe52c42be881f0fee513c07e89cb0912274a082c4a10136128417d81051c7202543ab8beb011e0f841f28029051e0b742c4851b084a11948d383a1073a14b4137834c8b13143c89244a1820a02543ab8beb05f60f843d984310a2a0a3c2159124820b0bec04783e1012a00a4250809b278e4e141f2828f1136473413a827705ce1f8c00a8049020a0d3429693a3234e16ac2c483d30c651626a1583d48a5b0f3c03e86f90571128617d808f07c202540148431051e0b943e3842910c60f3494d4431812a09b413a875c85f70a2c014833f07c2023c14182e90d5602543d982fb05920f84047828305d203b4074821f05ca00a4381833f064e1a2409584250942474423242fb812a1d5c5f5828b00520cfc047828305d21aac3d980ed0762216417d83d30b1a0be43d4950087c30254a5c439f9b520b0c6ee42c98592221a1acc5e10b690a7e15b828e81c722641ea4087810e4942070cfad01c6038414f86aa8677169423042c9911e0b243dc431b8b7a170498c8f8a862f0ebc3358892830321ec781413b8fde289c2898b38812b491c09d838b0276025418b8045030204f43268fac862f04ec04a86ab1f590a7e0a2865e8277491c09d8029053e31342f882ed811e4874162c3cf17350a7e04c813b053e140422b92a125da02ec0c0802908be033406786df058a092c933810b14fa038c44e42c591a24fd401483b11186231c1769464853f00a409d93f5011e0a7ca5a81810762117c22b80cd019e031c22e814b085a124c16288d1062e0dd41ac4317851e01b49078823088e00aa14fc13b00520c9c141828b25da060414f841f25421ccc43c8ca5064e0cfc02380cf018e0f5401585ef24ce04ac25085b4853f00a409d832705060a2c19993f5296a00a41d8845f019e1ccc24982c506d6234414f835885f70a0ca14868885e301ac16187b9063504ee09d924685bf0b7c147413b81320cec218813b230e147a09dc0cf058a52d42188501019a02ec19d818100520ec49508733084a14b4125926702160f54071864d07c222549bf87cd0b5611842a08559094a04ac09681d50e721f7401483b1062e0bec178813b16462cac6918b20862f00a41d893f30bfa478418b439d873a0f3c1cf83090df21a0a296c33b0a3e10c2238c31f066a04aa218c0cf019a0cec0c0808f086214b42388b9d04ea09dc13682850b12114422d8a5710e221222c4c26d085a483c241922908aa295c42444718676023c2968431018e033c06680bb00520ec4a5a82c5045623442388fe506ea0a7c2c287cd051e0c640a5920f085a116ca6788c327e6222455385fc8a5b092c249852d0216116c071811088e30b14a5a80bb00520ec411588d11fca16149bf87cd0b56162422d94cf08e116264688029076210b423084030a8245b409d8fe105522e041788b208863023c06780cd01760cec0c080f500520ccc1418b9d064e0cfca5a92a104261ccc1b5829f086210b4652845108b6124c438822b10a910c607a841b190e08ac125852d11910cee93592470132060406680c70bca02ec01483b10676140428b92a1083e109404782130f962db4314858b173a487413a827704da0a142c2802b117218842da91d10536308423085410d421a442758589180e21849f4843122da1acca098a40886310c43c6860708da40ba359d16d115a12243b48a8c8b131f2c01483b1107e0bec1fd86f10b121fc48bb86b30f261224425458b818e060406685e50676140428b92a1083e18a421288d110660a142c5818100520f3c9ab88cd053e219e32285788b170b14a5a802907620f542c594f9053e4a72419c8d1058a52d40638181019a17942808629042602ec01483b1051e32941ba802b0c4216d44198c2108e120ce46f831f066a236a314c08f017600a41d88333050650dc6528b9d064e0cfc34494b5058a234414f812b093e11c6461835927e50cee0c080cd018e17949508213067618a41cb824b264e499ca5a86c508e215e4162883311c60bec178813b162e2cf45954833826a)))) (q (q (ReplayFast.packedGroup 6 0x28744fd921b142d22066d084d51c2503c611c80f085f718f417d441581de105243fc8811d6a21fc7624907930226cc4d78ab9134510c69bc8431274524168a983fe9207269c4d9837d13011826162860905f60ef2480c22f131523fe52c904091fb405c5f08f3291f740745f08f38919f3cb45f090088777233c52283bb146923e65f4949e91ef0fbc25248f5857218ca281c50313ca14144f948f381fa218a478c6090a1e0ef2477c34926a60d42281c50f0a0627a23fdd009193e3cb2162c7fb058a29141da8a36877b2a241de48ed820e23ae22d849291d337540b98eba91cf096c02280ab26f217cc11448e584224642471ca192636286a46fc107019a1f4a46ed19d24e9233e1e083b3146d0dc6068802a86670ccc46783711e75236e20080cd00a10cce467833313e1089e113860a91af03f481a48d18cb2052a467ce4f1e5a0b3c80848b98cb211fa364c3a907560a64364454382a2153c2a143bd91722d941de8b94830306044244589a5e228ba2c2c5ab0be10f861f085890b09233674893cc9193429464f8f72824b049446489f5091a2eb2464c489091e278a463c8c70a0a141c52148c79706144c51d48c594da069456e458985a23522296c5890a5a0b3c1688f449187327c7b784bd1eed22fe45f8c9f20a2414c7cd80a51f9d22fe7a08f131e1202947a148bb9ebe3d642598f5691732a2454a48b78df213822f4c8050bd122be177848f14991f1e01181e72a0d07760f281dd04391e3636a88ce891728f428f412593f22f2c2458bb08243048409242c7950e0b1c9fe45b18f1a16c426987c6915b2014a6648a389c21a342f845dba59e0ae22ebc5d70bb514ce29984a6913f3c2c64f8fa485df26341778988913b41d473b81c51de5226674081c51df9225685084b92151224e1a88c590699223e7788e75038a41ca446c9a3091e2b42445c465111a11a2444c21905cd221e25b9104910b212464f8e9511523a6243eca9f133a122c555487ba146327c7b848798c720ba21fac22d026a15541fa4875816e00aa321c36d0c8618ca438c08f080921b65fe8b10825f4d9c0974215845a085206fc37b01bd2136371884c8033215c00c4759845a1d62431c02916a52186266887c90b30b7445b439b8dde0e6a3bcd3450ef11a2e322868a8c5b215c316430180520c0242bd51d05b1024e049808d01320b64015479780661e5a42ac3f1115d21361bd88d68d7b1bac35e4759829e457a29ac0290eb108260148208824f049c29a45af88a621342d7484b9fc6434c7dd90f5014a439a373c6e715dd060626181808da71b4c3194849909221ec5eb4849a16642dc2698ede906720cc75a84b5203106062648180906712c42658ebc8fdf405c75d84d520751f8e30c86d28bef0dbc94085f687430e8412c836a8f8f12ec45190b082831b8c0a04709a5021c221fdca3107f50496092821c8f7331cc40491588f67008c32647a98b56177432382228f27179427d478da3b6227c90185b08eff1794274806e8ed30df457d475da036327c79b475794322c341be8aea80c309b4029806111891b5e36b8a108e733ca47b78f671e363edc7a246d38c2e04aa335c6d315d5032e33e8e08818b0314065802a8cbf197c8b6866a8d6f1adc50847038052195a373ca7107862c5236ec3b517f515fe116857e8daf287c1db8a0e8da7391c58746d1827e051c01546b7943e0f0c4fd46b38d9a237234dc69b161a141457e469b8a1e140c5804683828a04f4015457d8e6215f21ebcef11ee243dc1eb90da8cd72c3c50c8b0d24ca29b232fcaeb15de2844a808af08c53152458145ff882621c22fec309071d1736373918e8b671adc4db415f8616057a2a1c5431551162e1ea8309075d162673c8f75059641da2c2ce350dae39922bec1bb07a914b671982cd1cc5148e05a81b908950c168ef8304879717942fb864685f714546aa40a58b9a029423683cb2669065e2f9802b044e065a082c10505f629fc1dd8a968863177411143e1a1021b447c143d19b0a36a41678ddc86e30b2c72c4333859a0b3c72741678c8a059c1b8832116e90bee1d983c115150b163fd8a08820b0efc1e283b916cd025612b838b04d6197a035c42508c500a60828095005201ac1f08221850e1c0c962842905b2023c17287cf22ca174414c83d10d46121c60185ae80d701ac1c583e1044201ac160c08f11360b9a110c09505b204142ea802922ca1a641f083e50b6a1a8c2ff806b011e2fac17d8487052e0a3c89a82dd0442025403581050052459434c86a323961d5c29185ff07c20f941c883d304de143c43a82c08443041401482c522c901ae0478333020a025401486d30f662fac29682e705ca0844074826d050a10c413a82210f521dfc720845f270a01ac28088250dc21662296c0950da6023c082802922ca14b414283cf0f9d14b604a82d9020a175436983e500524594347808f0d32088c43987a90d46148c5f587b306660a3c136843104421d0c3bf8ba3242605349898501084a22049b844a1a5d64e12199c09505060ccc206c08f05ca52e2199c10500520cfc1418333012a0b649b285d522ca148c34c86a30da61ecc2da808f090e0ba414b86dd11150e86439836e873f05349b8931287230e2c1a642fd87220f52155c7cd08c501ae8cd82ab00d50b2610f828505d10b0e059942c820b) (ReplayFast.packedGroup 6 0x15e49d980c90e61059e208893c82c300a403740b99172120431080ea80df30c4a7689af091a2bda029c05308be01bc05c835f29f6009405380db85ce52e205cc05308ae117422f806f1226182c1a785b1105e537417d4053884a014a012c025257502c606d802912fd014e029826b0a3e01bc05c84630ba617c40fd80b109da0fcc14482b7069502c605c805308c6174c2f881fb004a09ac28f806f049a0b6423d8161082613c429186010b5e1aa405886cb0439058623185d30be207ec13584ff02c205242d840b980a609ac28f806f01720fcc14482830696059c24540b980de014c229851f09be10ac20f82890506319c89f849d03c646745d782ef01723f8401489a3084226ba24ec0292972276c169883e80a7109402942fba44a0d5a029c06f00a6147c16c84630ba60bec20f85f10e8a16d4012856310d612741a792eb0b1252e22b1c4ff059252e217dc5d306a20d249f888c325d6010c147841f0e8a1a2c13e848b09fe020449740b990fa24a448e40538a3e137c280845308b2014c1c2842b083e0a1417d80b90646023ca5c888d01bf0ba43e78219236d02e61a78303091644fc5d78029129e02e44d180df135d122e33085d510d50bee01494b912ce53bc44f405380de11642a0851f0f9614041a893f1025a230c021828f083e09b4029848b04fa262404088cf11fa23745d7856305f60bbc7f08825077e2702245c64509161a2c2af88b6931f2b4c17f8ac892f34aaca5c495b8c8e234c1fdc3e5297102e661883fb130101be05c806f08be0b64142888d0bde00942da93a712f101be05c82890856109420f80b9131e118c2e981f7027e4bbc16c82850b6a01bc4ad94b8931f15ac446c585050a459431694b8908700dc4214563986222345d7898f073e0fee24787a484533ecca2390c6817302e4977851f05b20fec22b80c90bca52e4114834b0e1217bc0fd856326e613fc209802b062616d2384c58522ca253412a870884530f9416c870b04510fee21283fa931f26044d1839f1365262601489da87f702e40fb83fb065a447ca5c894d004a4b949f282e6929b161400c483fa046511c7ca43fb8172448428f8349084a118c2e985f103f60ade20f936a83c70fec4c7848f107d02e62b586f90b0a117c229851f05b202e4135916503c604fc38494b883c716140f781db803252e205cc2d906a20d249af81e303b602e4215828f056e19444c440b983c604fc4b6870b063a02e414c894c932f41545f08f448e631cc40fa489d8ba617c206dc0db1139265607e80fb1b1d264e88e902093173ccc64f901693130e148a6870d286d25fe5338a6f05fe26424bdc08f12f31f3ca5c497797d625dc2898a1105fe286a4bbc9b30a2626024bac5d5259a49ba4b9c9af16160bfc575496f82ea05dc6ce42e185c251a24b6c275286d1c26239863905cd19ae335903a84f74b8c13d86d50e1117462e883ac910f221c706496b9bbe373c25e8dd692a7056c439c8730d61251623f84810d8e254a052d06320d63f640528f9c91773d8c27b40db9176036a260cefd221a13048804915922a39ea183c3071289035e2c980d70b2925a687a90f9097243b24b3cf61193e422a49ec0eb0909030e4df893d018525960dc891a8f274bac1f98792888300ac075844090eb21d44e9480b9016098a4b1c2110b35257e37b91f092bb18b492789468b13107c2c4495b928e24cc92f495981fa4d6a4abd4c50001254e108859892a31d14968494f81fa03ec6c18c9f1b110bee17d897e925f085c2d74875925e2742037d12108c6447c0378874917707240e58e1e8ec71d8c7d488bb216e37dc2df935a8ec71d8c4a783eb1afd253e70984bd1c151d8e3b18fbe929b051c2f28904929726ec28789be85f7267c4cd82fb1325252674a8e98928f11cc171494593ea15244f549439cee03dc702493f937e14144dc493d8a1a26e249dc033007a364a3cbc00b0f2d24e648288c2926f1bc441e46d985c6086410f86d883df086410881ee827727b4a3682f5027524ce172862d05c61b543678473023a2d62498c47305cd24be244848f139524ae2468b768f4b0bbc525848d14b503ae07587a4804b1b1c01241fb8d8a07ea494c489132d18fe55d8b5b0c7e2f02482c1e303b6087205cc1db028e087405c85e4877b24ac49442c5858a144c1de44b78c021aa20c7c905096e24ba0a9c153031d24bea5d8f5e920b3e247bd8f5a910f4fec6fa84b91bf9054e0a98887099e2412443c153110e42da495c92b0986131482f492ba106133c82c49278d8a249a0c7cd4b031e42e42589106925341fc84384c920b52326556854915491af635e807e91870044a6848959192230c44a49278d9a1b544374925993e3fd225bc4cf096e3dfa47bc4a5259e23da491cfdd1fe6425c7db90a0924300e4719491f9f0a327c85b491d90fa266c2468a9c920b12e485546618cc20d5a417d37318ee12aa245c48b2299179e48285e68bbb17741d2882f0871246e23c853e8cd7405c25e9032878b19ac48d8b8f078a2a4248dc3c1077e2ab248cc0f72285245e30086a6922b03dc704457b815e15ea489c015282d17ce06880c90be524360c281cf25690e9e1d3890d14010e9e1df83a680ab00a402a490b92162602488d4a9209e19fc825490fa9e22862486c3c11411242e65689a6882b059420a49099432)) (q (ReplayFast.packedGroup 6 0xe1419a832308e20e3c42980290246195c1f9818f048e20fc2a8876308a2116c20d884a831f041c0228097019e0fcc014865700461ccc20f851f09fe18d436289170cbe1c243044123820e4a844298023019e011404b83f302461404249932708aa1b0c363865106b1048e0838045012e033c1f9802901ea048c249845b0ec5048e0838045012e033c1f992a110a600a41c780f5084a107c28b831b08f6048c8f88651031d048e2a084550ab222fc1638777024519463628c5288f711ec22a88948ba3091c3d982c7045a1ddc328447181ca2e743f694f284ff1bb423841f5848607d409f81470f51009613f8691248e0a1422f8025173a4bb4950845d05120e141a785d123561b622e8c34f0ba21b661ab85b08d23491c13f869105120a1404b80f5070a0d3c36c86e106361f2409d80e508820c44a7946e18e664a8406780cd018e008c04b845108b6216420d86df0df232949b9802b10520c4c52b85b500520bbc384884a8db31ccc1a780cd018e008c07a8425083e0c6c652802b02521b62348c0cd0046092c085864d05120a141a781290dc2124c22d86908dc31094348c31b0d211a963528e2111311a967678e65038e41fa348c0f50db111c63788b1084ff0a2413f92472542033c22f845d08e21a4401488848d23499c04b851f10e213ac2d84471a2ca29f4071427fa48e025c13f92670e061ccc13f8285051220cc238828904fe1ccc419831b24ce033c0638285012e03d420f86a50a3e023c34884eb0db11a961d8846127422db435286e1173a499c1ba87b3048e04d4434883f80522baca528b0a9067499c06780bb050a116c212841b23b213f49d08b9d07620dd41c283cf00521ecc123930514ba04d4419447181ea0c6c3e4427f84fe11c404b870288e3033c1d8837508e111de0148477005511c604b883e84ff1ccc95080cf070a033404b824b230e042c43785010b2a4c9c2ac86c301c6096c3268471093200a43d98247045a144c09a8651160e09fc58a486fa30e21ac95080cf050a0a2407a886f0ab2116c18d87c90a2e163c47b86d890df47c424986c3084a038c3e6846090d7092c922485988ba116c35648518052025c5388a6313f6207453646d99d46367c02b86d89087033c14a483f8052197a2e8d1650ba1197e384865e8db323349998d9e8d1f1a6434786d8906723148f447c98f922f847d494851bed1f267ac8f0d28ce36d23a2c021061e48ca1dfcac515e20bd458943b98f922bb21d9c74507722a041d98a8c87730ee41df8b5e848f00a41238a66905f025c47147d5a6ee2bc23d9c029012e52da3bbc02905ea29841da8ab48d4b1f543bb86a48f5307ac3d989048f471b1c36786a68f0312bc26290f2824f20cc4b840a3a8d22ef405140e1a67e049c86a4097812e03822b4ca3d2299091e2b48a6e81c3091c1c5935501c11c263c085510a9e29ca0c7c709031e221ca42933300b23e8a18dc31b230901b612c806d00551e06587855514d9174601185d08eff40740ff8ec08e8b2b9453483b515b50c5e19583168e631d1427f466d92ea45922d7c6cd0d86228a29bc5bf10710a9e99791a7054e19b429b456f8ade16ba11ac56f0e6208d44e840eb843e04ac0754739845a2402398c56f0b5e28fa386c08f16d252e2384cbe11152063c8dc89488db317bc43746b3911a1acc365c63105b22102359c88d0716014c19a86a32972023c24385b08d1721d4a30848f1255048e5738ac915d2048c56c465195922844577884d15e116be11e88968ac70ba407686c90f9d15364c889a3136a26cc59e89808a874eb45004523a066405c25f8eba89e312ec80c44e78c56049224ec41f09fd0296052907485bb26544a140f385ba03ca245cbb906a111ee39c8997193e248a0acc25b02b109fe2a6827e830314040c0444190ae21e2077c0ef253d108610c885885c31764170441384ba2142208c25b0f010eb60aa84e686ff00443bf43218daa1aca177c5d90f5105661bf815884ff08dc3d1424d8a8623220d9c3110d9102c6241806e80a70c84177805303661174200844f04fe02c40edcba30b2a161410881da816302c41f98703005252e4241806f12d102c601480b1049a01ba13fc1b3089e1174177805303864efc88f80250ebe00a432b806f21b63dc42098e7483670bbc02981b308ae1044489860b06a20d3ca6e828504fe164c5d185950d861b1c2c2820d04220c7417492ed075910460d9845705de014c9df827e83670bbc23185d300a606cc5d185f083670bbc0298411050a1c0c01481b3258a52e20b3c1670881104e0508842882352e401483490cae054c3ae84a912da276a177c2ef06430a0c135808f29720ba417287790f9e086497a916485df116402982ef0aca00a44bb891f17d618ac17dcaf128222c4a177c45908a6014c13fc0290cae06cc126c483297106ce037887a80a706cc16c80530dee159425b41b3884a06cc2f885d3049a4aec231827f29f60ade9e394b884ff09340d9826b05b21c24a5c424d836609ac8b2858500a6145c2ac84a5049a0ce4190827f0db252e2126c0530b1e161428b895b22ca25e20d9c05305b222342c2851706a20d249af811d03664fc43058043051e17c432885d300d6163c386864711a506ce1a88349023a09142b3874325de1b14361824d11de06cc8d492f925da445c31b424da5de) (q (ReplayFast.packedGroup 6 0x6246d28ec502ee066477a80290f92041c22e8f050c0e286a3e4cef50312369407e8029084a3c047628177033226023ddc0a1005a03e403c94548eef01649994701889e3bb22e6cda5031306241458e98831310a45f08ee480b73bd402d8ea5050e0a0c1428da51d323b142e68f01083e10947748ee500b2062202dc777084a106c38084291e023ba43dd8da50b9a016c38c8ec505123a6407e803100f51dde77287771dd2016c3e4870f0e921fa46d2828b16e23a623f4c0330f9f03f403d47c98b86016c37e8755266a31f477682d30f9a3304756477798be108c20f8da51e02173476280250d6517361ba80710a0205dc0cc80290b991c06227841b1dda4cd477445cd8b9a3a6477a807101fa260466581070b82117477245cd9dea01c41418ea50052023c07e8981020e2e749768a0b05aa3ab22a2c65b0a8a173203cc7b10dfa0164236807908151b662f28730882f0a0c20b804506be0d1449994b8882f105ca5c437f805600342f293b706fd058e0b1836a8daf276c35cc6b91326413235cc6b9207e12f480e46b9a23a12e480c43bb87761b5a20bc2d903be084c0ec813f065a0cfc0228417019200aa20bc61d138e1fb43bc43fba3a6026c0eb84168427084c1fd422b8456025c4dd89b90a1226fa314c9112026403c33d90108a4f201c3148b0e852b4f640f4809483eb0a5464089b703e9106622684188a43025c16c805d0e010b8623f82e10901086e10b821b0a4d084e04c821289ef1ddc16343ab83760eaa165c2cb193d10ee3f48a4a858708b41188a10856f13ec20b40c184d21d4439087490f6200dc2e380a1087648bc06085212615079649384f6835716fc0c6c03104cd06262e0885c816303f441c409f808606341f940078052001c79580b11c9a00dc04f875104c1027e0588e4d0312372c07b8717013e3fe402c94be831310a47fa8029031102c601480b11b9610a47fa8189800e327c79540b18052001c795809f1ff20164058900708ba2492058c0071e5600a42dd87ff1071027e0038f2b0052106c49240958312025c48640218e42456a003c09505123374047828b05063e440108097136e32045ce800706961f240fa8fc325d62f12003cdcb05123fac00381710f65008604a8e4d0516372c07b802d05063e4404780290042401c1448feb03560cfc003807701621c3c38986ab0ec21c7c174809f18e61b620d5c0291fd63fc41f389a6812b0a0c0d58007012a0a247f5808f173a1ecc0b880991b9506ae010900705123fac7f8802907ce1f3c5764095850652e435c88091d620a247f5828b1b9605c415b834b03ca0f4c1e681ed0762011c9ab80ab0586056497b89c7279e4b143bc8029012a035496b81ab1421202615b8021200e0cfc0f48ff1200a1ab434082fb80520bea3ffc0fd20010ade02380d3011e0ada3e7c60720010a0616a8ac080430a040108e4d036652e2140c283011e0a241408f91173a19b47e187c99fe22f6c7f5428180423934140845d1fe90a0600380211c9a117c2689004804300a408482891fd600847f883e7134e03dc6e58281011252e2010c08f021200841448feb067e001c1458dcb01621aac06d410981324572058c0f726dd008601491650042001c1e986a30dc2071c8024021821202cc8b28c8b24de0a2401480b7004209ac1a587c90ad602c404b81488f930a241a58ff11fd600a42ea80bb04ae40140e586e10286448443989da816315940589000821300a405d92e9246645949728c8b079e1b8410682191fe2072c80284530aca400408480b08f530a0c04445e78b72179a3a2c4290d651b667fd87cd1f851b26978806e8d4b02849e9880924f914e6280853914ad18de7448f2f097e3cd220cc47f0ebe107420c923e8c4b513c28a8a148a7b1b143ff44ad8d2a0ae42da415f8c8e12940af42c3a7460b0c0f843c9806e0f2423844a3a6c2202460043a591de0d2418783a50c6d0dfe27e84f90d8a1b3429e84ac84ab07dc35286e084771b6425140898112023c3e7408984d6215c1f2895d053208ec36a86c70d9e18e495d82e10c620c441e786a90c4a322c14486c908fa085c1a58caf127202241bf8e14847725743bc81b70e8a322c8b241b390ae011c11d87a9173617540558667079e06cc90a94fb08be056412a41b384ee06cc2da42558f9e1de417483cd04a908ee2c29165050618b20d5c3d900521f2458989b114362be456f8ad3160a1ba411d814d0aee0ddc0d58d788f9300a41ec82ff130226a44d189ad121626940a682370aee06ac45a47a99282117c0478047278e0b9c49894fb04220f4c690476384da4b12370c97f0dc2023c1238b9d04da09d442844a38a2e103c251896309091b865378a67048e0bfc1cb89908db3103c36386d50a2e2e2a0bdc515047247240bd4691808a010c08346098c122bb2328c5bf101519262e394cc8c13025c3248ad28ba31ecc09a824688f7406c5f08f3688e300dc13243598062260a0c7c38b00a503ae10c80ea81e31bb4078412395ca12245764025804a048c083845d08be033c02292a1050a0ce40968097070a0cd4191847107e6054c083845f08ba115c1ac866d0e66025c20f851f09fe07ec0c743598cda041c22e845708be499c249841f031f00a408392a1071e033c04b847b0ba222fa091c025020e033c02292a1050a0ce41ba809701ea) (ReplayFast.packedGroup 6 0x408c0108e5284b7096c347869b083e11ec35f8c9f203e405c2dd8607104e332c28a89f68d7f3cbc79d85b90f2e180a34dc69b1e5e3cc45988f3a8d37327c80f90150b761dda347cdcf193e36a21d3c3a7022119a604c88da873f0e7c9ed444181ca09d433b84408c3b195c1c4869a8b9f16ec61e4593a46e084406dc08f01b50dfe81d90310b9e40a2149c37f0526503402d44c18aca1bdc25cc4250b250dfe14984c100b612e477b421384260dfa290c2130a4107d610981f48af7084c2bd44ad842612b20f2c21303c9186e109868e8147084c051429f84260a7a2edc21311e90c5610983148243084c09045d78426234a1cfc213073d16be10985ae83bb084c0ee45438426175a270c2130bb5101610984048873084c43842ef84260bba0cbc213032d09be109826e883b084c30e43ef8426138216fc2130871073e10981ce8573084c1f742b584260ae2152c2130ee90a5e10982b4849b084c14b405d84260172111c21304450876109821c801b084c0ec86d103be0032113d0f521ce442c4158f80836f084c20e86330c2618545fa824d01564e8c15281b7274e0d040d882df22e2089c11144f79e6e411c81a882b2059125683a906b210a20ac7a5441d8c662fd4126841d036d089e12586f8836f084c05593a3035a4e9c1068219036e089c2458689010e0d7a20ec2130c662fd405582a50c2a184c1a082df04461be45e69165083a093433b83431312049a20ec41f0b1e0cee07f833a849b025c055948f01562fd41528097083a0d7c97086330426066416f8495057105460a8824c892b147437c441d97ea4e8c9d3863287770c0c313812d02d90e3e268838e820b04141dd43df846e2d521ddc6e10dba1f521d9c96f13910d3e31c921c869708b4a604317a8720e6c181862702d90c0626484cb00b50b861688788844b208c8a3920e83170c5c1ea416d869e0a241a540ffa5e21f3417040bf82da3b1c76680bf1da6089476585c701fe3a2c214818b1b3108960b68ec708a205b47638e1b044a10a46cc422581fe3a2c05f8ed304d202fc76980ff1d160b3c2dd87510e423b3407c915b00164cca07fc16d1d8e03fc05f8ed308520a246cc8eb31d9a181c07e8425033208944c6416d82da3a2c01f8b710ea21eb405f918d1da505b60b68ecd017e3b4c2dc87e70f5620143d7876d0c0e03f4180438f899e016a180c029017e3b4c180915917ca0b4c75487cd1d9503fe76680bf1da602646cc80ff1d16041c3cc818b1d8e171c2288eca81ff025c05f8ed305123acc014860715da286c1be8b10817f3b3407f802908be114c22c8e1b1d963b1c01c80fb014202fc39187af264616f402d869d290103fe07f838f01324f0a1c7c0ff1da23b341c78d99083a3b24047802908ba113c70d8ecb08fe03ec35f438f805203f422e844f03ee1b842a585510aaa26b44d78669136903fe7638be11d1603fc0b6c28b1b3103fe7638be11d163b3407e82831d3e015c42d82d528020b4c75485bd0cda104430c805a804b084c01240d58052025c4ed401f867e095c023864d027e00a41a2811f023a04b4072821901760e3c00f80d5058e1b8427b8ad90faa069435692670a8224dc41f40d5a0e241e425e84b920aa116c83a401f8052025c108828904ae011c326813f0dc20b0c0728219023a0e3c1a2811f025a03fc07380d50176009c1d987b302da0eec3038ac115be0f7c0d2801e8777422483d861b097212520b6c14d029e0eec303901102da37ba1ddcaff229a2b4a1d9c6e1012e0ecc1638489150a48dc37383bb0faa49945714447a70209ca036c44700d906fe0df92130a851b3e0e191888d6f224466786ae8b9303dc07e8e7887bb0f7466f4495a0ba116c84242bb8576094a09cc803092902f607e89b0801f1c9c3918139001e01cc05e44338b921772149c4330526134c25d91048d0f2124430818109a244322f3d1a70f9a11f444142538cfa16dc2e48c0110021d84086860d04a5177630385e68b9f01643dd458982e2000214ac2130529086e10c821a812b084c04a4387870e254a070c51901c10c5636183148adf025c47341f9842607e211ac2350b0215ba079c2330e71019603280f287cb011406981df0426173a1d6c3ad2649088604c8220874f541c3c9439f84861cfa1bdc37b073d0c5636785dc85db0e9c35b425b9c52327c728422f8aa61bc40d3865b0db6181c34341bf845a08bc118898680d7159491c825b26ca090421286b30f9e10440df806b06be4bb495c82df062a07f20dfc565084a1f3c28b87cd016e115c2c483cf037d096e5d191648483026412083e504b600948b28099020e090412d87c9012e06cc1768351008a4fc23f4c45f248d1f3e5cd93e48f93323c120425ba2ca175412d82b28b9b039422043078082117c0f74125824a153c2a48307102a2e82219c293098106261a681fd06ad016e2e684331dca016c78285b907fe1ebc38c81891b4a1fa474c87c91e02173414182890f9d1fa60148433193e3b923e7cea50b423b122e6c4331dca00cc2e647c9883e016c78284331dca3bd42dc8ee903123694380c0330fce01643d787190f9d10ce3f487c90312369420d8ee900b23bd407e82891d3200c4219807b0b3a1c3c37e87008fd31f2420d8ee91dea06246d287e905123a623f4c059105a10ca380c40b08da1c023e4c4251e02))))) (q (q (q (ReplayFast.packedGroup 6 0x106070804124d61b2a001c00307b903160019160808315ac93582d907a64a2c09b8041070a4ecc06283850ad60f4c945930d022a4ab49ab926b05b2359435886630bc202b406885788083038409b83d30ad649ac0b28113067a01040b7811307a615ac070833d008205940a38137022a49ac16c816701b602ac9ab827706e1059e00e83d301c20cf4020817d04f9044e07080290226059491c8147026e15ac1e9928b022a49ac0b38345008252e40bed29b05cd05bea7994b882cf276c16c816703be076409f80c90da2017420e828e82cf195c6b2834706ae1d7424e851e82cb0384318926b05b24a3c2da829b2971051e0148137009249ac16c856b07a64a2c07080c90af2114408a81132472195c4ed8147068a0a24020875f00de109481a414781c204dc024926b05b215ac1e9928b019215e408989db2472195c22881150ce6051c19e80410ebe01bc21283d6828f109427b41378ad60f4c94580e1022a044c93582d9247207dc8908029067a0cc409f81470cae0dbc4ed8469084a059c0379034822b0f4c651411387a615ac0b740e18ad6038488a40e7882617da070d26b07a605bc02940c581921b4205cc18110921a1c1c78efc813f26043768515026e269c28a87f3013e16b2054c9a313021604483809f8b0252e403787631039020e1c2809f01061544014837516c205344d1822d026a14442c387f30e5a05f403880250c4e189456a4083826a08b40b5808f005226bc568883f0cae020c586409f871600a44c0808f0f660a145ce4083973a09b41bd40678de253545b040638be60652007c0290d5d000e0078475083e000a007c063099614c4031800f08b6131c295406380c60b84001c0030921018e2808003001e027c04186170aba01148dc80670152018c0e780c502ba13d468081e707e5018e0078045013e02a430b91b901720b6408f802b067a039c8ba852100c60382073c0b905b2011405493d907e6165c00686c50fe90316007809f0c2e46e405c8417000615dc05680ab0662073c27a8c7919ae33140d48d2c8153092412283f280cf003c04f8617237202e420b82d9023e4d2c0228067015208340ef8343018a00ac00780ad0ae216a41e28be118e10316670800e80cf003c04f8617237202e416c811f008a000c053802b00ce1242054c00f013e185c8dc80b9018a085c05483e4818b003c04f86172372000c10e82a509ea4f642618d368173047c022809707e61f1c0ec81df018a19340b2821c810712c426c4003822602e4041800f0a6211d4271800309b6115407341138172020c007845f0a6211d4073c4c30a55000e2bb85750b72304400187b108121e9ca3f40b98856020c298852f00660d743da86fd0f821e9c00785770ae60ffc2cf85b9086a1a6c27140838852003c297835d08ba11443da84e304a6136a007c4e5013e020c2ae834307f2003c05c82cb0a1502e604f8083068a1572041c00f0172027c04184d909ca003c07384e30b72185c01c8bcd0ce61a8401183f90b6a071416884a30d4a14942ef84da81cf027c04184d90c2e49fc00780b989a214aa041c4bf001d009e5fa81e4801f072c27285310aba003c013852b038e15dc2b985750ae210040418a9d11422a94551843d0bfe4aba041c52b013e13045e684bb09b1009e22684db1a521f143a9845909c6027c2ae85770ae2009c0418a9d038a09a41fc83410a15020e226809f0106488c20780e708fe44fc16c86170cb1020e22680ef0802027c2ae85730aea15c45da8aa312aa259409a861714a6196420c4027813e15cc2ba84c10ab2009c11d94731542136409a84b514a2147423a4027813e189c35d85770ae6081410086b50aea2a6c2248b97026a071452483f902ba0924041400f801e15dc2b985750ae211342b08567080225845d08bb529c602e2007c1c309ca157401a809f0a5607dc1a0832b079a142c294824f0226009c373844f0f8a136c1f880a1001e131c297842708e9009e272802709c6119c9218269234e1d4408a8524839713940e582e1883614c20e5c4910a62027c214852f06ba1edc3da87eb0f821b9c69484e309b6113429581cb06860fe20e5c5730ae2072c340855684a71f04608409f84a61afc26b84e309ca0b8421b84d909d214c426484d508ea15740f493d9013e025c297841708aa142c26d8c11229606aa274c25309ca116c1704437897a116c29842e18a560b8426b425389ae094c29582e1899e14c426286da84a71afc27182530a160b3c1708c9f0a610b86226843709b5094e26b86bf09c60b8423a825309aa1094298425389ae1afc27186dd09b20b8423a85b70aee157408f833f07f20b4433e876b09b62dcc299852909d2094c2f3852485c30b84264853085c315dc22684db0b8e31ac3d88801086e142c17083f9067e13342ae44378aee10da36ec4bd0a6212cc36dc42508e910de63584370f891afe26b86db0dba14c42de84e50f7a136c22986be8dbb109436e46e7889e34a426d46dd89ae11d422c84c50a551b6e26b845f08ba14c435fc4cf0a551a6e22b84da892f00a448c435d8aee15d464c425b86ba041c46e825b0836109434d8f331e6e36a47988e291e76181c02c802d13ee01ec28787130fa2125a34dc69b1bba37646ea8d85104e181c28789f68d371a6c813805916a51a6e01885bb2666099400580590ea2) (ReplayFast.packedGroup 6 0x61691b81b682b7087c0e3411982323cbc79a8f27060a0ffa08cc265193e1d247f488212031040e08c812f050a0964141828700520614081804d08361ccc0ad825b11ba023c2f18151136226044d989af127a145416b89a882b70a1c3998069043e083c0ad4103850e01a410f820f020607e40e3c73301b5040e0c28029050e0a0c0978285043e083c081825b11ba05444c089b3135e14543ae418580520a1c0978069050a087c107826d0a02042c0ad88dd130226c44d986eb104a1c344d1415b83f2036a0abc1510b2a116c12d412f82ae06141428283042e083c143815b053e057404b821f011e0b9c097802905a6096c0a888dd136226ac4d789b30a12071a0abc157050a0a0c10b820f050e056c14f80970332107c0ed80290fca1094364866a83b7055c141815d09520e420abc2850506085c107828702b60a7c0ab815d012e01a410f82590726076c341808f01b64f1c14e82bf04b5076e04b81990fca107c21292f1005201bc29141cd807e24ea01dc03d007650ca0cad4a31585064e36881f080170b3c005415182a21fa4249415183b611643598559174629f48b2946b02a208640c9809b11c9064ea40805307aa0ebc1949373039905465d1815082bf026c70a4151a2ca036a071d20f09e6089206cc0d900521acc22c870929721acc22e86b3089e120c01486e10e8a0b74037808281b31acc22c85cb290252e48b28a7d00a6253410c80e2814f064c1744065a48e018e024841b084a10a4031845108b6117406380cf00ca4a842498097004a4d5436f80d90506054452b85391052029c1f9818882a30a0c01293550926025c113815123b20f3c2bc815f072a3f944ed84f682bf124c04b80f505a600a437089db0a9615440e38bc281b3009439981a9194a0c9c19f868925ae485405ec097005217444ed805a80cb10a403187332542109422d8493019e031c22e8451012e106c024802310b2009436f93f102a20a0c65286890b1a1c0c87a80bd2215018e06c82d90852109420d804908a211740318065071217b41904065884a10a416c80d900c6116c2e5806510b21174228838b032a38541a486df02a2089c24a86f911e206b4184812505de16d2031c14300c50566254816c824b06b493d85b481b3106c212842900ca014c092845b08a20b640ee841702b241cc87a90f71ee2436c87c867f1c060b342e380d882b3116c024815f07e61e0487784b321f9049603282d9084a106c024845108b6077420b815900ca216422d845104121094092816483bb05b4149812926e6188c254922525a60c720acc15f27e20a140ac415f88b6114402481e503be04fc0ec80c90425056622d82d9084a106c02492eb07e620a452b84b90b2a1b1c10882e9127d049616c93bf03b22ebc36f84e7024a4432053c3210fe9019605381ed084a4efc1e681e707a61144024947505b2082420d86df0df208b405583a327464d5c0ac85ab05a6088c1e581dd00ca11cc0af802909be01bc2938228845b114416c80a703da0124a3a86df084a079c2068283050a0d349b98292814f01242f681b1014e036a104c41b08a24772077c67b20e902f635680290c0e2c4c3048628814700a430380bc80f30c4c0b6405b9d76028c75a80791c32016c2288eb880b7028c75a80791c32012421782091d82117421484251d86066475f841b0b063adc23680ef08762e8c116867b00b62f342578ebc845b293c2898bb281df451407793cb08fe251416c802b0cb2188452b420981463ad403c845b1c3101e603c8d970146093a03cc0a31d6a01e42278ec30c0e03e401480bb248e26c203cc0291d720284357871b01463ad420d80791d6d028e11682091d8608ec6cb80a3050606cc74e92ed01fa46f442d40a38476365c70c80f905063a7405194670b7a016a116c3fd045a3a22104c60704aa365c1048ec30f320a2c744425584123b0c07e8799170e09547444209805209c475382691c324bb40d9820884e300a410482710476365a138c029006609c42198ec284e309a470c81b305060a0474e42698476365c05d8107005203e44d8425585063a72129c693044508ee11d824f88523ad211dc0290516082664f8e888303146c32340a384ae0a0c74e802906823acc197826b011e3abc0518ec30b5e158c3368ea707522d42051c32f0516365c1a080a301fa3aea051c0290516365c1418e9d170e3ad420d842503023aec75b8ebf0c0e21b410489b104960e5c75392a10e66028c085422d8052327c75a4205805203f466540678052083412183b929ae0b1a010c1350aa2019a005c0f90b7611c441c875100160082100cafb14260df457241f7a1f619f487e41e5a8d6295a0b1c27902c5072e97d83cd0bf9071e01481c7208e072c03d828b08521d7203dcf971bb2015c03d870f0e321d543d78c7d04e240942ce841b0fce406a03dc07b297e00cc72b845d2035072e0e3904705060a1c79b8dd90062072c03d8059204a106c23d41cb806200a438787110dfa1d2c61b82652036167420d9025206a0164205846d089e40b20e3c6072069071626384d32091070e120921c835300941474195882e060621494bc82fb1b4c0b6416f9366268c04f89ae82cf00c49b441659226182a0a3c24907c504de2dd8358822b0f8412a411386ca0da414740e1887e22e206cc0310b9d034616980d90c71)) (q (ReplayFast.packedGroup 6 0x32410e81430a3e07a40ef8599008a079c011813f0d8e088c38e421d8e3a01140f3802303b2077c385821d01921792114ce5b06fe377a113c09705b21b7a112c07b0332195a111c02b04ee1de20bdc20f02f50046008827a843700b424b40e389de038a0b3c029268100fe01f8166803f007c20b4213841a086a107c0810f65082632b865e840f08cc117420386120daa0ffc51702a107e603d84cb00b5063e2ea9315054504ce099818f22ca07120c7c1330b0a18cc09985852972023c009818f0692047449884730ef21c3413b83a481bf023c0098779023a037a099c1f52972023c009802303f20cc4318868d0266158a0fcc0532972023c0098029004604f41c5865512621de42ea82770d0602dc059826f052e1d7c03585b500de03e42d480e517d618c44f3850f12d107d63d494b8838b0a0c206414580520efa00bc0852971004e348814506ea00a40228017002600445f581c7066a0e140e2868303b61b840bd814d0c7a144c89e857e828b011492381f50086012c147826d2972039413a81db17d620740a241f583ea010c025828f008a041ca5c82750086012c0148045002e004c008815104b61a0c4ed41f58086011408381f50086012c147826d297209d40ed8501005214740bd8beb038e20920fac04300961a4414794b904ea076c072850104da00a45f5827f104a05160a2817a83cb086464080da83bb217c5e78ee3099a42ea078c2df0699037606e803f006e39aa06ec9211ea902d699d80b5043901b6a1b806d0fe9027e0148b1117d62bbc06e9434810b02045f58029038e0204072837507160e14144823502f614540ed809f010a0ec43fe8aed091e0dcca614085810200a404280f104da4b1403741db8052263c4d1417b8052508c50d40e5805225ca040c08f173a0a141cb808f22322e7413688570386487404080dd012e00a44ed80e502f60a0c02086e1058618c432b85b523a20a6c0a5898b08c220bc35081350ff60dec8dd417b811e446404b802913b610940bd40e5811e44645ce8099012e00a44ed81c30506096c031808f173a446414181c30132025c01480dd13b6096c9e380bb00821b84040827710ae03340158015025a047c32b86b927e215042af83b12596242206ec08f173a0a1404c802901ca023c88c80dd173a09dc90e81c310ae0e5c9f68107278e033401581db084a041c950841f002a2db408f85a5123630620edc09702f7195c03d40e5813200a404b81070176020450e863d011e2e74136911913b64fb45088a1f0dc20bb4161948b0f3e1e843be873b06c2080c2aa81d2810300a4047911915aa0264014808f2232025c506936d15922b4c3758b9d04ee039442b839703b62b341cf86e102f602020edc029011e446404b8a0d159208dc9b68ad30dd6076c9f68e230dc205ee04b813514190206014808f22322b44014808f2232076ca6f8ad715a6487404c817b260a0204565848928860ec41da8ac705360264950883482f700a456991fd02f612242a392a1159648c456741db8a2a0e5c56841c78dde1bac5764085810a03c20e2c08f051a0a140fa94b90d820ba20d7c6e310321a12075c8b90902185c30c80ea800b05dc325835507021e0c3c3810d0e2e00142d0418593920ecc474415b8d1a094a090c38b02420cd419e80528243026419e802481f31a5c35180230d3a023c3f485ef0b6a093407c8283069103e606f94b880f3086423987e300f101ee03d8dd901f210a480d40f987fa01ec6ec802905161d7203dc15b0242406c01480f900e2061482381b302a20a0c9768f97176e0abc03d8ac3157e1af456041858242406c2dc815b05063e5c46b946682b711ec090c02901f240d407e841b204a01640ad8f37107216ec090415b81f2048420d902500e20a0c7cb85c300b203e481a80fd0c0e081c29a8fc905a60b6c9ab80a300c64a8432740f981f2056c82340f9805203e479b8e57030a113c81a9247205a168c235815100dd061623d80f98052395c81a80f902b6411c141924713620224a0a415ba06a055e92380a2824311748234103915e1e9200ac015020604840ab8129148e116c43b4157850600541a64103802a0a1c141812104b60d340948a4708b221da00ac01d05060054034825902061f8c318857d0915040e08182870506096c0998632825f01044894103820601a44898041035e1f8c31941038052040a093c6a1036d040e0ab801d05060a1c13e812f020609640ad81270252185c1a79337036d049e00e827d00d2096414182870206025c31b8127083e461c28f85230e62171462688ff0c0e1f820adc05b02b61dfc0ff84f082b7039430b80190b6a2eec1a74103812e109420d91870052195c081412f8506055c031812e82af0a1c083412f80b64fa4094834c8243016c2a081c5084a21fa07fc1510cad01a6141828700d20a14097820f005203fc20d810302ae195a081cdd91e6e409481a805911e503fe014828700d20a14081805b025e1ccc23d898b0d1e03f40b9898080d30a1410f820f083e10ac07f8069084a0a0c399808f090a00a44c5806f246e5202034c283025e0a14081805b00d210940908367108a13b49f44121850a040c1a640ff88560a0c0ad80ff02060a1410f820f069a07f41b38121063a16ac9d1825a81ff00a40ad841f01fe1ccc142820f084a096c0c2806f1315) (q (ReplayFast.packedGroup 6 0x4fbc13a81b700821a5435084ad056a0a6c95c8913196d05c60b1841f23a233d417886190abe05c49f786f9056905c62f3833706820e720b1c0bd084a107c052833b08d104be10c821111b214ea01dc03b1d1902f630b8bcd00560b6405e8425025e302461085b4817b2f3430b80a500560b6405e947309d6109423284690d2a150c2da40bd814a157c21284688057491c0638425014a0264950802b24ce21ac1cb8bcd0c662fd427086150b1e14ec9de402b81324a840159355018e0334067841f012e02f40b188c307e6147c0b88c1b0ad205e6040827c82c7026420f802b084a4d5406380cd012e058c0b8cbcd0a3e2fd436c4163a6aa033c04b82b31842147c2b48029012e276c0408162817b4a8439980c7019e0e746528345065e1a241b587e30b9a02f20b1c5d100b500ae19b8099067a210c144866900460c941ba841f012e14043138285248e1ccc95080c7194a00ac09587e3179a17348db92670f9600a4370816323ae2a142a892f282c7174405f415ba74a190a0a5cdf302e23b6a0a3c0a51bba03c46ea412181f2036600e80d9002d045e1808ce881b3007408b84c108b2459422e812102a2109c06c824503ca07c206cc0d9022d05160a8851d00a5036626080d8828302a44d9413f83ce1282052c01d05b20294a40413186421e34323412587e6054a006c00d2569045e00e86b281e300a4303806681cf00a403340918c56196c31e81ae803b00740488337003a02640124091803a02640128091290102963188840803b029400e869f012318c40118840803b029408b87e901ce257c04c81fb079e0f4c04786c50386025c9aa801d067e024430d851e803b0a3c13e801d118603c208bc0e7014a023c04b815b080a070c08b828304fa01044618350822f491c052808f080a056c07387e912be0264120809708ae018c0a58117008206a404888c304d60e9a08bc099012e107c28f809700821ccc0d484ff04d619841f9816c81cf029404c80e70d8a4a042f785b30d61039e07380a50fd2025c08b83d30872232c12b825d2a0e0d3208bc023096d039e052808f0d3e056c01188ca814b026407380a5248e033c23782412542062a073d247019e029422f83b101ce0f5408b86c523e2025c28f94f90052276c1044117913a491c22f845d019a031c53e80e70b0a11bc04b85d70af21be428b88b300521b5a073c099248e08740a892bb14fa070c06780a5113a052c12086f90bae038c95082fd035102969238097019e0334a4093f129021174067845f08de227404c8241050606cc9508125020a029420f83bc814b02940a28555048d037e0fd87e90a79024604b80250052276c112406781be019c1c2808f012e1c34a5c80e90f7e09d4048858d0e81019e0338b0b01be0e145768b1111aa286c1be8513022e1b848f281351626016c97588c300260fcc073802b10ce18d408d813f15fd045e588851300ce2c2c06f838515da0df411b808f11aa01041228b130c56045c94a8adf045a197462b81410c6a15042a492ad27662c1438e81b5088a064a08bc0671616037c1c2808f0d9a1b0c95688b12971037e0338b0b026248e4370816315da08c437b811706ea2b4c58886ef028e199c1c58a1b029a144c10a81350afe0dec31387290e5e09b4353877b103e50e418b830301be063c1d4414780ce2c2c098923915da0b1c0a3416395da0ec40a3c11715a60e2c5888a1b0a261ff2098caed022e0e2c50d8237162604c41ba8ad3011e2c4431e8513109a21943fe812d102e0ec4116877b28720c0c0b6911b0bb504c637081170716286c5898aed24ca2c4208bcad315da045c1bc8b10822f019c5858131041e52e44d8811702c6051c2b280671616045c098820f136252e450d8163239e051e09686e100ce2c2c576808f11aa2c4c1dc855529161e843cd879d0e761e2c40881471fbe075458280f70ab219c46ed932f088a066c3a341638262286c03387e51615051e3708b130aaa2bb437483b904622b7c1ea865d12fa0e641dd86848263019c5858aed15a60ddc0b581170dc204d402d801307e6052408d81310a02145c8f28aff0c7e2c4c09fc759037a4ca2098c07b0a262c4208bd26b13622b4c588863d00ce2c2c57682f328ba286c1bb823700822c4c426862b10ca144c0988c57103e205c03d83b70fbe1dec1d6851715fd03ee07d80f701fa45e491a40fb826a0d6c0bc80fb0e5645dc91a40679622045c576806729720df4107411796220204576806706fa0de450d8ad30136226c386406780ce15442a781d90dc1019e39e858111aa482c8b687f3076208b4396881b045e045c56994f9061224d457f816304ea52e4107806704a204b41a3826b0376535c0e583b8822f16048b6920b0fe61cb440d822f045a0e343be87dd076208fc0ef820f13620bcc588839b0c4e045c57f8147285e2c4c333813e822f4b0c3fc81170759077e0ef8b10845f02141c583852972286c56983df00e20094313839b162108b61638adf00820edc58941dfa4161fcc40d86f5296107660208b12828f160437c85811622051c50d886d241645b43f983b100821cb43be881b0dc22a1ca7c8ad3069604b418b41478a36143c03d413f8d4e03e435440c99eea327c853405d889e4772022ce1511ca051a006c13f067a01140f3802303b2077c064800d00ba0876031842c808b) (ReplayFast.packedGroup 6 0x284923870701ee1adc7b88513136501160b5810f229d00de41d81f6800f10940064005801a00140038425067e3dc41a18029084a10a4701841b218a016487c853700c64ec2003c037000e057404b850104b2013419a813d0852106c70a92111dc2254496885ab0daa471c221822708b204c44a5829d0445001e01b8097000e140419f8335068610a4031806502a2484402280691406192c48a884680cb140c46e864b122900de1a18007066a140420d8429067e0134014806500c603fc32b803707e622ec463825b17de192c1bc837d04ea24544c240ff8a0203fa065c1770e6d00de0f593be800f0d0c0328bea800b0034212833f066a0d0c1948063085200147d8807b1c0643e47ff8f7103560d543a4875504e6106c86240058852001c20d80051baa36f46e48dff1b66362c1aa803704e61f0c64e4005819644cc08e8f331e160014794411d8b7e099c3a88717023a3e545b58fae823b16fc133874f0f0a1d4438b87490dfa04740bb8b6b18663fda08ec5bf2046126c283916a8197192c7ca8dd520463ccc8998c9d0b7e1d2424d86fd2875001e214903b1c123ed4003913306aa106c865844716d502ae70380cb1bcd02561b783a125162fd2042c09502c9000e33a800280ef4a848b8829e801b01dca5c800d05063d5408e90a70b760a1480b82871be602143a68805005202ac7ee8c010ce61d243b09247019e1b840958455212e2f7c8c988a520a904ae04b90a50cf6154c854802b2146124c0bb8a18823b01dc076c01d297102ae03b800d050a02ac8b280f9025502ae03b87cd08c202ac04b94b8815701dc3e6846526ae0e34055800d05063d541438df3214e0a1480b80850e920434076811d002607a49ec90a1027605dc851802b21524b648cb8ff2827703d40148736823b03d400682831eaa0a1480b82871be602143a887170b123b6a076c077001a0a1480b802900ce0a1c65e814b288101de014800d050a405c13a807713b502160c681ab0b7642a405290a680ef05ac00682871be601dc845805905063d54018802918c6098203bc08100ee021412480e5083e428c2878bea815f0a6434181fd00560662042c00d050e37cc142901702f605dc20f90a280ef003413b82871be60a1480b825900ee107c8518177010a023c1738483016e05ec0cb8013033102160068275050e0a1480b8029241e075c4ed4077801a09d413b8285202e00a421083fb13b5003604780291f4a01dc7aa808902760b4c96282e505d2084410f80ed015e047406c8083051a02140ce8df305f2015c018800d0ab6170c845841f022d0476169808905b23d547d29017051e108c8458c7d0eb61d54382874902ce3b6c009811d0e8e3fcc40690a0827701dca5c8089813206a4041828e80ef0a24145813b02c601dc30f90a70be203e4044812a8277405c7d2808f00523f7417282d52972025c505814b067e2f5482a4077851637cc14185e302c639ac09d905500ee0cfc76d416385160a0c14480ab02c60a8480b80292972025c399820313b5058e80b808f173a029c20b814b02f504ee23287cd234e02dc04783b1258a0ba467a80ed08fa0c3c3444077825a03dc01480bb00e2041c0168fa50276405c0a5807713021c4c04786ab0e3e0ba463987cd212d04ee07b80291f4a015c1448f550b7620e2097c0290a020e2c32b817b0a26027ca6c8bea82574bb4155411d823a104c2bd8946822f33a408b90a9099a3b6a054c06729d626fc054848f05ee282c55c8ab2824f00fc13241238cfa511208acbcd0c66184c27d40eb80ce12240918769105d02b60b9805a81070e2c014828d0106049c0568375005605ec14280eb11da0ff4370862729722fac06b86530a82207c3eb813509b903ae142808f051a020c01580eb29720ba4164821101da4b142cd81110d8a1bdc5e684fa81d753644359327049610b439986c5179a021c15b4083824e036401582890052019c14280eb051a005c07a80830c0e384485a8f8307d63ef2041c0ad0052005c07a80830dc103ae19b8285015a0364093802b051200a4370841b08520c9419e812b01d6045439992a1020e185c5e6845108b64a2c8fc84fd094904ae8398ef1111e072422d90f4822b008c07587332542041c652812b00921f4a075c029004601bc9e58401036203ac2268114804f2f340134127824e0c9419b828d050a00ac097880f17ea2e8c09d412f804616d430b8613035a083410b821909f6295c2cd810b0d8e0ba4061412782f60cf419b80ad051a04bc0938bcd058a02fc0b984b51bd104be0158bf517461c0a093c33700460aca070c0330bb902b6015946b067a0cdc05681ef244e005a056c02b28d6033c00b402b8056107c05692f1297102f607085b4816b181c79d40ad82c602b4052842508c215942c7808f0bb502b60b181270056164c05280bd084a058c28b851d016a02b422a812700562fd4225812f01b502d623484650aca15642c785910c662fd422580b509c219dc0b44163824e00ac0e2802b02c2005c093842511fa10ac1ba839d2972036c13a889b1311049e01594b902c610ac21280a502e211940c58337024d062e052842502e21194015818b031e18cc5fa93a3035a086402a418f814a10940b884650056058c2b580ab29f615940c5842b002e0a3a0c5c0a5084a05c42328163085600ac16c82850506)))) (q (q (ReplayFast.packedGroup 6 0x4e8c2ec8430803f02640838033050600cc0238061003a00bc12b824b0132025c036842d0056145c08580290c9a007c0b6858d0952276c523406d8066018420f8047003a00bc12b824b0132536499386c50e664a84085886b010e193400f811109f604a40be4061a48e1094475403385d600cc04c824b22e2208c92382590e6621ac20f81cf241e038c066806c8067030c04c802b248e018c00e831b049600a403b83530e66073c175806110d64a8405d917104da096404b9267019a033c449857927e21b8409683f308261b1436683b10b1647c4148854103aa1cd43b38033032a17ec100403380420264022811900661a3a061d3270d8e2db436284930496491c17580990e66018427e845b022101760738de70c0e37bc02e8dab003a07d202ec05d17c2378202ecde70196030c6f7924700b9032e22e8def018710946f58de7018637b42c1882b104e37942288d868187116c22680c2818f11346e940598042025c0758756805f00bc144832701321ccc141836b01a900be144801d0042491c1a0828300c6011401780f1209d0116078901e805f00842de802900ce181c012c09901ea3774a338f98804300f4022820f005e0084014802502ee21ec012801d00520114017800d01ea00ac20f819d193e500402c8f60808b0074107802f001a008407a8283004a05dc02294010c06067401590f6812b10fc468402f841e00bc0108099084a0eca017c109005e0ff400e80050132025c22d80c7068a0cc406787330112230c04a8178818f0424031802e8043026408380c70132008400e801f041e061401584250fdd008605d809901ce042c01480810486092c370820f004220fa063cf33018e16ec2df9039014a40ea063c0991baa3ccc07a8029199620e402c902301ce020420f80a10073144c03d40258132009401c8dd507fa039c04b81070052020410784250836380c0c289db032a001c22d92d305ea2bc44af822a807300e404c8097005200f44ed8dd4807b026401240398132003407f800d021e36cc6f383850072008c2d9826b10e600f40828935061219bc13c83aa807b008c42182b127d500e601480230b6619cc43985c50bde381c1f68039007a00bc6ce80c7068a037c065410f97c2003207fcbe11b660d0419f8e0909aa3672077c0ef1e9a03747a240ef883603bc7a5845b1e8a10a46d58e2b089a3d0c427821a81df3d142148dab02ae10947a48f450b06106c2148dab08a2213c2628f4f01063cb40bb80fd12ad037600e805c8187361c4708de4801311b400440ab988212f426a8eee805f00bc0558e330b8200a41fe80dd26b102ae14480ab1c3e030c73d802f0056132c73a40c3805e02ac26a8e1e8157395401780ab1b16030c73a802b1cf6107c73782831c7e0f6c08e40c381860d1473d40c3899200ba055c02f068a10ac73d84c91ce900be0778e750156387c01784cd1cf500be73580ff0852362c0558e1f005e03bc73a80831caa0664923877316d61c3c37e8755050638fc8b58c7d09be0b4c06140ff9cd602ac70f802f01de39d471980831caa059c3a887170852362c5b58772815739ac0028007004e39e4055833101fe38cc29685bb04c61d3440285eb1802171c7228e710836179a07fc3450157001c7358005004e39e473180ef1cea39ec2db80ff1caa192c08784291b1605dc055862f10261dc45e8411d865a392a087c0051cc603fc72a80ef1cea192c00380271cf216dc719852d04c619443a685a7115903fe7358005004e39e42db8e6301de39d41448e330a5a098c3a68805098a39dc22686491ce102ae19680aa81df1094735402f805e10a46c540cb84d615e2060c0c11ba1017606584c1083601740b040cba576113c065841b08fd032e0b0842502a103062368dd28157183472540a1805250f204fc8ab298d01960328dfd1b3613346fb406586022202026d43709524b5c8d9404580ae4c3c20f8fb0804b020c0124037879a46a2016c6f3038e2bba007c00d000a10a4260800f004a005a007c0270d5a116c92380270d5a130422d844d083610a4212853d0f46003c196828306da00a4a5c80e50c3a029c9d88140801f14b430e8e751ee2436c06090f6800f00342128007001a0014013800f006e1a0487a802d068a1bfc166833d0e4a1a0437f804508523812022c5bb04c61d4438b868102ee00c4916841b218d00de83a9073004e003c0168673179a12bc838402d806e03bc83c4027803a04ca007c67320ee00dc319803721f643dc30b84af21e1001e0068005000e1164007802d009a011420d8026809b106c830867d2195011622c800f005a116c226841b0ee642f41a28064805b106c864400f88b2013400790f70852116c2268e0721ba016401690ff0b920d144318f74805b39e4016805920ee0114144903902ee2dac32587150e261e1438f838307860f042fc40459cf23dd429685bf008a0f22007c40308b2003c01384290155009e1a284590ce6116c29680230852020c7018de7028e0f9c04f802700d31414573400f80b2116c2268069001e41a486d867d05a2437c0418345205603dc0658f6680d339d4731867d1cf6020c72a802902ee0d1409b8e32801f113422d845900ca0d1419c80a1005a01c4201806901fe003c5b540ffa0e619f487c4069a01619f4114400f8e261c7c007404586b2011442a40658a5a) (ReplayFast.packedGroup 6 0x377c088844d00b60cfc02e405b9ba636140318dcf01ba37742db82d10cfa1dac20d80c0806b01cc02d80631b9e03746ee8ddf0b6e361401a844d1ba6237401486070f7101ce031845b1b9d018e0398ddd000a0ff4034806300ea04842ac8585094a25aa039c07300eb376c267807c80e70ff4034807f0bc60ff423283fd010201cc141804b00ea178c034896b023e0222039c3fd00e5022605b84770a661054445408180b601a426a8dde80ff373c6ef896b09aa133c264805b1bb60a5403d407580ea01f60348dde80eb36fc03e805b00ea01ca03ec4d51b9d01d6196833f1b8a0aec02e40738bc60f44347406b80520382034c083028d006e02f817a8023006c008406383fe0012030c06b0009017e1c5802900ce023c065806101b60424174805f052204b41368287050609dc280802b00c6473403491a7069a0c0c0c483150a7e0d4404c83b10c7a082c0368ad915d249043c787910efa1fdc1b1807f02aa2bac28c8ae680d3018406d80cb011e0ba413b8283050e02ba031c013028609bc059811b014204540e04061914e032a02fc0cb011e036c1748287050609dc0cc810b016e036c065808f05d20a1c0cc856f0212026c013828f11ca1f6c06580db04ee042c14e809b0052096c232841b01ea026409680d306f201a49d84051826e001201bc58f08c5009e0a88004803302541be80ea800b001401480670032009c17f803700821b840798aeb02f61404014806700821b842a8848f0de219cc17f80d9026a032c46088bd00a20d6c03a80f700e620f40d181a503421bec3ca83c701f501460a7814d15ce25b456440378052019c01382f70032001428085e3006e149c28f948100a60ec40288131157a2b1411e854480a31614208802900ce03642f1896d0c5a09b40288b0f161a2c0c487809115a10146014807f047a1fcc396805100be027c567854515ad017e58385451629014650f8545142d00de2c2803708220064002851f01da18b405a858500b2174c047894d04ee0864074853f019e127c22c845f02661a240098050806f10ac0024027805201f400c80770472019c378808f000a140401b86e1026a15448f187f122ee017c01383b100c24c4401240278052036401380bf00da0f9c02d40618cca0ec434c86a303a2067c067853b0ba60ae402c405f800a1404014806700fa1bc400c8077047200dc37091e30fe220442f1916501020fd4030805f004a32841d883f700c5017e00285010052019c03e86f123c61fc4408801900ee04d42f18207294e0ec43138052806f00a42f180410be2459404092f7004a15141d88027060e036a00cc029000a140428d809b006e01f4011805f0b0a006202fc02900ce018c37580410dc2478c3f9877d0052036404780cb01721754053838704da04b40699324806f026c002851b0052019c28082ff01960394573807f0fe61f7401b80b90052019c17f80d90112006407c860f025a017c3fc8ae90932111415340b98582032a00cc019019500de06c85850be2459437c83ef2556060200cc89b0031001601480d9014a041405c803707fa037422e80050fb6061432b93b100ed02e606c8053004e1f6a01bc105014a036401b87db02be23940a180b902a61a8c22980d50ad902e604780cb090e253201bc10501b20294014865700f6049401b80130171049606c807b0052117c9d880de820b029404d80530442032a01bc0290172049409d81e1006e0414065827513b503be0778f3e80f30b8c316821f00f102ae055800c822f045c1458029005610a40068c9f10f6132c7474117885610a408b403f9126276a01dc1cd007e00ea00ec01d02dd02be0bf80ae8153007405440bd82fe02f209dc01d027d04de00e8144802f007400b4085803a0212099c17f044504c600e94ea81cb0074072412d803a076a095c01d05f5028e00e80a282530074206411d803a4e3a06dc01d01b5046600e81be822b05fc0dd4111803a105a085c17f0d05042600e870c81e700740794107803a1532082c01d12f5040e00e868a80a7007402940ff803a078a07ac17f12a103ae00e810281c7007448940df803a240a06ac17f1235034e00e8846819f05fc36f40cd803a0d7a02ac01d00a901be00e806e81970074a5c40c382fe1d1a05ac17f08f102860bf81b8813300745f54097803a505204ac01d175d02260bf8600810f00740694081803a26d203ec01d135d01de00e898080db00744d34063803a26ca030c01d134901660bf85b4809300744d0403d803a26a2017c01d13a5009600e89ac804700744d54021803a27da00fc9c3003b00f404c9355012e00844c48049248e009404c85b3287e1104011801d003e11443c6821326ae018c184807c803f007c0128645004600bc04c8097011209e428f8110804b02649d985b306de0c2c46f4023804603540104023804a008c024c0990b6650fc04a8872804b008400f802900b100860108425009201ec0128021003e025c9238a5708b60074017809908361ccc27e928b0229012604c810700c60082012c099051e0084083804926aa4a84399801f012e106c212807b14ae13f496984f90c8201dc121845108b61b7c25583f30029008600e802100c20a0c022801f010220fc010802900ce181c1078025014216f428a904f005601ea030c02900ce00840308c9f0169018602280208067)) (q (ReplayFast.packedGroup 6 0x15c12f831b0161002e0058335003e004c00e805d059a2c6a00fc00b003a001c009804b025e37da00ec01d0062007a00ec00701460032005c01304be001c01d93430ea21eb46058007001a020c003801d0026366c0058dfd09a637e422a882b1be1007e6079342803b007412f8013000e00ec9a187510f5a16ec3f3401d800e007400f81730b760086102800c803f0054041816d0762001c1c2838b001a03f43038077005e00843fe801e803b16ec00382851d4200a49ad80fd0019002e00a800b010605b2005c799066e097c009800700764d0c3a4810d002a002c6cd8dc7004637f2005c25f0026001c01d93430e92043419b801d006e001c005800c806f001c00a8e6d1c92008e14293e102520e3406c93e2803b00a42dd80071c3a0a1407b935b1d4100560038029060600541c28067005a04b400d8099025e309200ac0cb003a004c12f828f04ea00f40118331033200dca2c89890029008e00e80cb006e017c065825f00260a3c13a801d005200f44ed8022807b012c0158350806f0c4402c80d10536222493d402386ae23e200ec32906560c7c12f801d004e0c6c0148013024e1d443d6802300ca24b40ee4023803a004c00d8019803200d46fb81751b35007618f85010026097c03f40198ede4e62009c05f000e007401480190096010ca358be1001a0a1c1468013008900760038be1002e00a4033807100b61d5c06f848f00190066038825f01360a34014801d069a10ac08b842300c20064019946b007d006600c80ff061a02f200ec09b005600740118287051a045c01b858d084600649e58092806f045c04d802b003a03fc011c28d000e07e4031401d813600a4143828d00e201844ed803302b5003e073800f05fe00a4024400f80522ada003c0070046005a003c05f006e109421480230836001c014806f279602f420080870632195c00e4007884a10a400381850035001e214802307fa001c072801b0256026428a800f00fa01ca01bc42508520ff4020803700360614003812a806f00a421284290fb2008c20d806f25e210049e580bd063202a2011c02900ce1094019805f011e025c01b82ff00460a0c02782890ef251ac2c68106806f109404c841b0052019c04b92f1006604ac00d808f08520ff40368ae5091a001c0c282850592015406b82110b361b1427e8ae70a1a116c9d84023884a02640148067006604ac372841b012e4bc400d805f004e0bfc01e85f5006e008c969946b020d00de11b837d07b21434154863b106e101c5ab80c510c619e47c1402582ee02b200ed3b10039002604780090a02109420f92f1004a0be403e82e4804b10940048517006603642f88585113a459401b92ab0c8e0fba004c025084a145c28e842b005200ac004805300f6011c035804c808f011c066828300f101ee0b684a90ace16c2035c31b06a20a140ac88cd1b3e2564751404d82b202aa012c51d009a04641d884250176145c014850101c6021403386e1005a00ac03d854108aa156424184a7015600940d381d322ee1e74040806b148d02061ba83e914220e1409a9305249901ee015804d006600a4033802d0dc2021407184250a2e16c48d9867700360264095812d0c560852026c02b0052147421281ed03ce16c403d887f13b619dc13a804c80f707b421283cd0e861b1c14280d9185a118203bc02900ed01d67c18c9f216901ce1a2828e80c301cc01a4033a46e08440198ba30856018406d4033898215942308469246e084406d86f7234e0f3c019407380e2016c1fe842b00f60a2c01380730992130c03a904f17d23cf482680810116061c0c1807100b6042c2bd81cf057a327a040c07100b64f644188e5a80eb01c402d842b00f612c426180730516009c02f808d00ea2f8479d4075868601c402d83fd00ea23ec5f093d91e6901d6038805b0b720ccc64f804300e2016c79a8e2901860fcc04e86ce80d7080424680de80a307cc7ca402580ce00942468af480674a2c9448032809710ac00440198032040a009c9db0b1a0522004c0090096044420f8051084a00ac232832d067e032c14180748013032c02884250012119420f806b002600ac19a8285064601d62f3893280d70a3c280807c8013020408e8029083e0144212802b0122022404a8009001a36cc7bb8f671e8a171c091400980520c6c303807500d636bc0048db080d7181c07e806b0fce04042e387ab109e17a47b640758c0e00a418d8dad1ea201d47a980fd0eca11b409c409581e2029a044c051084a00a4015831b083e022404a80a681131094015831b083e02247ba4091884a0144015831b083e115404880f1013e3e2c7ae84cf1f0d0246212802b001a029c7bb84cf1ee502060148051084a00ac048800d0142029c0408f74814f109408740819b663ddc78d80811ee502860f48084813f00a404a409180521094028802b0636107c0788091012b327c6fd861121250246212805100560c6c20f80899eba36dc3808f64810319ec0c840518056140406c8051067e01fe147807d84da00a4065801b01ce02640168275104a04b203ac0ef1ebe19f47ae407383f2016a034c02900be276a02dc05b006a018e0068045820a011202dc429006b375401a8ddb00c6373c212806900f613146ef403580d2018c6e7845b006a36a46c280631b9e03746ee88e1018d00d60318dcf006a) (q (ReplayFast.packedGroup 3 0x14037819d001a0144811400f8052276c00e801f021200442c680130d120e72004c009001d0046008800e803b0b4c0654019a5e2003a00ad2ad001d004e074800e800300047c2400b9f060006005825f00260a3c000801f0069000600a80270001005612f800b002a0004052804b0699000600e80190062002c12f80290096098400387510e2e2f8403a901f02ee008c000401f819609d4034401984be002c0098029003e00640038199004201dc011c0fd0191008601282ac803300a464f85bb003e001c00580130032008200fc00b04be0054015834c80172f84003800d010603640038013001637ec01482851f56) (ReplayFast.packedGroup 2 0xbe00a4033800506ea03641448385005a026400b801d025a00cc0958083001204bc00580010c0a000a002c0050132006c01c808f003a01a400f81090b1a0054008821f00260dac34480930225001600380290a0200ac007801d083e0024030807d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35160 : (runProg 6 (evenMask 217) (s35160,get4 s35160 0) p35160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h86 h88 h90 h96 h100 h102 h104 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R Z7617 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z730 15),(R Z4910 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6010,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u127 Z2852 127),(R Z6863 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4112 u120 120),Z7725,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5130,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2025 u104 104),(R Z6206 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3197,Z7027,Z3197,Z3197⟩⟩,⟨⟨Z390,(R Z4426 u96 96),Z7833,Z390⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5406 u86 86) u124 124),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2242,Z6499,Z2242,Z2242⟩,⟨Z3320,Z7166,Z3320,Z3320⟩⟩,⟨⟨Z591,(R Z4735 u86 86),Z591,Z591⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5740 u96 96) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,⟨Z3579,Z7283,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z7651,(R u65 Z28 65)⟩,⟨(R u79 Z752 79),Z4953,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1853 100),Z6063,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2956 113),Z6896,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4174,(R Z7748 u104 104),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z5178,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,Z6246,Z2125,Z2125⟩,⟨Z3222,Z7058,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1316 90),(R Z5458 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z6555,Z2295,Z2295⟩,⟨Z3378,Z7198,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z619 15),(R Z4784 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,Z5828,Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6743,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3618,Z7352,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,Z7676,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R (R Z5009 u96 96) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1901 102),Z6130,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3056 127),Z6934,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4271 u86 86) u96 96),Z7775,(R Z272 u38 38)⟩,⟨(R u24 Z1088 24),(R (R Z5324 u86 86) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2146 42),Z6310,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3247 63),Z7114,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z496,(R Z4552 u96 96),Z496,Z496⟩,⟨(R u90 Z1332 90),(R Z5600 u96 96),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2348,(R Z6603 u104 104),Z2348,Z2348⟩,⟨Z3462,Z7239,Z3462,Z3462⟩⟩,⟨⟨Z669,(R Z4827 u96 96),Z669,Z669⟩,⟨Z1515,(R (R Z5860 u120 120) u124 124),Z1515,Z1515⟩,⟨(R u49 Z2551 49),Z6782,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3665,Z7412,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4038 u120 120),(R Z7698 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5073 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6168,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z3151 127),Z6984,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4308 u86 86) u124 124),Z7803,(R u79 Z328 79)⟩,⟨Z1171,(R (R Z5361 u86 86) u124 124),Z1171,Z1171⟩,⟨Z2191,Z6454,Z2191,Z2191⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),Z4694,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,(R Z5659 u96 96),Z1366,Z1366⟩,⟨(R u102 Z2383 102),(R Z6651 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3517,(R Z7258 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z709,(R Z4881 u124 124),Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5970,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,Z6829,Z2750,Z2750⟩,⟨Z3724,(R Z7472 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3817,Z7633,(R u1 Z7 1)⟩,⟨(R u15 Z737 15),Z4920,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1787 u36 36),Z6016,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2880 u52 52),(R Z6868 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4128 u86 86),Z7732,(R u84 Z175 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5136 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2038,Z6212,Z2038,Z2038⟩,⟨Z3202,Z7041,Z3202,Z3202⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4452,Z7842,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1262 90),(R Z5411 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2248,Z6516,Z2248,Z2248⟩,⟨Z3326,Z7177,Z3326,Z3326⟩⟩,⟨⟨Z604,Z4743,Z604,Z604⟩,⟨(R u84 Z1428 84),(R Z5746 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2477,Z6721,Z2477,Z2477⟩,⟨Z3587,Z7289,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7659,(R u65 Z32 65)⟩,⟨(R u79 Z757 79),(R Z4963 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6079,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u42 Z2968 42),Z6905,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4186,(R Z7753 u104 104),(R u65 Z225 65)⟩,⟨Z1075,Z5186,Z1075,Z1075⟩,⟨(R Z2133 u106 106),Z6258,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3226,Z7071,Z3226,Z3226⟩⟩,⟨⟨(R u65 Z452 65),Z4512,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1320 90),(R (R Z5462 u96 96) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2312,Z6567,Z2312,Z2312⟩,⟨Z3432,(R Z7220 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z631 15),(R Z4791 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1495,(R Z5832 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z6752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,Z7357,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,Z7681,(R u65 Z68 65)⟩,⟨(R u79 Z791 79),Z5031,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1917,Z6136,Z1917,Z1917⟩,⟨Z3084,Z6961,Z3084,Z3084⟩⟩,⟨⟨(R u102 Z282 102),(R Z4292 u86 86),(R Z7780 u104 104),(R u102 Z282 102)⟩,⟨(R u24 Z1092 24),(R (R Z5341 u86 86) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2150 42),Z6328,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3251 127),Z7119,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4636,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1336 90),(R (R Z5605 u96 96) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u42 Z2354 42),Z6615,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3488,Z7243,Z3488,Z3488⟩⟩,⟨⟨Z690,(R Z4846 u120 120),Z690,Z690⟩,⟨(R Z1525 u26 26),(R (R Z5869 u120 120) u124 124),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2707 49),(R Z6811 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3683,Z7429,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4058 u86 86),(R Z7705 u104 104),(R u65 Z128 65)⟩,⟨(R Z889 u26 26),(R Z5080 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6184,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3162 127),Z6990,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4326 u96 96),Z7811,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z5368 u86 86) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,(R Z6466 u104 104),Z2217,Z2217⟩,⟨(R u63 Z3268 63),Z7144,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z562,(R Z4704 u124 124),Z562,Z562⟩,⟨Z1382,Z5693,Z1382,Z1382⟩,⟨Z2390,Z6660,Z2390,Z2390⟩,⟨Z3545,Z7267,Z3545,Z3545⟩⟩,⟨⟨Z715,(R Z4892 u124 124),Z715,Z715⟩,⟨Z1629,Z5990,Z1629,Z1629⟩,⟨(R Z2777 u38 38),Z6833,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3741,Z7568,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,Z7641,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z4941 u86 86) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),Z6027,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2932 49),Z6876,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4142,Z7737,(R u84 Z181 84)⟩,⟨Z1023,(R Z5144 u96 96),Z1023,Z1023⟩,⟨(R (R Z2051 u36 36) u38 38),Z6220,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3213,Z7047,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z411 1),(R Z4464 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1268 90),(R (R (R Z5415 u86 86) u120 120) u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u42 Z2255 42),Z6540,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3352,Z7190,Z3352,Z3352⟩⟩,⟨⟨Z611,(R Z4752 u86 86),Z611,Z611⟩,⟨Z1454,(R (R (R Z5750 u96 96) u120 120) u124 124),Z1454,Z1454⟩,⟨Z2493,Z6729,Z2493,Z2493⟩,⟨Z3595,Z7331,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7666,(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4987,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z6088,Z1885,Z1885⟩,⟨(R u90 Z2998 90),Z6909,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4261 u86 86),Z7758,(R u65 Z233 65)⟩,⟨(R u24 Z1080 24),(R Z5192 u124 124),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u42 Z2138 42),Z6274,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3232 63),Z7106,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4536 u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u90 Z1324 90),(R Z5497 u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,Z6580,Z2318,Z2318⟩,⟨Z3439,Z7229,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4796 u86 86) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5836 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6756,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3642,(R Z7378 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,(R Z4006 u96 96),Z7688,Z87⟩,⟨(R u49 (R u1 Z827 1) 49),Z5042,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6144 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3094,Z6972,Z3094,Z3094⟩⟩,⟨⟨(R u102 Z291 102),(R Z4300 u86 86),Z7786,(R u102 Z291 102)⟩,⟨Z1096,(R Z5348 u86 86),Z1096,Z1096⟩,⟨(R u42 Z2154 42),Z6402,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3255 127),Z7124,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4648,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1340 90),Z5638,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u42 Z2361 42),(R Z6631 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3495,Z7248,Z3495,Z3495⟩⟩,⟨⟨Z694,(R Z4855 u96 96),Z694,Z694⟩,⟨Z1536,Z5954,Z1536,Z1536⟩,⟨(R u113 Z2731 113),Z6820,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3691,Z7435,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R Z4078 u96 96),(R Z7712 u104 104),Z141⟩,⟨(R Z940 u20 20),(R (R Z5086 u86 86) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1983,Z6191,Z1983,Z1983⟩,⟨(R u127 Z3166 127),(R Z7009 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4352,(R Z7821 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1186 24),(R (R Z5372 u86 86) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2224,Z6476,Z2224,Z2224⟩,⟨(R u63 Z3272 63),(R Z7153 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z579,(R Z4714 u124 124),Z579,Z579⟩,⟨Z1392,(R Z5707 u124 124),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6672,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3555,(R Z7273 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z719,(R Z4898 u120 120),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5998,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),Z6840,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,⟨Z3759,Z7587,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7646,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4948 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1846 100),Z6038,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2947 113),Z6889,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4160,Z7742,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1063,Z5166,Z1063,Z1063⟩,⟨Z2083,Z6231,Z2083,Z2083⟩,⟨Z3218,Z7052,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1277,Z5439,Z1277,Z1277⟩,⟨Z2275,Z6547,Z2275,Z2275⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩,⟨⟨Z615,Z4763,Z615,Z615⟩,⟨Z1470,Z5824,Z1470,Z1470⟩,⟨(R Z2504 u104 104),Z6737,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3613,Z7341,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7671 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),(R Z5004 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),Z6104,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3023 63),Z6915,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z244,(R Z4266 u86 86),Z7765,Z244⟩,⟨Z1084,(R Z5319 u86 86),Z1084,Z1084⟩,⟨(R u42 Z2142 42),Z6286,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3238 63),Z7110,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4544 u96 96) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1328 90),(R Z5504 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2343,Z6588,Z2343,Z2343⟩,⟨Z3454,Z7234,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z657 79),Z4807,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,Z5856,Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6764,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3649,Z7387,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,Z7692,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5047,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),Z6151,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3124,Z6980,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4304 u86 86) u120 120),(R Z7797 u104 104),(R u15 Z309 15)⟩,⟨Z1142,(R (R Z5352 u86 86) u96 96),Z1142,Z1142⟩,⟨(R u42 Z2158 42),(R Z6423 u104 104),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3259 127),Z7129,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4682 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1355,(R Z5648 u124 124),Z1355,Z1355⟩,⟨(R u102 Z2376 102),(R Z6636 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3501,Z7252,Z3501,Z3501⟩⟩,⟨⟨Z702,Z4877,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5960,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6824,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,Z7440,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4100,(R Z7717 u104 104),(R Z163 u36 36)⟩,⟨(R u84 Z951 84),(R Z5116 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,Z6199,Z2015,Z2015⟩,⟨Z3186,(R Z7020 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z366,(R Z4364 u124 124),(R Z7826 u104 104),Z366⟩,⟨(R u24 Z1196 24),(R (R Z5394 u86 86) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2237,Z6490,Z2237,Z2237⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7159,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z587,(R (R Z4724 u120 120) u124 124),Z587,Z587⟩,⟨Z1401,(R (R Z5729 u96 96) u120 120),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6686,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3561,Z7278,Z3561,Z3561⟩⟩,⟨⟨Z723,(R Z4902 u120 120),Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2824 63),Z6844,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3763,Z7604,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,Z7625,(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4917,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z6011,Z1765,Z1765⟩,⟨(R (R Z2855 u115 115) u120 120),(R Z6864 u104 104),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨Z172,(R Z4116 u124 124),Z7726,Z172⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5133,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z2027 u104 104),(R Z6207 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3198,Z7029,Z3198,Z3198⟩⟩,⟨⟨(R Z400 u88 88),(R Z4428 u96 96),Z7835,(R Z400 u88 88)⟩,⟨Z1235,(R Z5408 u86 86),Z1235,Z1235⟩,⟨(R u42 Z2243 42),(R Z6507 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3321,Z7169,Z3321,Z3321⟩⟩,⟨⟨Z593,Z4736,Z593,Z593⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5741 u96 96) u124 124),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2465,Z6714,Z2465,Z2465⟩,⟨Z3581,Z7285,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7653 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4955 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6064,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2958 113),Z6899,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4176,(R Z7749 u104 104),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z5179,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,Z6250,Z2128,Z2128⟩,⟨Z3223,Z7062,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z447 65),(R Z4502 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1317 90),(R Z5459 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2300,Z6556,Z2300,Z2300⟩,⟨Z3380,Z7200,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z620 15),(R Z4786 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1482,(R Z5829 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2512 49),Z6746,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3619,Z7353,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,Z7677,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R (R Z5010 u96 96) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),Z6131,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3057 127),Z6935,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4272 u86 86) u96 96),(R Z7776 u104 104),(R Z273 u38 38)⟩,⟨(R u24 Z1089 24),(R (R Z5325 u86 86) u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u42 Z2147 42),Z6312,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3248 127),Z7116,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4628,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1333 90),(R Z5602 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u42 Z2349 42),Z6608,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3463,Z7240,Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z4835 u120 120),Z671,Z671⟩,⟨Z1516,(R Z5863 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6789,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3668,Z7422,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u120 120),Z7701,(R u65 Z118 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5075 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6170,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3152 127),(R Z6985 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4310 u86 86),Z7804,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R Z5362 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2210,Z6456,Z2210,Z2210⟩,⟨(R u63 Z3265 63),Z7135,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1367,(R (R Z5660 u96 96) u120 120),Z1367,Z1367⟩,⟨Z2384,(R Z6652 u104 104),Z2384,Z2384⟩,⟨Z3521,Z7260,Z3521,Z3521⟩⟩,⟨⟨Z710,Z4882,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5978,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,Z6830,Z2753,Z2753⟩,⟨Z3733,Z7479,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R Z7636 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R Z4937 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z6022,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2912,Z6869,Z2912,Z2912⟩⟩,⟨⟨(R u100 Z176 100),Z4132,(R Z7734 u104 104),(R u100 Z176 100)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5137,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2039,Z6214,Z2039,Z2039⟩,⟨Z3203,Z7042,Z3203,Z3203⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4456,Z7844,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),(R (R Z5412 u86 86) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2249,Z6526,Z2249,Z2249⟩,⟨Z3327,(R Z7181 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z605,Z4747,Z605,Z605⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5747 u96 96) u120 120),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2478,(R Z6724 u104 104),Z2478,Z2478⟩,⟨Z3589,Z7292,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7660 u104 104),(R u65 Z34 65)⟩,⟨Z758,(R Z4964 u124 124),Z758,Z758⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6080,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u42 Z2977 42),Z6906,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4188,Z7754,(R u65 Z226 65)⟩,⟨(R u24 Z1077 24),(R Z5187 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2134 u106 106),Z6262,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3227,Z7072,Z3227,Z3227⟩⟩,⟨⟨Z455,(R Z4524 u96 96),Z455,Z455⟩,⟨(R u90 Z1321 90),(R Z5463 u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2313,Z6568,Z2313,Z2313⟩,⟨Z3433,Z7226,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z634 15),(R Z4793 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R Z5833 u124 124),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6753,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3635,Z7360,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,Z7683,(R u65 Z69 65)⟩,⟨(R u79 Z793 79),Z5032,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z6140,Z1923,Z1923⟩,⟨Z3087,(R Z6964 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z284,(R Z4294 u86 86),(R Z7781 u104 104),Z284⟩,⟨Z1093,(R Z5344 u86 86),Z1093,Z1093⟩,⟨(R u42 Z2151 42),Z6330,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3252 127),Z7120,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,(R Z4638 u120 120),Z512,Z512⟩,⟨(R u90 Z1337 90),(R Z5607 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u42 Z2355 42),Z6616,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3489,Z7244,Z3489,Z3489⟩⟩,⟨⟨Z691,(R Z4851 u96 96),Z691,Z691⟩,⟨(R Z1526 u26 26),(R Z5870 u120 120),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2717 49),Z6817,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3684,Z7432,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u86 86),Z7708,(R u65 Z129 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5083 u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1977,Z6186,Z1977,Z1977⟩,⟨(R u127 Z3163 127),(R Z6994 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4328 u96 96),Z7814,(R u79 Z341 79)⟩,⟨Z1181,(R (R Z5369 u86 86) u96 96),Z1181,Z1181⟩,⟨Z2218,(R Z6468 u104 104),Z2218,Z2218⟩,⟨(R u63 Z3269 63),Z7146,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z565,Z4708,Z565,Z565⟩,⟨Z1388,Z5694,Z1388,Z1388⟩,⟨(R u102 Z2394 102),Z6668,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3547,Z7270,Z3547,Z3547⟩⟩,⟨⟨Z716,Z4894,Z716,Z716⟩,⟨Z1659,Z5991,Z1659,Z1659⟩,⟨(R Z2778 u38 38),Z6834,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3746,Z7577,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,Z7642,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4944 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1800 100),Z6028,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2940 113),Z6877,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4144,Z7739,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1025,(R (R Z5145 u96 96) u120 120),Z1025,Z1025⟩,⟨(R (R Z2052 u36 36) u38 38),Z6226,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3214,Z7048,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z414 1),Z4468,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1271 90),(R (R Z5416 u86 86) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u42 Z2258 42),(R Z6542 u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩,⟨⟨Z612,Z4755,Z612,Z612⟩,⟨Z1464,(R (R Z5751 u96 96) u120 120),Z1464,Z1464⟩,⟨(R Z2501 u104 104),Z6731,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3596,Z7332,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7667 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R Z4988 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,Z6098,Z1886,Z1886⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),(R Z6910 u104 104),(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4262 u86 86),Z7759,(R u65 Z237 65)⟩,⟨Z1081,(R Z5314 u86 86),Z1081,Z1081⟩,⟨(R u42 Z2139 42),Z6276,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3233 63),Z7107,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4538 u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u90 Z1325 90),Z5499,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2326,Z6583,Z2326,Z2326⟩,⟨Z3445,(R Z7231 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4797 u86 86) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1502,(R Z5837 u124 124),Z1502,Z1502⟩,⟨(R u113 Z2538 113),(R Z6757 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3644,(R Z7379 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4008 u96 96),Z7689,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z5043,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1958 102),Z6147,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z3095 u52 52),Z6973,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4301 u86 86) u120 120),Z7787,(R Z294 u86 86)⟩,⟨Z1129,(R (R Z5349 u86 86) u120 120),Z1129,Z1129⟩,⟨(R u42 Z2155 42),Z6410,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3256 127),Z7126,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4676,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1341,(R Z5640 u120 120),Z1341,Z1341⟩,⟨Z2364,(R Z6632 u104 104),Z2364,Z2364⟩,⟨Z3496,Z7249,Z3496,Z3496⟩⟩,⟨⟨Z695,(R (R Z4856 u96 96) u120 120),Z695,Z695⟩,⟨(R u90 Z1545 90),Z5956,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2732 113),Z6821,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3696,Z7436,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z146,(R Z4080 u96 96),(R Z7713 u104 104),Z146⟩,⟨(R Z941 u20 20),(R Z5087 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,Z6194,Z1989,Z1989⟩,⟨Z3177,Z7010,Z3177,Z3177⟩⟩,⟨⟨Z349,Z4356,(R Z7822 u104 104),Z349⟩,⟨(R u24 Z1190 24),(R Z5391 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2229,Z6478,Z2229,Z2229⟩,⟨(R u63 Z3273 63),(R Z7154 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z580,(R Z4716 u124 124),Z580,Z580⟩,⟨Z1393,(R Z5726 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6675,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3557,(R Z7274 u104 104),Z3557,Z3557⟩⟩,⟨⟨Z720,(R Z4899 u124 124),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6000,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z6841 u104 104),Z2806,Z2806⟩,⟨Z3760,(R Z7590 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7647,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R (R Z4949 u86 86) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6042,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2952 113),Z6890,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4168,Z7743,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1064,Z5167,Z1064,Z1064⟩,⟨(R u42 Z2084 42),Z6232,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3219,Z7053,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z437 65),Z4492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,(R Z5440 u120 120),Z1280,Z1280⟩,⟨(R u100 Z2277 100),Z6548,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3372,(R Z7195 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z616,Z4764,Z616,Z616⟩,⟨Z1471,(R Z5825 u120 120),Z1471,Z1471⟩,⟨(R Z2505 u104 104),Z6738,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3614,Z7343,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7672 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),(R Z5006 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z6106,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3024 63),Z6916,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,(R Z4268 u86 86),Z7768,Z247⟩,⟨Z1085,(R Z5321 u86 86),Z1085,Z1085⟩,⟨(R u42 Z2143 42),Z6290,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3239 63),(R Z7111 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z486,(R (R Z4546 u96 96) u124 124),Z486,Z486⟩,⟨(R u90 Z1329 90),(R (R Z5506 u120 120) u124 124),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2344,Z6597,Z2344,Z2344⟩,⟨Z3456,Z7236,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),Z4809,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,(R Z5857 u120 120),Z1509,Z1509⟩,⟨(R u49 Z2548 49),Z6768,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3651,Z7388,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,Z7693,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5051 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),Z6152,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3127 63),Z6981,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4305 u86 86) u124 124),(R Z7798 u104 104),(R u15 Z315 15)⟩,⟨Z1155,(R Z5355 u86 86),Z1155,Z1155⟩,⟨(R u42 Z2159 42),Z6432,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3260 127),(R Z7130 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4684 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1356,(R (R Z5650 u120 120) u124 124),Z1356,Z1356⟩,⟨Z2377,(R Z6639 u104 104),Z2377,Z2377⟩,⟨Z3503,Z7253,Z3503,Z3503⟩⟩,⟨⟨Z704,Z4878,Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5962,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6825,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,Z7442,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4104,Z7721,(R (R Z164 u20 20) u36 36)⟩,⟨Z960,(R Z5124 u120 120),Z960,Z960⟩,⟨Z2016,Z6200,Z2016,Z2016⟩,⟨Z3194,(R Z7021 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u24 Z369 24),Z4368,(R Z7828 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1197 24),(R (R Z5395 u86 86) u124 124),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2238,Z6492,Z2238,Z2238⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩,⟨⟨Z588,(R Z4728 u120 120),Z588,Z588⟩,⟨Z1404,(R (R Z5730 u96 96) u124 124),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6688,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3572,Z7279,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z726 15),(R Z4905 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z6846,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,Z7611,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,Z7629,(R u1 Z5 1)⟩,⟨(R u15 Z734 15),(R Z4918 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z6012,Z1782,Z1782⟩,⟨(R u24 Z2863 24),(R Z6865 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u84 Z173 84),Z4120,Z7728,(R u84 Z173 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5134,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z2028 u104 104),(R Z6208 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3200,Z7036,Z3200,Z3200⟩⟩,⟨⟨(R Z401 u104 104),Z4440,Z7836,(R Z401 u104 104)⟩,⟨(R Z1259 u26 26),(R (R Z5409 u86 86) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u42 Z2245 42),(R Z6508 u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3324,Z7172,Z3324,Z3324⟩⟩,⟨⟨Z595,Z4738,Z595,Z595⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5743 u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2475,Z6719,Z2475,Z2475⟩,⟨Z3585,Z7286,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7655,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4960,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6067,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2961,Z6901,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),(R Z4180 u120 120),(R Z7750 u104 104),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5183,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),Z6254,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3224,Z7067,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z449 65),(R Z4504 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1318 90),(R Z5460 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2303,Z6564,Z2303,Z2303⟩,⟨Z3418,Z7201,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),(R Z4787 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R Z5830 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6747,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3620,(R Z7355 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3986 u86 86),Z7678,(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z5011 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),Z6132,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3063 127),(R Z6939 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,(R Z4284 u86 86),(R Z7777 u104 104),Z275⟩,⟨(R u24 Z1090 24),(R Z5326 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2148 42),Z6315,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4632,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1334 90),(R Z5603 u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2351,Z6611,Z2351,Z2351⟩,⟨Z3465,(R Z7241 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z688,(R Z4836 u124 124),Z688,Z688⟩,⟨Z1520,(R Z5864 u124 124),Z1520,Z1520⟩,⟨Z2700,Z6806,Z2700,Z2700⟩,⟨Z3670,Z7423,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,Z7703,(R u65 Z126 65)⟩,⟨(R Z887 u20 20),(R Z5076 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6174,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3153 127),Z6987,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4312 u86 86),Z7807,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R (R Z5365 u86 86) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,⟨(R u63 Z3266 63),Z7136,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4698 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1371,(R (R Z5661 u96 96) u124 124),Z1371,Z1371⟩,⟨(R u102 Z2388 102),Z6655,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3524,Z7263,Z3524,Z3524⟩⟩,⟨⟨Z711,Z4890,Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5982,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,Z6831,Z2768,Z2768⟩,⟨Z3735,Z7481,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,Z7638,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4939 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z6024,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2921 49),Z6870,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4138,Z7735,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5140 u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2040,Z6216,Z2040,Z2040⟩,⟨Z3208,Z7043,Z3208,Z3208⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4458 u120 120),Z7845,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R (R Z5413 u86 86) u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2252,Z6535,Z2252,Z2252⟩,⟨Z3328,Z7183,Z3328,Z3328⟩⟩,⟨⟨Z606,(R Z4748 u120 120),Z606,Z606⟩,⟨Z1447,(R (R Z5748 u96 96) u124 124),Z1447,Z1447⟩,⟨Z2479,Z6726,Z2479,Z2479⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7662,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R Z4980 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6083,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u42 Z2979 42),Z6907,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u86 86),Z7755,(R u65 Z227 65)⟩,⟨(R u24 Z1078 24),Z5189,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2135,(R Z6266 u104 104),Z2135,Z2135⟩,⟨Z3228,Z7081,Z3228,Z3228⟩⟩,⟨⟨Z459,(R Z4532 u96 96),Z459,Z459⟩,⟨(R u90 Z1322 90),Z5495,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2315,Z6571,Z2315,Z2315⟩,⟨Z3434,Z7227,Z3434,Z3434⟩⟩,⟨⟨Z643,(R Z4794 u86 86),Z643,Z643⟩,⟨Z1497,Z5834,Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6754,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3639,Z7361,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,Z7684,(R u65 Z70 65)⟩,⟨(R Z810 u96 96),(R Z5033 u120 120),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u102 Z1955 102),(R Z6142 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z3092 u52 52),Z6970,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4296 u86 86),Z7782,(R u102 Z286 102)⟩,⟨Z1094,(R Z5346 u86 86),Z1094,Z1094⟩,⟨(R u42 Z2152 42),Z6336,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3253 127),(R Z7121 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4640 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1338 90),Z5626,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2358,Z6625,Z2358,Z2358⟩,⟨Z3491,Z7246,Z3491,Z3491⟩⟩,⟨⟨Z692,(R Z4853 u96 96),Z692,Z692⟩,⟨(R u90 Z1532 90),Z5891,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2719 49),Z6818,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,Z7433,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,Z7710,(R u65 Z130 65)⟩,⟨Z917,(R Z5084 u86 86),Z917,Z917⟩,⟨Z1978,Z6188,Z1978,Z1978⟩,⟨(R u127 Z3164 127),Z7000,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4340,(R Z7818 u104 104),(R u79 Z343 79)⟩,⟨(R u24 Z1184 24),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2219,Z6472,Z2219,Z2219⟩,⟨(R u63 Z3270 63),Z7151,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z573,(R Z4710 u120 120),Z573,Z573⟩,⟨Z1389,Z5698,Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6669,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3551,Z7271,Z3551,Z3551⟩⟩,⟨⟨Z717,(R Z4895 u120 120),Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5992,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2779 u38 38),Z6835,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3756,Z7584,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7643,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4946 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,Z6032,Z1809,Z1809⟩,⟨(R u113 Z2943 113),Z6880,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4146 u96 96),Z7740,(R u84 Z184 84)⟩,⟨Z1046,(R (R Z5146 u96 96) u124 124),Z1046,Z1046⟩,⟨(R (R Z2053 u36 36) u38 38),Z6228,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3215,Z7049,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z415 1),(R Z4470 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,(R (R Z5417 u86 86) u124 124),Z1273,Z1273⟩,⟨Z2261,(R Z6543 u104 104),Z2261,Z2261⟩,⟨Z3355,Z7192,Z3355,Z3355⟩⟩,⟨⟨Z613,(R Z4757 u96 96),Z613,Z613⟩,⟨Z1465,(R (R Z5752 u96 96) u124 124),Z1465,Z1465⟩,⟨(R Z2502 u104 104),Z6733,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3598,(R Z7336 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7668 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R Z4991 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),Z6100,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),(R Z4263 u86 86),Z7761,(R u65 Z238 65)⟩,⟨Z1082,(R Z5315 u86 86),Z1082,Z1082⟩,⟨(R u42 Z2140 42),Z6278,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3235 63),Z7108,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4540 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u90 Z1326 90),(R Z5500 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2328,Z6584,Z2328,Z2328⟩,⟨Z3451,Z7232,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z648 79),(R Z4798 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,Z5853,Z1503,Z1503⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6759,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3645,(R Z7382 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4018,(R Z7690 u104 104),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5044 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1959 102),Z6148,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3096 u52 52),(R Z6975 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z300,(R (R Z4302 u86 86) u120 120),Z7790,Z300⟩,⟨(R u24 Z1130 24),(R (R Z5350 u86 86) u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2156 42),Z6412,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3257 127),Z7127,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4678,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1343,Z5643,Z1343,Z1343⟩,⟨(R u42 Z2367 42),(R Z6634 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3498,(R Z7250 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R Z4857 u96 96) u124 124),Z696,Z696⟩,⟨(R (R Z1550 u86 86) u96 96),Z5958,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2733 113),(R Z6822 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3710,(R Z7437 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z152,Z4092,(R Z7714 u104 104),Z152⟩,⟨(R u84 Z948 84),(R Z5091 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2001,Z6196,Z2001,Z2001⟩,⟨Z3182,(R Z7017 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z353,(R Z4358 u120 120),(R Z7823 u104 104),Z353⟩,⟨(R u24 Z1191 24),(R Z5392 u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨(R u63 Z3274 63),(R Z7157 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z581,Z4718,Z581,Z581⟩,⟨Z1394,(R Z5727 u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6676,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3559,(R Z7276 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z721,Z4900,Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6002 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),Z6842,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7596,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7648,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4950 u86 86) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1848 100),Z6054,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2953 113),Z6891,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,Z4170,Z7744,Z194⟩,⟨Z1065,Z5168,Z1065,Z1065⟩,⟨Z2121,Z6234,Z2121,Z2121⟩,⟨Z3220,Z7056,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z440 65),Z4494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,(R Z5443 u96 96),Z1287,Z1287⟩,⟨(R u100 Z2286 100),Z6551,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩,⟨⟨Z617,(R Z4765 u120 120),Z617,Z617⟩,⟨Z1478,(R Z5826 u124 124),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6741 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3615,Z7349,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7673,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R Z5007 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z6122,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3025 63),Z6921,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4269 u86 86) u96 96),(R Z7769 u104 104),(R Z269 u38 38)⟩,⟨Z1086,(R Z5322 u86 86),Z1086,Z1086⟩,⟨(R u42 Z2144 42),Z6291,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3241 63),Z7112,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4548 u96 96) u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1330 90),(R Z5507 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2345,Z6599,Z2345,Z2345⟩,⟨Z3458,Z7237,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),(R Z4810 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R Z5858 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z6772 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,Z7390,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,Z7695,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5052 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),Z6156,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3128 63),Z6982,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4306 u86 86) u124 124),(R Z7801 u104 104),(R u15 Z318 15)⟩,⟨Z1167,(R Z5359 u86 86),Z1167,Z1167⟩,⟨(R u42 Z2162 42),Z6446,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4688 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1362,(R Z5651 u120 120),Z1362,Z1362⟩,⟨Z2378,(R Z6640 u104 104),Z2378,Z2378⟩,⟨Z3505,Z7255,Z3505,Z3505⟩⟩,⟨⟨Z705,Z4879,Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5964,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6827,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7446 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4108,Z7722,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z969 u115 115),(R Z5125 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2022,Z6202,Z2022,Z2022⟩,⟨Z3195,Z7022,Z3195,Z3195⟩⟩,⟨⟨(R u24 Z372 24),Z4422,(R Z7829 u104 104),(R u24 Z372 24)⟩,⟨(R u24 Z1198 24),(R Z5404 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2240,Z6494,Z2240,Z2240⟩,⟨Z3318,Z7163,Z3318,Z3318⟩⟩,⟨⟨Z589,(R Z4732 u124 124),Z589,Z589⟩,⟨Z1413,(R Z5738 u96 96),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6696,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3575,Z7281,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),Z4908,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,Z6007,Z1712,Z1712⟩,⟨(R u127 Z2846 127),Z6847,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,(R Z7612 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,Z7632,(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R Z4919 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,Z6015,Z1783,Z1783⟩,⟨(R u24 Z2875 24),(R Z6867 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4126 u86 86),Z7729,(R u100 Z174 100)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5135 u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2029,Z6210,Z2029,Z2029⟩,⟨Z3201,Z7038,Z3201,Z3201⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4448,Z7839,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R (R Z5410 u86 86) u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2246 42),Z6512,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3325,Z7173,Z3325,Z3325⟩⟩,⟨⟨Z602,(R Z4740 u96 96),Z602,Z602⟩,⟨(R u90 Z1423 90),(R (R Z5744 u96 96) u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2476,Z6720,Z2476,Z2476⟩,⟨Z3586,Z7288,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7658,(R u65 Z31 65)⟩,⟨(R u79 Z755 79),Z4962,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1859 100),(R Z6075 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2965,Z6902,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4184 u124 124),(R Z7752 u104 104),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z5184 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z6256,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3225,Z7070,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z450 65),Z4510,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1319 90),(R (R Z5461 u96 96) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2304,Z6566,Z2304,Z2304⟩,⟨Z3420,Z7215,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4788 u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z5831,Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6749,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3632,Z7356,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3988 u86 86),Z7680,(R u65 Z67 65)⟩,⟨(R u79 Z789 79),Z5030,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,Z6134,Z1911,Z1911⟩,⟨(R (R Z3068 u115 115) u124 124),Z6944,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4290 u86 86),(R Z7778 u104 104),(R u102 Z277 102)⟩,⟨(R u24 Z1091 24),(R Z5340 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u42 Z2149 42),(R Z6323 u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3250 127),Z7118,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4634,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1335 90),(R Z5604 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2352,Z6612,Z2352,Z2352⟩,⟨Z3467,Z7242,Z3467,Z3467⟩⟩,⟨⟨Z689,(R Z4838 u96 96),Z689,Z689⟩,⟨(R Z1522 u26 26),Z5865,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2706 49),Z6808,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,Z7424,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,Z7704,(R u65 Z127 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5077 u86 86) u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6182,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z3154 127),Z6988,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4320,Z7808,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R (R Z5367 u86 86) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2214,Z6464,Z2214,Z2214⟩,⟨(R u63 Z3267 63),Z7139,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4700 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,(R Z5662 u96 96),Z1381,Z1381⟩,⟨(R u102 Z2389 102),Z6656,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3536,(R Z7265 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z714,(R Z4891 u120 120),Z714,Z714⟩,⟨(R u24 Z1617 24),Z5984,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2776 u38 38),(R Z6832 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3739,Z7485,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7639,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4940 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),Z6026,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2930 49),Z6873,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4140,Z7736,(R u84 Z179 84)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5143 u96 96),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2050,Z6218,Z2050,Z2050⟩,⟨Z3212,(R Z7046 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z406,(R Z4460 u120 120),Z7848,Z406⟩,⟨(R u90 Z1267 90),(R Z5414 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2254 42),Z6536,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩,⟨⟨Z607,(R Z4749 u124 124),Z607,Z607⟩,⟨Z1452,(R Z5749 u96 96),Z1452,Z1452⟩,⟨Z2492,Z6727,Z2492,Z2492⟩,⟨Z3593,Z7296,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7665,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4986,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6084,Z1871,Z1871⟩,⟨(R Z2987 u26 26),Z6908,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4256 u86 86),Z7757,(R u65 Z232 65)⟩,⟨(R u24 Z1079 24),(R (R Z5190 u120 120) u124 124),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 Z2137 42),Z6270,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3229,Z7095,Z3229,Z3229⟩⟩,⟨⟨Z460,(R Z4534 u96 96),Z460,Z460⟩,⟨(R u90 Z1323 90),(R Z5496 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2317,(R Z6575 u104 104),Z2317,Z2317⟩,⟨Z3437,Z7228,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z645 79),(R Z4795 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R (R Z5835 u120 120) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6755,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3641,(R Z7363 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,Z7687,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5035,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),(R Z6143 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z3093 u52 52),Z6971,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4298 u86 86),Z7783,(R u102 Z288 102)⟩,⟨Z1095,(R Z5347 u86 86),Z1095,Z1095⟩,⟨(R u42 Z2153 42),Z6342,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3254 127),Z7123,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4644 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1339 90),Z5628,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u42 Z2360 42),Z6628,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3493,Z7247,Z3493,Z3493⟩⟩,⟨⟨Z693,(R Z4854 u96 96),Z693,Z693⟩,⟨(R u90 Z1533 90),Z5931,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2727 113),Z6819,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,Z7434,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z139,Z4076,Z7711,Z139⟩,⟨(R Z938 u20 20),(R (R Z5085 u86 86) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1980,Z6190,Z1980,Z1980⟩,⟨(R u127 Z3165 127),(R Z7002 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4348,(R Z7819 u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1185 24),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2223,Z6474,Z2223,Z2223⟩,⟨(R u63 Z3271 63),(R Z7152 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z574,(R Z4712 u120 120),Z574,Z574⟩,⟨Z1390,Z5704,Z1390,Z1390⟩,⟨Z2401,Z6670,Z2401,Z2401⟩,⟨Z3553,(R Z7272 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z718,Z4897,Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5995,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2787 102),Z6837,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3758,Z7586,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7645 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4947 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u115 115),Z6036,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u113 Z2946 113),Z6884,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4148 u96 96),(R Z7741 u104 104),(R u100 Z185 100)⟩,⟨Z1048,(R Z5147 u96 96),Z1048,Z1048⟩,⟨(R (R Z2056 u36 36) u38 38),Z6230,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3217,Z7051,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1274,(R Z5432 u96 96),Z1274,Z1274⟩,⟨(R u100 Z2273 100),(R Z6544 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩,⟨⟨Z614,Z4760,Z614,Z614⟩,⟨Z1466,Z5823,Z1466,Z1466⟩,⟨Z2503,Z6736,Z2503,Z2503⟩,⟨Z3602,Z7338,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7669 u104 104),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z5001,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),Z6102,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3019 63),Z6913,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4264 u86 86),Z7762,(R u65 Z239 65)⟩,⟨Z1083,(R (R Z5316 u86 86) u96 96),Z1083,Z1083⟩,⟨(R u42 Z2141 42),Z6280,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3237 63),Z7109,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4542 u96 96) u120 120),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u90 Z1327 90),(R Z5503 u120 120),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2342,Z6587,Z2342,Z2342⟩,⟨Z3452,Z7233,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),(R Z4802 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,(R Z5855 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6762,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3647,Z7383,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,Z7691,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5045 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1960 102),Z6150,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3097 u52 52),Z6977,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4303 u86 86) u120 120),Z7793,(R u15 Z308 15)⟩,⟨(R u24 Z1135 24),(R Z5351 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u42 Z2157 42),Z6415,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3258 127),Z7128,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4680,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1345,(R Z5647 u120 120),Z1345,Z1345⟩,⟨(R Z2372 u38 38),(R Z6635 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3500,Z7251,Z3500,Z3500⟩⟩,⟨⟨Z697,(R Z4858 u96 96),Z697,Z697⟩,⟨Z1553,Z5959,Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6823,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3713,Z7439,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4098,(R Z7716 u104 104),(R Z162 u20 20)⟩,⟨(R u84 Z949 84),(R Z5099 u120 120),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2002,Z6198,Z2002,Z2002⟩,⟨Z3184,(R Z7018 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u24 Z365 24),(R Z4360 u120 120),(R Z7825 u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1192 24),(R Z5393 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2236,Z6488,Z2236,Z2236⟩,⟨(R u127 Z3293 127),Z7158,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z585,Z4720,Z585,Z585⟩,⟨Z1400,(R Z5728 u96 96),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6684,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3560,(R Z7277 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z722,(R (R Z4901 u120 120) u124 124),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),Z6843,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,(R Z7598 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,Z7650,(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4951 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6056,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u113 Z2955 113),(R Z6894 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4172,Z7747,(R u1 Z200 1)⟩,⟨Z1069,(R Z5169 u120 120),Z1069,Z1069⟩,⟨Z2122,Z6242,Z2122,Z2122⟩,⟨Z3221,Z7057,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1315 90),(R Z5456 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6552,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩,⟨⟨Z618,(R Z4766 u124 124),Z618,Z618⟩,⟨Z1480,Z5827,Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6742,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3616,Z7351,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,Z7674,(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R Z5008 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z6124,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3037 63),(R Z6925 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4270 u86 86) u96 96),Z7770,(R Z270 u38 38)⟩,⟨(R u24 Z1087 24),(R Z5323 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2145 42),Z6302,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3242 63),Z7113,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4550 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1331 90),(R Z5587 u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2347,Z6600,Z2347,Z2347⟩,⟨Z3460,Z7238,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),(R Z4811 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,Z5859,Z1514,Z1514⟩,⟨(R u49 Z2550 49),Z6781,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3663,Z7391,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,Z7696,(R u65 Z116 65)⟩,⟨Z864,(R (R Z5054 u120 120) u124 124),Z864,Z864⟩,⟨(R u102 Z1970 102),Z6166,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3140 63),Z6983,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4307 u86 86) u124 124),(R Z7802 u104 104),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z5360 u86 86) u120 120),Z1168,Z1168⟩,⟨Z2189,Z6450,Z2189,Z2189⟩,⟨(R u127 Z3263 127),Z7132,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4692,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R Z5655 u96 96),Z1364,Z1364⟩,⟨(R u102 Z2382 102),(R Z6647 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3506,Z7256,Z3506,Z3506⟩⟩,⟨⟨Z708,(R Z4880 u120 120),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5966,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6828,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,(R Z7470 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4110 u120 120),Z7723,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z5127 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2024 u104 104),Z6204,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3196,Z7026,Z3196,Z3196⟩⟩,⟨⟨Z380,Z4424,(R Z7832 u104 104),Z380⟩,⟨(R u24 Z1202 24),(R (R Z5405 u86 86) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2241,Z6496,Z2241,Z2241⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩,⟨⟨Z590,Z4733,Z590,Z590⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5739 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6700,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3578,Z7282,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z729 15),Z4909,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6008,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R Z6849 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3774,(R Z7613 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35160 ok35160)
