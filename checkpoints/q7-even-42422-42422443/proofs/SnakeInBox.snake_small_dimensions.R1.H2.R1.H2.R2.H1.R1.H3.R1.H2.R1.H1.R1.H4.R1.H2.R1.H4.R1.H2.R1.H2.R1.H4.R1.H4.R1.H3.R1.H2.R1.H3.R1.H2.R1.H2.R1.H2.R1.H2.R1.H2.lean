import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8707745989688981749780) (lf 57349)) (node (lf 4362346513) (lf 7896017197248293535772) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 9298239977124063477814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057873069) (lf 945860937054306354) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731907717) (lf 3375481) (lf 990889780730888242) (lf 9731907717)) (node (lf 1351112876580225036) (lf 94563637493800) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 63227757764691) (lf 8855446071655795523656) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 945866978798223434) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 878304194132918326) (lf 990900777458040902) (lf 10805715085)) (node (lf 64325255864341) (lf 1135026961187029032) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 882810539452432392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 7231925392399170682888) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 9150359758868735950864) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 9297996778346138517550) (lf 33539064504365) (lf 33539064504365)) (node (lf 958565) (lf 882786897200971796) (lf 958565) (lf 958565)) (node (lf 3375389) (lf 882782497342455820) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3277139) (lf 801732000922091558) (lf 1597575)) (node (lf 15369412781) (lf 8264979100320919928860) (lf 15369412781) (lf 15369412781)) (node (lf 1646791) (lf 131953878499386) (lf 1646791) (lf 1646791)) (node (lf 7449960495) (lf 1062972119954849848) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 3539327) (lf 1062947376379822130) (lf 1155085)) (node (lf 11745452199) (lf 900818886352863272) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158293) (lf 136353804124246) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 1062970465587028060) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013723795) (lf 109964249694280) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 74774576095240) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 909801896486076424) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025421) (lf 8265042144118633463824) (lf 33537051025421) (lf 33537051025421)) (node (lf 95507501207548606221221916) (lf 102266661453876) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040911015) (lf 1062930883168428052) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 1062926485658894348) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3440993) (lf 8707745999584586399782) (lf 1155205)) (node (lf 100067236438150) (lf 9298059818845317169180) (lf 100067236438150) (lf 100067236438150)) (node (lf 1053962173398212802) (lf 113262583201856) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974511) (lf 12818743356) (lf 1974511) (lf 1974511))) (node (node (lf 702640716170477700) (lf 1008913529384468508) (lf 8707854095871248138296) (lf 702640716170477700)) (node (lf 105564794618000) (lf 12482723880) (lf 105564794618000) (lf 105564794618000)) (node (lf 14430036119) (lf 1008923970718318676) (lf 14430036119) (lf 14430036119)) (node (lf 16846315739) (lf 8117197971152999383048) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 113262784577614) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 9297996777246626889772) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827031) (lf 76972189777932) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 909801899304763400) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682637) (lf 837755296490520604) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 9298059832039456702516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605658701896) (lf 105014501474342) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3309875) (lf 7453250299084138692628) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 7748515309948968140842) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 8265123215508996046876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174932169) (lf 9150666030031676768320) (lf 16174932169) (lf 16174932169)) (node (lf 68727597867123) (lf 1062972120760156228) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 138551552344104) (lf 7453376426261984362564) (lf 13892706439)) (node (lf 133603213615283) (lf 1080973869248479272) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 122605479125012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 6567788562548890320904) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642887) (lf 7084252365015470014480) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 119858310889516) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 122604942688268) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 6789149493632830849036) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 774704903452196892) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 864791189650931766) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1062942977796333610) (lf 16040943819) (lf 16040943819)) (node (lf 3309885) (lf 7453313349478921994260) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 909808496374530068) (lf 548869)) (node (lf 10805813393) (lf 6863008536317934354460) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 864793388674187322) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091565) (lf 105015708975160) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885787659) (lf 3539321) (lf 7453367409167124955186) (lf 2885787659)) (node (lf 11611234445) (lf 1080958476085461032) (lf 11611234445) (lf 11611234445)) (node (lf 102158438002440724053245970) (lf 119860592590926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 1062960575552520266) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 981891933365026870) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 1117024657037197352) (lf 12148170901) (lf 12148170901)) (node (lf 53332555816989) (lf 1004411577682149384) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 8707664918298619166728) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 9297969740255699828752) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 900815588623450158) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 1004411578487455764) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873778601320824964) (lf 3424599) (lf 8117396146029278461990) (lf 873778601320824964)) (node (lf 15302230148) (lf 7379562406379015110684) (lf 15302230148) (lf 15302230148)) (node (lf 13490495625) (lf 1135009369000935482) (lf 13490495625) (lf 13490495625)) (node (lf 16175194347) (lf 107764957872188) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 13087408144) (lf 945857082320977976) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 1080962874132037672) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 138553095848026) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477880) (lf 129750157590623) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161436819) (lf 1135017070347386952) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 7379517379178834346028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155868) (lf 860278797688422412) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034785) (lf 74774575808520) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 123154966773776) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 860280998456541222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309867) (lf 747678906030800916) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3539297) (lf 801734196187250730) (lf 1613957)) (node (lf 1035927981531652230) (lf 119857237147676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 123158187999296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986913395) (lf 891820484734795844) (lf 7986913395) (lf 7986913395))) (node (node (lf 774704907479523460) (lf 107214061027368) (lf 909834881834975292) (lf 774704907479523460)) (node (lf 131954281644176) (lf 1135009369000722472) (lf 131954281644176) (lf 131954281644176)) (node (lf 1843415) (lf 1080987063388209236) (lf 1843415) (lf 1843415)) (node (lf 16846119099) (lf 6272559592575707807752) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 1080977173353726030) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 8265006130714777223212) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457348640) (lf 1004410478438940684) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3187075) (lf 1062924286635638792) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 85767544438812) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 123157382692916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605658472488) (lf 860288695306485802) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3506485) (lf 6789203541226405904404) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 8707755008982864412714) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 9150593952646429409308) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174932113) (lf 13422461000) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867061) (lf 909835982755938374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 1116987273641295907) (lf 891820486144081988) (lf 9346855575561)) (node (lf 1089971177462849682) (lf 688168) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510733439131) (lf 630578720997998600) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 8707610875103090622472) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416376969) (lf 8855139796094808195088) (lf 12416376969) (lf 12416376969)) (node (lf 102816351084699) (lf 138550008840236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 860280997248581652) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 747674511742386188) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 9150359765465805717532) (lf 1269911) (lf 1269911)) (node (lf 11953868501719538221060) (lf 109963377180726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9224444023324234301610) (lf 122606955954218) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 828743703081713684) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 8707854076080038838292) (lf 548875)) (node (lf 1581217) (lf 819740899725983772) (lf 1581217) (lf 1581217)) (node (lf 8486466154191170060422) (lf 9298023806540972556346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399415980) (lf 891817741928415288) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10403029131) (lf 3391869) (lf 882803391284674610) (lf 10403029131)) (node (lf 15906218125) (lf 819750793317302312) (lf 15906218125) (lf 15906218125)) (node (lf 1089988771729391762) (lf 14362001492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 122609103437898) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 900827140340645946) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 7379481350381815316524) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 945830694914506760) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 7305739390291907379208) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 7379562399781945344016) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 136351119769646) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 945860935041040404) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 8707745985290935238668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 891803990382575654) (lf 4630585349)) (node (lf 30239724216359) (lf 8855301932278463594524) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174300683) (lf 9298167921729048674362) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943791) (lf 108858027065404) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997285959254020) (lf 878296495806578716) (lf 7305793459875714990136) (lf 9887652997285959254020)) (node (lf 16174669997) (lf 900819985864507432) (lf 16174669997) (lf 16174669997)) (node (lf 12618104422856248672326) (lf 136355548954736) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 6272523563778688778248) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931262867980292) (lf 14362894422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 9297978762848117375020) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295900) (lf 765688908842614796) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657838145) (lf 8707745983091911983112) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 8855446040869469945872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 8043645206227906461748) (lf 516143) (lf 516143)) (node (lf 8121016361) (lf 882810541465698342) (lf 8121016361) (lf 8121016361)) (node (lf 3408175) (lf 8117315071340380995604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617434119) (lf 3260771) (lf 828755793951522858) (lf 2617434119)) (node (lf 3825541129) (lf 138548935098396) (lf 3825541129) (lf 3825541129)) (node (lf 13893198023) (lf 1008911876090396736) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 1004413780731969604) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 109964249595944) (lf 107759924707388) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 1008911876090232872) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1843401) (lf 8855446079352376918102) (lf 1843401) (lf 1843401)) (node (lf 68727732019293) (lf 7231790284410349322248) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 109962706092076) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843421) (lf 945832893937762316) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 6789068428839538032652) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 1116978477548240924) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 1008905279020630068) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 7453286327881157722132) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 990885384295252010) (lf 9740061023700435124228)) (node (lf 1053937981860438154) (lf 9298275991627431346204) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16175079569) (lf 131954818023496) (lf 16175079569) (lf 16175079569)) (node (lf 112434676557187077582389300) (lf 1004418178912763974) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784712) (lf 927848737299611694) (lf 8707809066472044118084) (lf 1224996691971784712)) (node (lf 33538930286643) (lf 16107044904) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 1004384089891045384) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946140) (lf 765686707470549000) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12416360585) (lf 900799095143464976) (lf 12416360585) (lf 12416360585)) (node (lf 1126004372998078634) (lf 9150548925446248644652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 801717703512834060) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 125357748953282) (lf 123157516910646) (lf 125357748953282) (lf 125357748953282)) (node (lf 68727060930605) (lf 882810542271004722) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 945837291111677972) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 765703200144965670) (lf 1204357)) (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 9150485882748046737466) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 1004418177973239864) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3383707) (lf 8707809056576439468082) (lf 13624270987)) (node (lf 61026049810471) (lf 1135002771930857512) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045651) (lf 16643981396) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 1062964968028889170) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 1135014320964337722) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7379508371979579588652) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861204) (lf 1062954524547579912) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 8707691939896383438856) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 9298023783451228373008) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 819754093865517108) (lf 33538661785629) (lf 33538661785629)) (node (lf 843815) (lf 990873288258060308) (lf 843815) (lf 843815)) (node (lf 3227943) (lf 8117513225325939146764) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 900805693018800156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 900825484228100160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 120952655151164) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 900827138327379996) (lf 8707746009480191049784) (lf 86321394720901)) (node (lf 12953428113) (lf 1116992771199516712) (lf 12953428113) (lf 12953428113)) (node (lf 14430134471) (lf 1008919572671791182) (lf 14430134471) (lf 14430134471)) (node (lf 16980599027) (lf 7231754255613330292744) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981059645553156100) (lf 16107724912) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023607) (lf 837764094328520748) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1004400582834143244) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 8707754990291166740488) (lf 17249050817) (lf 17249050817))) (node (node (lf 86322065875085) (lf 9298275985030361579536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 109963242962996) (lf 1564847) (lf 1564847)) (node (lf 8121098313) (lf 1004418176765280294) (lf 8121098313) (lf 8121098313)) (node (lf 3522863) (lf 6789167512429386874900) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 909820588183748650) (lf 10134560903)) (node (lf 25841543503883) (lf 1008892084881096732) (lf 25841543503883) (lf 25841543503883)) (node (lf 13893165199) (lf 9298140903429819285568) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 119859854393384) (lf 990907372917112892) (lf 13892722831)) (node (lf 102816619602099) (lf 13422362664) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8117233999950018412552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1761431) (lf 1117024662070427760) (lf 1761431) (lf 1761431)) (node (lf 1531963) (lf 9150485875051465343020) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1062954524816015372) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7748299120674179547148) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 6862963500321660567580) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9150422830154240180278) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1004413778987139114) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 801722105317441556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152083120300038) (lf 3277173) (lf 882803388063383602) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 837764092583575592) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429406352) (lf 981894675970031688) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676557187076642734132) (lf 1062972120894373958) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1187983) (lf 13087703092) (lf 1062957271984472132) (lf 1187983)) (node (lf 64325524299827) (lf 136347495596072) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675210) (lf 860285394489851912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 8707628889501600137224) (lf 1056879) (lf 1056879))) (node (node (lf 1319049) (lf 1008885487810969616) (lf 1319049) (lf 1319049)) (node (lf 35738222026805) (lf 9298167914032467279916) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 105013293056020) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 828739301277106188) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627507527822) (lf 7379508363183486566428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1116992771199762486) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 891817741525762098) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260741) (lf 7305793440084505690132) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 882786898610257940) (lf 90117)) (node (lf 6509830161) (lf 8043591149838238384156) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 9298276005921082507318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639725) (lf 1004423675128807474) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490069641) (lf 3424633) (lf 1062947375842558002) (lf 13490069641)) (node (lf 1417387) (lf 963864884028997672) (lf 1417387) (lf 1417387)) (node (lf 50033618214931) (lf 9150593976835685220424) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896983) (lf 1004418179181199434) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187981) (lf 900827140072210486) (lf 990907374527807570) (lf 1187981)) (node (lf 64325524299797) (lf 1080987063388209192) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 882780300131205128) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 7305712368694143107080) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 7084360451406527102992) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 7379562416274619760686) (lf 33539064504349) (lf 33539064504349)) (node (lf 827461) (lf 1004410478975811604) (lf 827461) (lf 827461)) (node (lf 3391773) (lf 945832893065166860) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3342675) (lf 828753594928267302) (lf 1204363)) (node (lf 15369412741) (lf 8855274910680699322396) (lf 15369412741) (lf 15369412741)) (node (lf 13490512009) (lf 136351925076026) (lf 13490512009) (lf 13490512009)) (node (lf 7449927759) (lf 105015709433912) (lf 7449927759) (lf 7449927759))) (node (node (lf 15944059559947) (lf 1597475) (lf 882806686598266936) (lf 15944059559947)) (node (lf 11745452175) (lf 12080021544) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 138552827412566) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 1062972122370768988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 963880284506996808) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 860268902083624972) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 945830694041911304) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537319477269) (lf 9150485859658302554128) (lf 33537319477269) (lf 33537319477269)) (node (lf 95509714830349899919687724) (lf 837768492375031860) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16577781959) (lf 1062972117538930708) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 6272640663966070390804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 882796794214907942) (lf 13221601413)) (node (lf 126456052433063) (lf 113260167282716) (lf 126456052433063) (lf 126456052433063)) (node (lf 981897982089117834) (lf 12885590080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974509) (lf 7785406524) (lf 1974509) (lf 1974509))) (node (node (lf 774698310208405636) (lf 1080971123422527516) (lf 990893080876646456) (lf 774698310208405636)) (node (lf 131954281660588) (lf 102260219002920) (lf 131954281660588) (lf 131954281660588)) (node (lf 135804116066455) (lf 1008926169741606996) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 8707493781512778776584) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147990677) (lf 963883583041880142) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023593) (lf 7379562415175108132908) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 122604942229516) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 8117513223126915891208) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572181645) (lf 864776894657396764) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 12080283700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605658701864) (lf 91267250511910) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3326259) (lf 8117333085738890510356) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 8117450191423830261802) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 9150566931048665137180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893181585) (lf 9298239982621621616704) (lf 13893181585) (lf 13893181585)) (node (lf 66528306159701) (lf 107764958265412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892968591) (lf 11543085091) (lf 7748524331441874059332) (lf 13892968591)) (node (lf 102816619585683) (lf 1117002666804314152) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 107764958093380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 747672308961034248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 7379400270195359711248) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 123156845821996) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 860278798225293332) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 747674507984289804) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 8043555121041219354652) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 1062972119015325738) (lf 16846250187) (lf 16846250187)) (node (lf 3326269) (lf 7748461254658811691028) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 8117513229723985657876) (lf 90119)) (node (lf 12953329821) (lf 7084369465202851627036) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 8265006138411358617658) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590573) (lf 882810542673657912) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5033271307) (lf 3187075) (lf 7748515314347014651954) (lf 5033271307)) (node (lf 15906218155) (lf 1116987273641295912) (lf 15906218155) (lf 15906218155)) (node (lf 102158438020455122562727954) (lf 123159127523406) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 1062960569982378058) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 12416622741) (lf 1135039055815114792) (lf 12416622741) (lf 12416622741)) (node (lf 68725718605909) (lf 909801897895477256) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 801715508247674888) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 9297978747454954586128) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 11677630510) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 909832138022010900) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3490135) (lf 8707691956389057855526) (lf 1089541)) (node (lf 15302295684) (lf 105563585773596) (lf 15302295684) (lf 15302295684)) (node (lf 1646729) (lf 8265123232001670463546) (lf 1646729) (lf 1646729)) (node (lf 16175194343) (lf 107758515421244) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 85764591607836) (lf 990893079265771576) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 1135006070465789992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 131956428636256) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 129757338304620) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 747674510333100044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 7453367386077380771848) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 136349106503696) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 105565196386356) (lf 532543) (lf 532543)) (node (lf 8121098343) (lf 860285396503117862) (lf 8121098343) (lf 8121098343)) (node (lf 3326251) (lf 7231871355800711905300) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3162467) (lf 7231925411090868355114) (lf 1105927)) (node (lf 31338833174537) (lf 123155772080156) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 131954281152576) (lf 1695823) (lf 1695823)) (node (lf 8255348851) (lf 1004411581708681284) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973575) (lf 107214463729704) (lf 945863679390810172) (lf 1140973575)) (node (lf 1466419) (lf 900825483422728232) (lf 1466419) (lf 1466419)) (node (lf 16711868617) (lf 1117015860944044116) (lf 16711868617) (lf 16711868617)) (node (lf 9298289549712696230074) (lf 6567707497755597504520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 1135020368882270286) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 8855301941074556616748) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 891789698409218060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 981870486713860124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 131953475846196) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605524254760) (lf 1004403883382341674) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3359031) (lf 801722101559345172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3285391) (lf 891806192492920874) (lf 1122313)) (node (lf 102816082649227) (lf 9298167905236374257692) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079625) (lf 117661166649416) (lf 16175079625) (lf 16175079625)) (node (lf 66528305913909) (lf 1004413780866187334) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 18143082815497) (lf 878300895061114926) (lf 8117477227315245695044) (lf 18143082815497)) (node (lf 1089973376486105234) (lf 14362001448) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003542139083) (lf 1004379691844468744) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 747672312719130632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237129) (lf 774698303698042896) (lf 1237129) (lf 1237129)) (node (lf 138001260109979) (lf 1008900880974118956) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 765693306889125908) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 6789167508031340363788) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 9297933718055750565916) (lf 1269903) (lf 1269903)) (node (lf 11953940559313576148996) (lf 900819986669961270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 860288695843356722) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 882786895388966932) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 990873289667346452) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 8264961085922410414108) (lf 1843361) (lf 1843361)) (node (lf 8486466157489704943750) (lf 109963645616186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598572) (lf 909832140437930040) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476770955) (lf 3416479) (lf 8707755013380910923826) (lf 11476770955)) (node (lf 15906218125) (lf 837765192095219752) (lf 15906218125) (lf 15906218125)) (node (lf 1089990970752647314) (lf 14630469716) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 990907373118521426) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422773267) (lf 13087752250) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 6715425585324827770924) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 1004418174752014344) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 7453313342881852227592) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 138550143057966) (lf 35738221912093) (lf 35738221912093)) (node (lf 909415) (lf 945837291984273428) (lf 909415) (lf 909415)) (node (lf 3522847) (lf 882782500563746828) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 990883183661121574) (lf 1409392645)) (node (lf 30239724199943) (lf 9150449837458353291292) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 9298239979323086733370) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 115461539381308) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 878297595318222876) (lf 7453367412465659838520) (lf 9887652997286160605188)) (node (lf 12953444497) (lf 12214255656) (lf 12953444497) (lf 12953444497)) (node (lf 12617996332616565440534) (lf 138554572243056) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255332411) (lf 6567671468958578475016) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182981059645553156114) (lf 14631329882) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 31339772813353) (lf 7084387488397454164012) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 1004396184787566604) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 882780301540491272) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280076) (lf 9150593946049359642640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (node (lf 8121098341) (lf 882796792805621798) (lf 8121098341) (lf 8121098341)) (node (lf 3440943) (lf 8707610881700160389140) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 7453313361573549899818) (lf 4764917767)) (node (lf 1333096278779019272) (lf 7896134290838605381660) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16040714443) (lf 1080969471202066496) (lf 16040714443) (lf 16040714443)) (node (lf 8255332403) (lf 945863686705791044) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 1597480) (lf 909835981346619452) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 1080969471201902632) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2040033) (lf 8855446081551400173658) (lf 2040033) (lf 2040033)) (node (lf 70926889558125) (lf 7305577260705321746440) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237139) (lf 1135026965952036954) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 7600959372857044434988) (lf 16711622837) (lf 16711622837)) (node (lf 17248821469) (lf 1004418175020449804) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 666609714691473420) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 1134992876326158364) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 1135006070466052148) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 882798991828877354) (lf 7449960523) (lf 7449960523)) (node (lf 3359035) (lf 7748434233061047418900) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3506545) (lf 1062942978333311018) (lf 9740205138888510980100)) (node (lf 1053944578930204810) (lf 783720896249823272) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131956429406408) (lf 136352864600136) (lf 131956429406408) (lf 131956429406408)) (node (lf 112434676557187077582258228) (lf 990900776048754758) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1224996691971768328) (lf 878301994975412276) (lf 945863681672626244) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 16643981352) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410684874907) (lf 860278797419986952) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 7231889363602151653384) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1220745) (lf 9664004112) (lf 1220745) (lf 1220745)) (node (lf 1126004372998078618) (lf 8265123224305089069100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 860288693830090772) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7231925394598193938444) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 783712102706954268) (lf 1564823) (lf 1564823)) (node (lf 109964384813188) (lf 136351656640566) (lf 109964384813188) (lf 109964384813188)) (node (lf 13429788193594314408036) (lf 882803389875388466) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 990873288056471572) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 8707628905994274553894) (lf 1597573)) (node (lf 352291) (lf 7379535384781250838556) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 9298059835337991585850) (lf 4899528713) (lf 4899528713)) (node (lf 7584211023) (lf 1004423675531460664) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3408255) (lf 945853786067976242) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 819754091852234792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 16912449620) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 1062972121699680338) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 98967589650476) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983196) (lf 1062924286098661384) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958079) (lf 828737106011947016) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 109960827043856) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 9297978767246163886132) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986798631) (lf 1004423673115541524) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 945832895347048460) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3318163) (lf 7453367402570055188518) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 8265042150715703230492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 8855337980866691924032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 122610311200828) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293082253) (lf 10469269532) (lf 882806689819557944) (lf 95118293082253)) (node (lf 16174817453) (lf 1135007169977434152) (lf 16174817453) (lf 16174817453)) (node (lf 16577650899) (lf 1135020364117213262) (lf 16577650899) (lf 16577650899)) (node (lf 16980599019) (lf 7305541231908302716936) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 16644595832) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 8264979109117012951084) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 860288693293219852) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 891787500795248648) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 774704900767809564) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 900818887158333492) (lf 1581121) (lf 1581121)) (node (lf 8121098281) (lf 1004423674323501094) (lf 8121098281) (lf 8121098281)) (node (lf 3162419) (lf 765693304540315668) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 93466273480746) (lf 11208302727)) (node (lf 58827026571307) (lf 1080949679992766492) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714383) (lf 8855446067257749012544) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 1004423676336767044) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 123158389325864) (lf 115456506216508) (lf 11745222795)) (node (lf 100617462112403) (lf 109956800512040) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 9150666047623862812768) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 8707529810309797806088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159251) (lf 702640709391581200) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9298059827641410191404) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1062926485121916940) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 8707529812508821061644) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 7084324429206577840156) (lf 188431) (lf 188431)) (node (lf 680003) (lf 9297996782744185028662) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1004418177033715754) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 828743699323617300) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205152083120300036) (lf 3309941) (lf 891810587452342322) (lf 9740205152083120300036)) (node (lf 59927477723179) (lf 864785690750451752) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080987069697294480) (lf 1008916274136907848) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023543) (lf 108864469893190) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 963877534721294388) (lf 7748542346939895201862) (lf 9731940489)) (node (lf 64324987412501) (lf 138546787287080) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 1004400582565707784) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 765686711228645384) (lf 1007735) (lf 1007735))) (node (node (lf 1515681) (lf 1134986279256391696) (lf 1515681) (lf 1515681)) (node (lf 35738222026797) (lf 9298276000423524368428) (lf 35738222026797) (lf 35738222026797)) (node (lf 1089999768121016514) (lf 81370236289044) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 7231952416195958210572) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 98966515908636) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 1135007169977679926) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590572) (lf 891810589130145842) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293509) (lf 7453367392674450538516) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 891794097865015316) (lf 155653)) (node (lf 6510092321) (lf 8264952078723155656732) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 7379562422871689527354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091621) (lf 105015306780722) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900799099506311300) (lf 3449251) (lf 97864319991858) (lf 900799099506311300)) (node (lf 11611234445) (lf 981879282806915112) (lf 11611234445) (lf 11611234445)) (node (lf 63227757748243) (lf 9298167929425630068808) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 990902975072010314) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187977) (lf 13087719478) (lf 1062964968565866578) (lf 1187977)) (node (lf 11363716799950966136852) (lf 1117015860944044072) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332555817045) (lf 1004410478170505224) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 7748434226463977652232) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 7379508356586416799760) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 105564793733166) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 891817739512496148) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 1062926485121630220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3424597) (lf 7231952430489609371686) (lf 1597579)) (node (lf 12081004676) (lf 9150422815860589019164) (lf 12081004676) (lf 12081004676)) (node (lf 13490512009) (lf 138550948364346) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 101162855161912) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 878287698908119056) (lf 891813885987225656) (lf 15944059559941)) (node (lf 16040452267) (lf 98961684070440) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 123159932829786) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 122610311397468) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 981894683016511560) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 666609717040283660) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 990866690986704904) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129505521677) (lf 9664364560) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714816837451367415836) (lf 8264979113515059462196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781927) (lf 105013293514772) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 6567788569145960087572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3490145) (lf 945847188998209574) (lf 1220741)) (node (lf 126455515504774) (lf 10469670940) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053955576127045770) (lf 117660629778496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2105585) (lf 14966227004) (lf 2105585) (lf 2105585))) (node (node (lf 774704907479523466) (lf 94560953106467) (lf 1062950674914705464) (lf 774704907479523466)) (node (lf 131953073684624) (lf 1008908577555300392) (lf 131953073684624) (lf 131953073684624)) (node (lf 9076798001593970114710) (lf 1117012562409111636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 630578722407284744) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925125) (lf 981897981551394894) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 105564659515436) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 882810539720867852) (lf 1843297) (lf 1843297)) (node (lf 9482761497348356702400) (lf 945830696323792904) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 720662262378037388) (lf 900805692213231644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788228421268288241696) (lf 117659824472116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160192310947151912) (lf 122606687518758) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3424565) (lf 8707628896098669903892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 8707746001783609655338) (lf 13355901063)) (node (lf 102816082665643) (lf 9298140883638609985564) (lf 102816082665643) (lf 102816082665643)) (node (lf 16175079631) (lf 9298276011418640646208) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867109) (lf 107759924928580) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7600842263877932630150) (lf 11543273516) (lf 8117459212916736180292) (lf 7600842263877932630150)) (node (lf 837769598330101906) (lf 1135017065582231592) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 121510733439179) (lf 122609103093823) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 7231871349203642138632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376981) (lf 85771570872336) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 131952938975276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 747678908379611156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7231871351402665394188) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 8264916049926136627228) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 105014769909802) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 8117396136133673811988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 8707809040083765051412) (lf 155655)) (node (lf 15100813469) (lf 7379517370382741323804) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 8855301948771138011194) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368016167084) (lf 882806688410271800) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033517067) (lf 3219847) (lf 8117450195821876772914) (lf 5033517067)) (node (lf 1417357) (lf 1135001672419213352) (lf 1417357) (lf 1417357)) (node (lf 1089990970954113218) (lf 136353267253326) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 1080971125167358006) (lf 5570207763) (lf 5570207763)) (node (lf 101167217918100) (lf 1135043453861691432) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398294557) (lf 1004413776705437704) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 828737102253850632) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 7084387473004291375120) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 123156980039726) (lf 35738221977645) (lf 35738221977645)) (node (lf 1941733) (lf 909808494965243924) (lf 1941733) (lf 1941733)) (node (lf 3359007) (lf 7748515293456293724172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3359067) (lf 828753598686363686) (lf 872488965)) (node (lf 125356406571140) (lf 864776895999770652) (lf 125356406571140) (lf 125356406571140)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 122608700391484) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 85766403588124) (lf 1062950674377441336) (lf 9887652990688889487364)) (node (lf 12953444525) (lf 837769590141796392) (lf 12953444525) (lf 12953444525)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 5460866824533992112136) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801187861) (lf 688163) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 819749695819005996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 1004393985764278284) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 7748515291257270468616) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 138548129792016) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 864790090139303988) (lf 516155) (lf 516155)) (node (lf 7584145449) (lf 860288695038050342) (lf 7584145449) (lf 7584145449)) (node (lf 3457325) (lf 7453232284685629177876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 8707664936990316838954) (lf 2617319431)) (node (lf 3825541159) (lf 131951865233436) (lf 3825541159) (lf 3825541159)) (node (lf 12322920488879339945998) (lf 136352327729216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 909834889686761540) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 107214597963816) (lf 990899676335603772) (lf 3154255887)) (node (lf 32439284441139) (lf 12885426216) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761481) (lf 1135039055815114836) (lf 1761481) (lf 1761481)) (node (lf 2072701) (lf 6789068426640514777096) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 123158389325908) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 9150449846254446313516) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1004411577950584844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1008892084880736284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 136351522422836) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 105014769451050) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 7231925398996240449556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 909820591002435626) (lf 22541129293831)) (node (lf 837765199746654346) (lf 9150666010240467468316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101141137) (lf 119860189937736) (lf 15101141137) (lf 15101141137)) (node (lf 68727329169461) (lf 945864778902454335) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1224988445433233416) (lf 878301994572759086) (lf 8707773037675025088580) (lf 1224988445433233416)) (node (lf 1089973376620322962) (lf 14630469672) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733373595) (lf 860268901815189512) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 6567806576947399835656) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1515671) (lf 819734300642836496) (lf 1515671) (lf 1515671)) (node (lf 138001260044443) (lf 1116987273641623596) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1004396185324437524) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7231889365801174908940) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 6641611578635998052380) (lf 1564827) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 9150485880549023481910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930667) (lf 1004403883919212594) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 891794094777925652) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 1062930883705405460) (lf 1106053)) (node (lf 12953329809) (lf 9150404801462079504412) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 900822185693216826) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366828) (lf 1004413779926663224) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13624254603) (lf 3539325) (lf 891810590539431986) (lf 13624254603)) (node (lf 1433647) (lf 864786790262095912) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 15033172052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 927848738104918074) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 6862999537914772619308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 990866691188293640) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 7748461248061741924360) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 864770298930003984) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 7084369478396991160372) (lf 68723839311917) (lf 68723839311917)) (node (lf 974951) (lf 1004418175557320724) (lf 974951) (lf 974951)) (node (lf 3162407) (lf 891789699818504204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3195229) (lf 1062940778772791334) (lf 4630618117)) (node (lf 56628540203047) (lf 9298023790048298139676) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 9298276008120105762874) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 115455096930364) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 878300893853155356) (lf 7748515317645549535288) (lf 86321394720907)) (node (lf 16174817455) (lf 100061195714600) (lf 16174817455) (lf 16174817455)) (node (lf 12618104422856248672278) (lf 138555109113976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 6789032397843495747592) (lf 8255266907) (lf 8255266907))) (node (node (lf 10182981059645083369476) (lf 15033983072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 7379535393577343860780) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 860285394758287372) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 7453376393276635529224) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663780156267462668) (lf 9298167898639304491024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 8855301945472603127860) (lf 1564859) (lf 1564859)) (node (lf 7584129065) (lf 1004410480183771174) (lf 7584129065) (lf 7584129065)) (node (lf 3457327) (lf 747678909788897300) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 8707691958588081111082) (lf 4765048839)) (node (lf 1400875) (lf 963856087936303132) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 1116998268757901376) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 113262784528424) (lf 108859436351548) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 1116998268757737512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2040009) (lf 9150593986731289870426) (lf 2040009) (lf 2040009)) (node (lf 70926889558077) (lf 7453151213295266594824) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1237127) (lf 1080987068958376032) (lf 1237127) (lf 1237127)) (node (lf 16711688377) (lf 900814489111822380) (lf 16711688377) (lf 16711688377)) (node (lf 2105569) (lf 990868890211549196) (lf 2105569) (lf 2105569)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 6641602571436743295004) (lf 270351) (lf 270351)) (node (lf 565315) (lf 8855446060660679245876) (lf 565315) (lf 565315)) (node (lf 7449960491) (lf 1004410480452206634) (lf 7449960491) (lf 7449960491)) (node (lf 3391803) (lf 8117369114535909539860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 828760191998033970) (lf 79791760605864921497911300)) (node (lf 1053944579064422538) (lf 810742494416699432) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123159128375440) (lf 138551887888456) (lf 123159128375440) (lf 123159128375440)) (node (lf 112434528969722038816768052) (lf 1004423676470984774) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956877) (lf 878304193998700596) (lf 8707854102468317904964) (lf 9731956877)) (node (lf 64325255864371) (lf 16912449576) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855771) (lf 860280996443275272) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105000063196) (lf 7305676339897124077576) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1515669) (lf 963849490866176016) (lf 1515669) (lf 1515669)) (node (lf 1126004372998013082) (lf 9298140892434703007788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 828743701672427540) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 8707664920497642422284) (lf 3490065) (lf 3490065))) (node (node (lf 1826967) (lf 6862999529118679597084) (lf 1826967) (lf 1826967)) (node (lf 1026930679425286276) (lf 138550679928886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630956) (lf 1004410480989077554) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195205) (lf 1062930883168141332) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 6789203551122010554406) (lf 1138823)) (node (lf 417827) (lf 102265050841116) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 12482936890) (lf 4899512329) (lf 4899512329)) (node (lf 7584210991) (lf 1062954527768805432) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3473791) (lf 8707854092572713254962) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 837768490630152232) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 119861129461846) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147509) (lf 115461539659858) (lf 8121147509) (lf 8121147509))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 7600869300864496861228) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861148) (lf 1062972116733624328) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445859000902036996286) (lf 882780298319200264) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 900799095949033488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 7084387492795500675124) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 1062930883168165908) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 8707854071681992327180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 7748515307749944885286) (lf 13221568645)) (node (lf 100617059360903) (lf 8855337961075482624028) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 9150485886046581620800) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 129755190755388) (lf 8657969261) (lf 8657969261))) (node (node (lf 95118293049477) (lf 13087506460) (lf 8117513249515194957880) (lf 95118293049477)) (node (lf 16174653585) (lf 864793387331960872) (lf 16174653585) (lf 16174653585)) (node (lf 14430134423) (lf 8265105228598277226574) (lf 14430134423) (lf 14430134423)) (node (lf 16980599003) (lf 7453115184498247565320) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147925139) (lf 16912449571) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 8855274919476792344620) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 1004403881369075724) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 8117477194329896861704) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 810733698323644444) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010401) (lf 8265042163909842763828) (lf 35738222010401) (lf 35738222010401)) (node (lf 7583899689) (lf 1062954526560845862) (lf 7583899689) (lf 7583899689)) (node (lf 3227955) (lf 7231889370199221420052) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 7305793452179133595690) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 1116978477548601372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092016033906830) (lf 9150593972437638709312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 131954482479144) (lf 120954064437308) (lf 13892706443)) (node (lf 133602945179827) (lf 963880277192015912) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978123) (lf 9298240000213807661152) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 666607519426314248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642899) (lf 6641530507245635469328) (lf 14429642899) (lf 14429642899)) (node (lf 67624059232307) (lf 11543412780) (lf 67624059232307) (lf 67624059232307)) (node (lf 942181) (lf 105012756643852) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 666609718449569804) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 7379472334386467536924) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 1004423674591936554) (lf 15906726091) (lf 15906726091)) (node (lf 3178813) (lf 7231952420594004721684) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9731907719) (lf 3342709) (lf 909824986230259762) (lf 9731907719)) (node (lf 59926403964941) (lf 900814488306286632) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429357200) (lf 1135017065582329928) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147507) (lf 108859436556358) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940489) (lf 981891933230809140) (lf 8117513257211776352326) (lf 9731940489)) (node (lf 33538930286613) (lf 1008923970718318632) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 860288693024784392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 6789203534629336137736) (lf 1007727) (lf 1007727))) (node (node (lf 1515657) (lf 6641602564839673528336) (lf 1515657) (lf 1515657)) (node (lf 35738222026781) (lf 9297978763947629002798) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 122605479100436) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8117396131735627300876) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 7600869292068403839004) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 9150593966940080570422) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314358828) (lf 909832140035276850) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342661) (lf 7748515297854340235284) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8707773011286746021908) (lf 286725)) (node (lf 1319069) (lf 9297969746852769595420) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 105565599039546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057823917) (lf 122607492825138) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 3506553) (lf 7305793456577180106802) (lf 1138699)) (node (lf 15906218155) (lf 1008900880973791272) (lf 15906218155) (lf 15906218155)) (node (lf 102158438020456222141603906) (lf 9298276015816687157320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798647) (lf 1004423676739420234) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 927848737836482614) (lf 1062970466124005468) (lf 1319057)) (node (lf 12416622771) (lf 1135030259721961512) (lf 12416622771) (lf 12416622771)) (node (lf 68725987057755) (lf 891817738707189768) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 8117369107938839773192) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 810727103401459728) (lf 3959644179) (lf 3959644179)) (node (lf 33539064438813) (lf 109962840309806) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 891794096455729172) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 76973599064076) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3408215) (lf 7453313359374526644262) (lf 1597587)) (node (lf 15302295724) (lf 9297996768450533867548) (lf 15302295724) (lf 15302295724)) (node (lf 1646789) (lf 1008908577555513402) (lf 1646789) (lf 1646789)) (node (lf 7449731119) (lf 122607895478328) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 107212047712272) (lf 909828284765143096) (lf 24740957921293)) (node (lf 11745419407) (lf 1008905279020367912) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 136354072559706) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 129755190820972) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 1008916280780783688) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 1004384090159480844) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034801) (lf 1062924286098374664) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 119856431841296) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 9297996781644673400884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15503777959) (lf 122605479559188) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 6789149498030877360148) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 990883185271996454) (lf 13221666949)) (node (lf 126456052375686) (lf 117658213859356) (lf 126456052375686) (lf 126456052375686)) (node (lf 1053962173196812426) (lf 119859653066816) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 891820491177246788) (lf 1990771) (lf 1990771))) (node (node (lf 774704907278172292) (lf 94562496643112) (lf 891820483057057852) (lf 774704907278172292)) (node (lf 131954281660560) (lf 1116994970222805032) (lf 131954281660560) (lf 131954281660560)) (node (lf 15101255881) (lf 1135026961187029076) (lf 15101255881) (lf 15101255881)) (node (lf 16846250171) (lf 6124985639985762959368) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 1008919579315667022) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 864785692092792876) (lf 12416639157) (lf 12416639157)) (node (lf 1585337444088922204) (lf 882782499154460684) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3162371) (lf 990866692597579784) (lf 3162371) (lf 3162371))) (node (node (lf 8117288054694580748428) (lf 10469310492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 119858847760436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196221107966115880) (lf 860285396771553322) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3473717) (lf 765693308298412052) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 882798993238163498) (lf 13356032135)) (node (lf 129204361732267) (lf 8855446047466539712540) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101190289) (lf 113263120072776) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867093) (lf 122608700784708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 13087637548) (lf 8707755023276515573828) (lf 1187857)) (node (lf 1089973376620331187) (lf 13825065000) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 138003542139091) (lf 860264503768612872) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 8117315064743311228936) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237141) (lf 8264843985735028801552) (lf 1237141) (lf 1237141)) (node (lf 94905178124558541550600218) (lf 136350985551916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 8707610877302113878028) (lf 3195149) (lf 3195149))) (node (node (lf 1826977) (lf 8855211860285916020764) (lf 1826977) (lf 1826977)) (node (lf 11953940565910847266882) (lf 9298023804341949300790) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15772246187) (lf 93466273767466) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 8707691946493453205524) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 945837293393559572) (lf 155659)) (node (lf 1319057) (lf 100066027552796) (lf 1319057) (lf 1319057)) (node (lf 8486430125394151096454) (lf 9150449853951027707962) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080994218402152620) (lf 1004410481391730744) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9597722763) (lf 3375485) (lf 8707746006181656166450) (lf 9597722763)) (node (lf 1941677) (lf 810743593928343592) (lf 1941677) (lf 1941677)) (node (lf 981902380672499858) (lf 138552290541646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 111058459811914) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 1135014320695902262) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 6641611587432091074604) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 945860934235734024) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 102264245534736) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 131953073193006) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 1004413777510744084) (lf 1876165) (lf 1876165)) (node (lf 3408159) (lf 8117450174931155845132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 882796790993616934) (lf 1409359877)) (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8855446063959214129210) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 108864469516348) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997286160605194) (lf 107212853018652) (lf 101162854875192) (lf 9887652997286160605194)) (node (lf 11745468561) (lf 864791188308672552) (lf 11745468561) (lf 11745468561)) (node (lf 65426781003799) (lf 138553498501216) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615707) (lf 6124949611188743929864) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801122309) (lf 1597524) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515577) (lf 9150404810258172526636) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 860280996711710732) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 8117450172732132589576) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 1008885487811330064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 7896071253637961613364) (lf 516151) (lf 516151)) (node (lf 8121016393) (lf 105014501015590) (lf 8121016393) (lf 8121016393)) (node (lf 3359023) (lf 7748380189865518874644) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 801734199945347114) (lf 4764803079)) (node (lf 2751782921) (lf 136349911810076) (lf 2751782921) (lf 2751782921)) (node (lf 12322920488879339913230) (lf 138551351017536) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 909834883244310596) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 107214866432040) (lf 1062957271447273532) (lf 5301739535)) (node (lf 63225878437907) (lf 105558753935400) (lf 63225878437907) (lf 63225878437907)) (node (lf 2040023) (lf 1135043453861691476) (lf 2040023) (lf 2040023)) (node (lf 68727732084845) (lf 666607515668217864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838659591) (lf 981902379597906006) (lf 5838659591) (lf 5838659591)) (node (lf 12953526453) (lf 9298023798844391161900) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088922144) (lf 909804096918732812) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227907) (lf 6567707499954620760076) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 1080949679992406044) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559265) (lf 138550545711156) (lf 17248559265) (lf 17248559265)) (node (lf 7315742795) (lf 122606955495466) (lf 7315742795) (lf 7315742795)) (node (lf 3473719) (lf 7305712375291212873748) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 945849388021465130) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 9298239962830412316700) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16174882961) (lf 123158724870216) (lf 16174882961) (lf 16174882961)) (node (lf 112434676557187077582389332) (lf 945864779774967878) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 13087653934) (lf 8117513256112264724548) (lf 1224996691971784716)) (node (lf 1482805) (lf 15033172008) (lf 1482805) (lf 1482805)) (node (lf 138003542139035) (lf 666607518017028104) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468946156) (lf 6789167505832317108232) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1319061) (lf 837748699420753936) (lf 1319061) (lf 1319061)) (node (lf 855786745484361882) (lf 1135001672419541036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 765688910251900940) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 6862972507520915324956) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 12214501430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722712109) (lf 105015306321970) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522881) (lf 909808493555843092) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 6789167522324991524902) (lf 1138821)) (node (lf 15101075617) (lf 9297978754052024352796) (lf 15101075617) (lf 15101075617)) (node (lf 4899528773) (lf 8265042167208377647162) (lf 4899528773) (lf 4899528773)) (node (lf 7584211051) (lf 945860937456959544) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 3359103) (lf 909824989048946738) (lf 11476787339)) (node (lf 25841409253391) (lf 11677319208) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 16107044948) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 1062964973599031378) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 963877535123947578) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 7084360466799689891884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1004423672310235144) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 8117396129536604045320) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 8265006115321614434320) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 100067638165556) (lf 68723839311901) (lf 68723839311901)) (node (lf 843847) (lf 990896931314827284) (lf 843847) (lf 843847)) (node (lf 3211559) (lf 909804098328018956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 91267250225190) (lf 4630683653)) (node (lf 56628540137479) (lf 109961632350236) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328513094792527882) (lf 109964048269376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 122609640030268) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 878301993364799516) (lf 8117450199120411656248) (lf 95118293049483)) (node (lf 16174669969) (lf 1008906378532012072) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248573974) (lf 981897974504915022) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 630578718649188360) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371454885892) (lf 16107044899) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558569) (lf 102266124582956) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 801717705861644300) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 8117459179931387346952) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736230924) (lf 9150666003643397701648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 9298023803242437673012) (lf 1564855) (lf 1564855)) (node (lf 8120999977) (lf 1004413778718703654) (lf 8120999977) (lf 8120999977)) (node (lf 3506479) (lf 6567806583544469602324) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 882798990016872490) (lf 9597689991)) (node (lf 32438747504683) (lf 981870486714220572) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1135012667535818816) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 1004418178778546244) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 117660831105064) (lf 111058459639868) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 1135012667535654952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354475983048) (lf 9298167939321234718810) (lf 136354475983048) (lf 136354475983048)) (node (lf 70926889492573) (lf 7748299118475156291592) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1499287) (lf 1117015865977405536) (lf 1499287) (lf 1499287)) (node (lf 1116998273120780468) (lf 8265042159511796252716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843361) (lf 1004423672578670604) (lf 1843361) (lf 1843361)) (node (lf 3326211) (lf 7453151215494289850380) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 6715389547731715719196) (lf 221207) (lf 221207)) (node (lf 581699) (lf 7084387493895012302902) (lf 581699) (lf 581699)) (node (lf 8255266859) (lf 891817740988891178) (lf 8255266859) (lf 8255266859)) (node (lf 3440955) (lf 8707664924895688933396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205152082650513412) (lf 3228021) (lf 828760195756130354) (lf 9740205152082650513412)) (node (lf 1417261) (lf 819749693805658152) (lf 1417261) (lf 1417261)) (node (lf 131955221397648) (lf 8043708267617806041160) (lf 131955221397648) (lf 131955221397648)) (node (lf 112434676543674628493180980) (lf 1062958370959122502) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956877) (lf 900827139937992756) (lf 990899677946413124) (lf 9731956877)) (node (lf 33538661834773) (lf 123151745450024) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407790235) (lf 1004396184519131144) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468831452) (lf 8117333079141820743688) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 12416458889) (lf 981863889644093456) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 9150593961442522431532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 81368088805396) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 801717707270930444) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 7084360458003596869660) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 1008906378532257846) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429734148749317144620) (lf 891810587452366898) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 81371645575188) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 801731997163995174) (lf 1204359)) (node (lf 12148121733) (lf 837755298235498524) (lf 12148121733) (lf 12148121733)) (node (lf 13490512069) (lf 123157785346106) (lf 13490512069) (lf 13490512069)) (node (lf 7449960527) (lf 1062950674377728056) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624500363) (lf 3506559) (lf 990889782341763122) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 864790088797028392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 123159664394326) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658034805) (lf 122609640308818) (lf 8658034805) (lf 8658034805))) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 810742496564248620) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 105012488208392) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 891787497708158984) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 7896107262643771342864) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 7379535397975390371892) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 1062954525352886292) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 990868891620835340) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8117450189224807006246) (lf 10000375941)) (node (lf 127005875364007) (lf 9150485866255372320796) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 9298059838636526469184) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723052) (lf 129757338239036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 6346382602072256233604) (lf 107212853379100) (lf 945857084602859576) (lf 6346382602072256233604)) (node (lf 16174817425) (lf 900822184887795752) (lf 16174817425) (lf 16174817425)) (node (lf 16577650887) (lf 8265123242996786741326) (lf 16577650887) (lf 16577650887)) (node (lf 16980598971) (lf 7748263089678137262088) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 9150422824656682041388) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 105012756185100) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 8707773004689676255240) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 819740897712603164) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862567481) (lf 8855337974269622157364) (lf 70922862567481) (lf 70922862567481)) (node (lf 8120770601) (lf 1062972118746890278) (lf 8120770601) (lf 8120770601)) (node (lf 3277107) (lf 7305676346494193844244) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 7453367404769078444074) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1134992876326518812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101190345) (lf 9298167925027583557696) (lf 15101190345) (lf 15101190345)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 138546787147816) (lf 129750157590588) (lf 11745222791)) (node (lf 102816485367955) (lf 1008916274136809512) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961290) (lf 9298276029010826690656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 6272640657369000624136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159239) (lf 6862891436130552741904) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 117659287601196) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 76973599350796) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 6272640659568023879692) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 94568469331996) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 105565330604086) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 7305739396888977145876) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13490004103) (lf 3252619) (lf 945853783786094642) (lf 13490004103)) (node (lf 59927477723149) (lf 11543085096) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 8265123239698251857992) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 122608835002438) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 1135014320561684532) (lf 945864781184254022) (lf 10805715085)) (node (lf 64325524332597) (lf 1008926169741606952) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 105012487749640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 801715504489578504) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302433935496) (lf 94567664025616) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311931) (lf 102266258800686) (lf 68723839311931) (lf 68723839311931)) (node (lf 893029) (lf 882810540257738772) (lf 893029) (lf 893029)) (node (lf 3326229) (lf 8707691942095406694412) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 810733700471226396) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 9298167919530025418806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091627) (lf 1004413779524010034) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 8117450179329202356244) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p30377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc1f65255826e494e8e583ec9057211c41547cd910a1f32928c26506dd493e0c781c4a49b0904121924b802a49262b3822aa48f0fb4922c7fb10f5410e08592129f5f3ebc82152438546490604b8270a47f1df443d45a58b4a1aa291ec5ff0c0a15ea06fc0670b4e104a06dc0df01b600a21f6c3d507d915b600d856d045115ce2b98021048948ee1db869102ae0ca291cc5350e62152a91bc37d246512461f184909f5f48dc7d784a9207948de250849d1f5548d61c992338a2648a2918c183036148be25090eea45b066406981f883a71ca429c922708fe20b44178899112620f4413854b03a612d2915c7290a2648640ff884903621e2e3f8878aa4530814906522783121adc23f84e0a44b020c911c20f02fd488635f83708a9f14d42a7521f8a8214f426b46298c5618a42bd521d876e055c192521b9082220e4428882a43314d40ff85130a953b0690c8ec1035606b47564ec19db2069c76052199d9e3adc0d48f24a42f16341478228a237163c88d5215a02643dc24f9102a4270f5401b813523960fb2248c65f092127a659f8a33144a0dec4f45211831a02dc0e250458e6a182437750439f6a411424f9042a41f3fdc86d849f21a1124609484909f073e0c7a9849f1f01483629a87310a96465c1e351f987c2179c2bd4b3fa3f22d341be8b3ea4170104149822886e70ed41b9520983be07a40bf47ab8fca1eaa1fbc04907ed481e8fd9205840e07a40e45203823e124a900c53f0a8212328ffc5a50b421c728fec26506e10b5610e82d4a3f7081c0bf51f9870e0e4c60751f787c6047c24851f58d7e0dca8f9cc4d149e0df4611518b8e6a462a1e8c73907a147c61f18490a3df165c02785c723db01dc42e876190761d828f5c157065547a61d9821107a1166e066829e8627166c32883130aca08ec3ac885486eb0ed41ba51e7876a1afc1ba51e58bce027c13951e38a4a11f28f0c5830b8d18ce31986310af50fa61ea83e8a3bf086c0448260a3bb266c51b80a716a1474e13e91d2a3b710742c183eca3b300d48ea51d78436023413051d58b0e0fba8e9c5870ba20f5410d8089006a09843d183ee8ff720ec3fd51d18b1e0124115477d90761df28e7c04104494736020822ca3971ff43bfc7e50efd446e02482288f5f3d0c7a3849d1e5d1b2e2b4856b0d951e962d3911a8f3304b40d8477387661d0c10b83d08d0b1ce4379414b84061cb429a861d076203341ac883d10862264438878d0f5e225c3b9886f23920a7c07780f10c7e09542cc804d011200b42e8857f04c21ea43d2883b10fe1d5442787990026159411d814b0d0a077437f81810d560dd28e4c61d0762033414e51c78e4a0f128e2c5350e5a15328e1c5850db617ea8e0c7bb0eed46fe06487330e3946f6046825e8f77222c3dd51bb96c617c465751b9861646de022822aa36b04a424a4315875e0c528d9c03107d601cc8d8c75d0fe9463e1d5918ea35f00c41f551ad80ce0aa412251ab8512464a8d4c0950885469e3f391a591321eba8d1c8930f05032635d86b90af5031606280170191468604a8444a33f0ecc1e8519d8c3a08c414f519b812a111a8ccc535040a463c2a691978fda21164238844a32b0a348c9c041045146461d78337231f08141e4518d8d6e06241b246c7876a1b1c8c5c6290e39462629f83b50d921c720e7c65f02520ba20e6c1cd03be073a8b8c56522e217ea8c3c2fb0952042c09b488d8b3a0154202475d911a1d728c2c35907760e8a8c1c04f00ed460608180c2a2ff067c26c86cd0a5d45f635f871ca2f711ac57751798e6a1bb28bbc6d90bf545d63a487f2a2e715948b8c85f1116212a8b7c6d9094e19da8b6c5cf0bed45a601c9168a2d7174413e85f6a2d303f4061516787d617ec8b2c7f710c721fc431515f8db619da3d1d15f0f451d4e3a988790ced458e34b81630651458608280849017202c8afc88b0fe5457600e80170109456e2c4803709520fba8acc5790ad60fda8abc65d0d920baa8aac4a1021a04da3bdc86b0ef5454e0d480b2a29f024c05f45fd87c2453a2fcc5fd0ab617e28a8c5cf0bf5453e2f3809f088944c61469130800f001c002914ea293024c15082708233046c08c81f88f2b45243ca46f78a8618d422e43f387ba0fca37ac6f50e021bda8a7c64f05a945060ab834702fd1e7e13d91408eb31d643cf48079076201a3ffc88b10151d263a487fea29b001c00085990471452e3ff91499116215a8a1c3dd2285451e44587a2a28b162c1fb5143884e0fca8a0c0070006174412f513f82b207e289ec5d10b9e417a410c753104121662cb84028e9b1d3442c513b8aa214a23dfc7530f7d20063a68800a2730c2c11243f587ba0fd289bc3dd07ed44d62fd91339016222c42f5131851e3e423cbc88d0f2d44be39386a2a25b0f7421083f4a257222c3ca51298f7a449e43f87a4a24b047c0a3512390861856438877282bb05740b080288c2318542b4861082b7057c0ad8028a24305540a98028a23f1af40c884fca23b0334078511b80ce091a5f2c7d31132223a1e3c3ab078d2ae65f2833f06620cf455c4be5a2322f941998ad4a2330cd41a08aaea22f06340c88446a22b1c2438381bb037e07e2889c1e303d6072a888c4a3092e42fa887c47f126144363848701031e0dca885c3e307c2435c86d90dd09b624ca884c2050789) (ReplayFast.packedGroup 6 0x1e2c0d9478f8f1e06c2978c04d0b32476a977c03f017d153628a854ca5db06142704187830e0d92975c0ad25d31dbc3fe52e78eaa1ea2972c5c7228b1d343fa40438086451295fc0d104aa4afa971c03d07e54b862d18410a5bf064429081caa5bb0894113801725b715a413852d9905e20fa96bc3c703664b563c487eca5a7056426252d184ca479a953c183254d4b3e0c5818d00514a9e1c592a6a59b134423b52cb83f20c8c155486d90da18fa95ec61d019a20f442191a50c2a21bc8e492bd01dd4b26381870b0de54b1e2fd92c58ede21a2961d2ad24b54b06313844c8cb3196438e52bf8c4e0a7295ec27d0c7d4aee022822ca573445c22e52b7806a02c295ac6bd0a3e1bca943c397250d4ace0fd91b30c4b0e2c31252b1819a03ba957c71305554ab64218615107a4694066861d2557166c12780f0a3170e5c8c552a983064a9e3588366a54b177c137513f8a8244fa951c141027600a2950c81910a14a7e41484b6a4d349a431f48618e9a218294ec04307e54a6e891854ea53307c40bf5297865e05fa94ac0d1089d462e0fe851524191b9636485008d0f1a240a884b68c4b1ac40c183ad0a2a1c8c0ff8535107a20fc3e991a310f20d9c1b281b103661b94371918b01121744327810b0bee217c8a387bb0f26097c16a86870c4a213a949c15706514a462b582e8a51f0f1c93d80ee8f1f468c3c7478b8dca1e2c44a44e38312138a946c05b04894a2e2c583f0a51349ec1e352878e4a0f1a942c58d044d4a0e0c884fea50301bc078527f8b4e104293ec19b0d9213fa93dc7750fd949e610292778e620f1c93ac7ed108a153a939c03b045549c642287b6a4df055c1ab526d87ce491433c526b812a031a934c8730a9d016602c8084a4cf0614357847f09c121ce4228872a4cb189c14f525190421fe2916c6af09c1489e43c883ea3fb496c89180f0a3df1fec3c651eb8f561e4202cc05700b207e28edc7550f1947560ee8850a38f033c07851bd807608928d9c7230a2a497a8d7c7db10914666094865f05d5464600a801f028d462e37185850dc9052e1da814aa2cf0f548b341d38cfe074a8c3c3b723d50c4e10c8312a2ef106c8f7516f87aa46ca2a5c7290a95454e0199152a21316148b748a18b0a45da44fc3ab233122761da9250913714fc91648998a6e489a44bc03123b5224e35d918a8b370ec42cd4891877247f2445c3ab238d22161ea91d490ff0f548d748718bb246f242cc3d710b1211e3989190907700dc8c342d1843a0b421e4c3ab07910a761d8829c84c3086c13042638436098a12fc21b04bd10ee1ec843a9063080488e43ff87ae0ffa202c3d708090c5e1d783168477086411d4239843208e214fc3b1053d10de1ec843685370ec414d425d8436097216bc21d05ad0b4e10e82d28fe30eac88443c587560f121e1c3ab07850f061d583c087d70f541f543e787aa0f9a1f7c3d507dd12261ed848888030f5c200440387ae100a203c3d7080d121e1ed848689c714dc271444d8a76113226fc53709bd1e0e3f887828fdf1fc43f747db8fe21f6a3dcc7f10f71077642381dc8f13211c3c44819908e20623f2c84710611dd6423877480271f9400947e38fca1f8a3b7c7e50edd1d8e3f287628f871f943e1475590761d523b6c83b0ed921be438886e902f21c440b47b590e21ed23d6c8710f591e8643887a0904b221441247c5910a1f12414c885105121e64498890905f224c41747d591261f52427c899109d1d5e44c8756905b226441648139132204a3e9c8990fa51f2e44c87ca90d721ac43c483990d620e23efc86b0fbd20de43f8836901f21fc407476990fe1da23c9c88b0f251d1e4458746903b222c40e46ff913a1bfa42ac8a10dfd214e44d86fe90a3227c37f484f912e1bfa2b2c8510ac921364278564909721342b24793909615923c8c8550ac91e36429856483bb1e440ee47838f2607723abc78d03b9004e3ab80128eab1d5400947518ea2004a3a7c74f00251d2e3a580128e8f1d1c009454d83fe14d42a6883f11261e0c0c181b111221ac4371883d11321f4c17d8364a4c711442245261808e44da1b2c3ad06c90d9e1d6836689c314dc27044b18a7212c225ac539096912ce29c84b2896f14e425b444f8a76113a21ac3d9086910e61ec843888670f64219448b87b6122a92fc5350a95151e29a85468a9314d42a4514587ba451291cc205247148861da922087a30ecc1e843f787ba0fda8fac3b523e9480e1f19202a4bb0d3c8f4525b840647128c7c731231d475e2ec91d6a3530f848d451b58cbe46d28cdc3e12335456e1ea915aa31b0eb48c651a187c24682446c3d71119447e291911ea273011489c5143808e450a155c3b9055511762a1845c89f314fc27c43f187ba0fc2224c3e10891110e1f0844288830f842204327876e0c9a195c3b706550cb61db832c891b0f8c2464377876a0dda1b8c3b506e10dbe1da836e892b0f8c24a448f87c6123a208c3df082113162a084c4864b0edc1924329876e0ca2209c3df0825103e1ef840e88170f7c205440d87be1032222c3e10889111e1f0844689270f8c24945018a7e140227ec53f09f913ee29f84fa89ff14fc27f511787c2445a06fc3df01bd48ee1a6923aa4171634905520187c648028b1c3b722c5496608582d5238204da8d6c5a723591e3e3c781dca4af)) (q (ReplayFast.packedGroup 6 0xa3c70e4485a6ea4d0c68383b9076e493417782430ace090400f801d009646e41a984851b0a410c73d4485843a00c41ea83b50ade0ee413a8591090a35a46bc8da506b6193c44f81171b22305c6c58445088e13942258d9710b2128c36e87531009305e2ec91eb23ad227e1da83b904ea35a410e82d70f82201c3aa8403011a112c2228d8a890b15c41da83b30216484c252849f09523a746f28e4123e20d6c26684c91832301460b872b113d101601893752686341c1ea83b507720edc121856f0482007413a85910ae2159c00f804b271e3a249ca8df91bd6371c8dc821b1ade381425483ed0fe61d242018405089612b42228dfd0bb202343c98747090a3802744d381272a4d0c9ba83b707723a241208243271e012c00e856f273637e467c803104a245dc3508e04a7370ed41dc82751a0e4e6c1289386a70709440189382a70f00c49c3539b84ee33d41468ce7006a0a3c68c8cff26c24e663d183ea9d134d0c680825126ea391c20d804f0b2e4e049ca83b5076e0ee41208243271e00742b78df104ea08746e893990b8e45dc42b802d1a8a0a4c731864f1d114e663508e62a7030edc1dc93809a0f105c20e8d06a7034e041db83b904824e5e00a8228a72b160c2c08e62a727107443f4bf9866e2fe29c8c4e50919410e2549042a6af0edc1d99356a71b201c9c68444a71f0ed41db83b90482007c17685710485092617382e50ae2007c124538d8896100a9c5c08901594e262a8847ca70f4e0c1f55385876a0ee42f3809f04e94e0e3fe876300ed4dde5dd83b707724ddc9c0c56704853a262cb83d70e921e4c42c85d90ba2112c2228e88a6ff17443c9537d8bb210da9bdc56f08894dde9bb8bbaa6f320043a54e01a3e238029bbc3b7077244dc00a8240a6eb0edc1dc85a700ce09229b9c01d01814b5696a81b0a6e311442fe43ff8b2e0ffa9b7c41707d5466e272919aa6db12e49b5c05d08214d9604685d908714d761be839718514a962a88530a277139489d4dc1876a0edc6dec1290cbe0bb26d8c003000a098489482d69b5f13942974dad850e4a923dcc7b910a92eee9b58bba9b5703ec1604da9876a0ee49ae4d6384de09b4694c569002e08a25ddd3651a5236bc6d48dab1b5a07940f683b707662eec6b181c5034e275c4ed833713752eee6e093651b5636b45dd87090e2e1aa435083b50766050c4f44da984fe09e46d44daba6ca2eec183830b1b5e37046d58d6326d634a46de911b1b6136f60d3864f02162eec17783d5095220ec3bb877b0f761fe416b91d906b636a66de92a51b514dae9b283b907664da608182c0a54b0ed41dc92a4a6cb2eec110919526c94d9e09a923f0ce94d969b28d631a522eec10f8711076a1c240f281ed242e0a0c6de8daf038a36a40d3936926ce36b41838dc10dde36ac36d835b144d4da66d78dbd0e221c241d98dc10dde1b6c51a53679b5e1c441da870926ce0cdc4e0837f0dde274a9b3cdaf0e220ed438483b714120dfc3778a16a6cb2eec10f8711076a1c241db83b306160c246e08dad1b5636bc90b82831b7a1bbc6d486db06b62f6c5648337182147362c6829323992e9e1be8ba6a6c70224058536186b617448ef535f93ee27d41bf8a06a6bb024c136535b8836165c9acc04f0809478620b859723c14d3e25c91f6a693195408b848897774d1c6d591d11b622eec6e0934f1ac64d2401b84a926b2193c16a87c10efa04d29acd34705f636aa9a7cdc1076a0edc1d992fd269e36ac17a8dad26af4d341ab53558c9e19d29a8c10505814d261da83b70212042c1728daa99e72a9419b8bac977747446d89351269237049a78d6309524d540be84d519e610745dd5355a6a24d4e38487170d514d469a483b707662f341ab8dad06720cec54f534f9b820edc1d9934d179a0d5c3508daca69b1c2438b934b82ea1aa29a4d3471b56370417d82f51ac605d46d65347876a0edc9a2c2e705ca15ac00c822aa6870edc1dc805b04814d0630e863ea67f0e44445533d875a1ac44274b9fa67a2ea41bf8b9ea67b0e141c88c04a6771f2c3f3528f84024a3a99cc9f917820e2c5cf46598cba196299bc55108e94cd63a393338eee04d2998c0d1258146ce28386af0e4607fc8d9839d25f14cbe026803100ee46c41f444fd83361b2427e52fb8e464bea069c0d301aa00a2996c18d0316020403e8028a4f749ec1e4532b83061ac41b253298d2a0cb2993c731264b080c2a753238d12054418b52a9873e095c95447d78f9a1f5a990c51515f51e2e1c5878a85b7056c01482db065146ee8dd8caaa63f16e458149e393c62dd428489ea93c7141c28a89e2a63b16e458646e78be21b9a98dc16309894c6633f86a2a62f062c0e24123824e048c0fc531588ba11ca971c42925c54c4e1da818f03f14c460c78374a53f054494f530f86124aea972d2e507d5138e35b84e2a61b063c8fa52c3830a14343cc486d909e21b2955c2030a224b0a3c3c61d019a1e043c391a50c2a4aaa985c1fb0a264b0a984d1b3260f448c077530582a21a240ee87d106294c0e026823aa60307fc8d9414ba55a052a979d2f30361455e38591570651205e40b8842a5ff0b348c652fd823a0b9297dd25f25f3489c37152f787c60f8427d52f5831e072294fc6890629206e336812d2025205694f88148f071e0c40d52f38f121f623c5c1830d62) (ReplayFast.packedGroup 6 0x39fc35081751c1d36d62a085430b32165c6da80df1c9539fe7338d531cae126426d87070e2a4d2c73f53fd87b238cc08b93fc9cff14fc6624dc58a82150c6e280df1cfd500608e82ea9d0f039c31c8478925b1074a054483890600ac01a802d1cb6345c2c7940089073a1c04583d91d4a354c74a85810a8214fc8a181731cb6345c24e841d10fe3244649892d09061fca90fc7070e2a109c9a5921ea81b1634145930ea81315042a185990b2e36ec06f8e748907120c3a394091cea013ca05c1731a2d502602585410a86037c2068dbb0846013468b463f8e5a18fc2a44e378a7a14fc28685131949344e0b98d1290e706b471b463f90e618faa03c6df1af938ce26d8e32a80b1d342e04d978116365aa01d36325d222128d4c53f0a8646a2a00c42907e94ffe326923f22a94ff64108750a403202c44251598a8214fc2479201003245623a9c7530ff14fee29f8c92a7f3136c24b8c92a7ef162c93053f581424f7629e81e703de14fc9ee4dc784fa371a9f9c57509294fc62b4822aa7df0d2c8cf53eda7c61c3c38386eea7d714fc2a1809f0bce11229f4c53d0a7e14a29f3c6cd0a554f9600e80bea7c714f429f8526a26f14fc2a184430882005c2b49136a7af150429f93d6a7c3150429f8543081610342b7801d08914f7e09a923fa47e19da9e9c28d22714aee3b4875ea2bf1cbc1e14d4d881a102c00a856707e933ae6a193d319d6353469393df1ac20c0c5524d538a8214fc9ed4d4d99d634b62c6828f257533ae6968031006e33ac0b98d269a5b4f4c6a6858322be34f46a983ed0fea1d3469686a11ac1354e9ef8d270a8214fc09e8d61091e12746a953df895235828afcd431a9a160c8af53dd838a14a29e9cd431a9a160c9e98d3d22be4f629edc11f091d457e177830b060e349c6b08d39006e12a4327810b07da1fcc3fe87f90f761dfc8af53d98b1a0a3c11353d787c646d29eac58d24e54f4e1288ceb27a300ec90b53cf8a7e150c2ee84409a9b15042a18415083a105c6758d4d279b01742064d2d8b0615042a191e11a9a037c69685990b8e105420e840d00ba33aa52bca5f0a0e295a9e5c6c903360dd2709c5871c2546361bc82fb231949fe033927ea79314d428886670a96486c351517d8e6a45f29e3c10b0c9e0bec09a91c1a3820b5a8a2d1450b894f161ac82729b63022c6d853c385ae44a49cf53c18606069c8aa53bf8d7a13e22efc5df0c1d4ef6321860ea777177422253b98bce111a9dbc55108e54ed622593a2a767022c05653b182f605b40fc53af8a4e064429853ad832214029d5c20703894ea60cf92a4a74f1b6428c53a58b2e106c0278402a747022c2e78436a7430c0c70281a710f61df48aa539f8ba209f48ef539d8632091a9cdc6bf0ddd4c0e2cc9302a72b165c20d85c6a71b1e5c3a5538586320ba29c0c70b0e061bba98dc69726354dde2b4856708a2103c9bac01d088944d604585cf226a10da134c269032e0dba96bc4e52405457e4358e9d85ae20ec1c58676878b1cac1e288890d453a5e0fe92d69d13040c062478591061e12719c1170caa122a70bc00f05ad38262e885fa91131fbc4444c2d985a30c42848a269b8321ac4324dab85ae1f0c3c847dd8f761f723f0c8070fc136a650482311381367e39586a311121fbc1e44d918e560f226b9c3971681348e1c58c0898332cfc01b877b02692cfe3fc915a913f1d1c3bb4717a68e2cfc8dc93951b820bbc183889f0e2e382c6b98e171c1230647024717913e0c1c1778b3f23724e546e0840504321c5c6a28e531afe38a46d483db0c9a38146cf8dd08e2f0bbc202821907aa1c5c6c88d231af2193424e8da90db635a433b8d9f8ba221d42cc87928e2f1c242f587110dde0bbc2028717049a1a843548d9f0c9a38cc36d8b0c9b3f12a433a8c1990f61fec8ad489f85de46e49ca8dc107720ecc7318da51aba3a7444f849f051a3a246d58d1e967f2cfc6ae920b1d4d2cfe8dc93951b820ed43848717076630648af8d9f1ab23a5c01b84a9021a19349a18e1d060238f414686a9167d36a61448da8a2bf46e4905915f1a764d0e1839346a3730ed41db830925f9457e0f281ed1a7e0714147832f076a1c2438b83b30d521a844f44e89883a484a59fc6a1167e19d491f8136983330646a24e7b8ba217da726c01d0185388e00c80230181384e1f791650bed38462e885fb0716475a702c4a10c9a457a700c5d10be937f602680769bd703f42a8842b08f9372608180c09b8f17444504db189b610e26cbc0b10a1e45426c5c41b230536161ad8db099f3163c8ca4ce799ce00c40168d4499cf340401a8ce69833482c72e4c179a02106c72347a9a6c21ea43b6936297770d6c6e8489f821a370474e4859a3620fb2402c089011637449c28e4c890b00c41f691b100e910169bb8bbb1d124e549a19375076e0ee4121924d271e159c17784051a0233f467c8d07237233b48218d1e880b0ed41dc83b7048615bc120801d04ea493417785910ace012c9c78e89270209dc9ca9375080a391c7058df11ba20f5c20d91b9043a35fc7318e290216193c1ad8c1705ae39349c687c0880b3a249c09395090a10123c6c8070f19121610e93752686341c1ea83b507720edc121856f0482007413a8591009609dc2428e111b92388c704864f06b6305c709844508962164400884b0ba2))) (q (q (ReplayFast.packedGroup 6 0x136c49691a91d2124b63508499199d218670c91a909b6385236bc1e722721c1c8cf853f19b231646a984830dae389c24c8cc68daf14fc1a18b008da314f40f381ef0a7e358469e81cb0d42337c66c850914e119f6022870f0a7a079c0f7853f051a0a0c6ab83751a66072c6a18c2d06b634e42e9c11d06120bac2b5822a8a67366c0218da31b4e1b6438787070dda014c69380410a66366c6d180531a4e079c0f781c91afa174c13d8d6d0cdf040c8a745d38a7a14fc5ba89ea8a67014c1468d268087014c021920b1a4d02ae08b86551b55010e2c6804500860a2c11440438156174c3378d2d03de1c3c1ba87070e2a0c2418586a90de2010c6998d431ac234e42998d3c8cdf010c6ab45d383de1c3c1ba87070e2a375472d8d491c5a4734184830b1cce1aa43788df51c1e14ce36e835b0d4230d2055d20b19d5014e02993cf00a6174c299866f27d635b42bf91371b0600d405586d707d519be2e9853300a64fac6b68d9b0cde44dc6c1466f8ba209f42bf80350156501c8b345338ba6014c89b85331aa64fac33786d110c219f46ed4861a7d6193433e8de88da3354c63c8e568cdf354c2bf93eb0a7a14fc2a1866f1baa36d472b821b011209f42e883db19c21d9442f81730a4e14a468286cd033e00b42fa8e87015119be9f5867d0da219ba33ec0350afe1b5c33e83ea8daf174413e8089006a2182337c57f1bd2354c6ed83d5093a47643fc886b0cde1b6c6e74533a26e15fc9f585330dae37746ea83d51aa6376c24b91d90ff221ac496864d109924b69f58de8909b1b6433746d7a26e354c36b8e67226e354c36b892d0afe3a9442686471d3e125c32a91d31c0e0d6408e830905d524b62cc85971b89213601a83d50ba209f410d884d0f2645c43b487f326c6145c8ec46d78ba2086c2bf86d707aa344ca048e95093a19348f791d88daf174413e821b0afe395c6da86d71cb514ce89b857f27d6354c2998dd51cae36d472d8e67043609f42e886d787b61b6432691708a674fac216867d0a661b466f486a102ea372a299c92d0a663a9233ec415082e10749f081731a1114ce2e8827d011200d42bf853d0a6614fc2a191671a1a0fac36b86d10cfa1fcc3fe87f7228e1dbc431939f04be4d8c9c585f7075a143c28a80cd0c7632fc95092c0925b09f401a8d531a263a54496864d1a19344e1ea84a31b8e45948ec4d0d8ba2086c2bf83d507d61fcc3fb879310c616ac2fb4cf18dbe39122e9c5d30b023aaa2e9c0531b46354c74d93eb1bc633c42e9853f0a8611042e691371cc200d468687f307da12747554d0d843634322e9c5410a8616642cb85d29a1b0f6c3c9864d1d5533c620a93e11cf2106c0b98d1c815702ac20b8d8899cb1ff43b7938a99c317443c98c798c9a399a5bacb790a122dd263bc11705ad294e1f792e90161218629e853f10c124f6a0287f490e7067c29448618ffa1fdc3b78863016217ec0cf93e68f071664026824f04711ad620a84748ba739e406f8dbe822310749c1405382224fb402944858d02213a226c8610b890446226811089073a7c3508e18889b011490b442f840a1cc41e491972471069697483ea822b163c024912c82234fd402940ab8a82150c20a841d081a017467840538156366c6c781111b4e366c6c180a103ce07bc0e380531b4e366c6c184a327f5014e0d284a30b0200d41f787f910d61fcc3a483d919c21504299853f09b613746ca83e3236a35c410e864f022a1a7434f87930ba610bc428882b089a12c425a841700a6100a226c53d0a82150c65e850914a506962a085430b32165c6b380df1b110456327866f0dba35f2088c5410a7e150c8ac8d9509b6109c0888d89193a32241fd8c6c822315042a18d4c8157487c241870f0e0e354c72583d50b0600d405581111d063a4424b864d07de1fcc08a8793043608746ec8dff281a1bb474686d9127904562a085430b32165c6db80df1cd5044601a858307aa354c2a085430116045474f81110946107444b87f30ffa1fdc3ff87630ede218c21c81a5230639c406f932f1b7106961288e19008a44e490b82771b2e3a6a08ac035092e36c440583ee8223354c68940ab8906392c6a981111d063a7c04585cf0bb23a6c6ed8d13006a160c25183ef0ffa1d8c6a9853d0a86107405580e70c860a1c23d84211ce2013c03b824f058a0a846dc40ab894600d42c183ef0ffa1dbc43980aa8223158c2418e4b006a160c299849707de1fcc3fe8749103a1dbc63c8ce51d2205cc686841d0d6a122c007800d0222045463b861f034a11340748485015a094413b91391c2911363c1844c834b00d40d280eb015531de29f8543274a37b463b46b5883a00d42c1849707de1fcc3a485410a861ad49d28e6b01be36dc127932e99f703a407591d48d6b339424b85330d6a33ea6f6c4211cd533ee29e8c948d6b187c35a80350b06125c1f787f910d6158c283866f0d3a1a7c4278851107a33ec0ea854e99f720642264c798906392c01a8583092e0fbc3f9881d0b9e17647198c791d5637a4a068e0699ef033c1018cc5a53603c263cc1730906392c24b80350b060fbc3f9881d1c66136c2ec85cf0a7e331467b841d18f133de67d8cf7281a3472662c4831c96125c01a858307de1fcc40e84db0a7e37b426a8cc49bdb38cc2ec85cf0d4205d47108ded281a372a725ce511cce) (ReplayFast.packedGroup 6 0x46be98091af254d5096a12837f072e2892a12ca7106fa30d2733c7291cce3382a11c12d0609114e2f0845308810c5618a81d706c94bee333851125f525861c28c068477466498d405580aa08ea4afc95f12c20e2c4c6542187060e1451a540f8e56503aa0fc0390181257e1bf839712bd4cfe334871f04020cfc99f888991124c62a0ec2050a9d0a4e386870505261bbaa0dc60b0af5506643c86e0825304a42495417828647ea9f5c2d927d60dca203c055080d50562048068a6e700549b95413811217448ed5411870a286a63bc64f18ed503e38f8c5ea81b0e0c602540b945e302c1c58c5ea8130dfc50e540786fe286a62dc7290e56316a06ac0d500d1318e2cf840a981b0bdc83b4a3198c628c41c58c0ca80b42bc7ed82fb20e94ffe1bc838f0722289a9fec50f19494fee33f888a98a3314462f8bb3103628ba9fbc5e10889440687b841722014fd6048808f03f112de00a801701c9076e33f83fb03b612da9f6c09b03f14f9689093e500514f2633f93c8a7d707a419453e9803a103a730c041229d0b861708e60a52b08c4991481787f6153c40b9294a7cb04f40bf5393868e4e4a741c5111d05222e0fe8397111622249e046378ae215d431b47dd8fba0e929f0d3e113aa0df458a53e1871e0de44ec53cf832e09c2055c21d01551e660c183830f31176e2ed860ca79b1c3438286eea7934cf4358838b111e1b8a429c82f10a54f162ed860ea7831c7c33386a293b70e744ed51d38662474a9d0c1bd018d4e4e16e9292a7071adc0c484e0889f033c2274a898b7216fc544537f8322124a9b0c7050e260d4c354534b8322071a997c6670dc54cae0ff8960a61f19ac3348afaa60f08c47d753058a222da2981d1f10a014ba665a866b179d4b7e068844f82a2113a960c66d17994ac633486671549113e1fd8689089d3a0e1c88e82a5430e5c4f252838a464a0a3ecc7750fb14a6e394854ea523008c00f80e4a50f0b648b1416382c60cb2933c15109691b9e1cc86690dcd2c263948b08902b1c8c288925e889f2054227525d8a2a0e5c741522b85b247d23a5c75d0e95489e27f84f9032a47c290fc72d0a9d48363968546a3b31f3418b51d3871e39fa0edc1db089d47368a391dea36b1b7c36d90c2880f167420351b18336064c249454182c60caa0dbc5410f0506d60da81d1036d46a6096922a8dcf145498092270dcd1536391854ca33b018c12350b99e32107485c517d992e17c464d51678be2313a8acc5f118e945460cd8376a293019c1225145a36201ea74fc0631d3d44de2f88af4a25b16643c187958f2a171288fcc531cfe332279dcf3b082e3cca260c06509821042755c71f0cd21a8a751c01527c922363ce880711193a7e18f82469cff081473f4e9b8fd61f349914e9189524f1a746c11d05d13a1e20d841d21cd3a0e91c91970fe139fe39892750fe139e658f8b6f0cd22db2059c023017d02be0598003015d39ae0188e6a9ce347bc8ad4e6b80ea46c443f4e67a436153a730c18f06e5395e3fd8d889ca3024c0614e4b96d22cdc1bf8b44913f227c09b4e458cda19ac5bd4e3f82420ba2719c031083a01343c1854100e938b610481c49c4f114c8d04e21852a1e0a70dc05d081d3866327810b05ad38568a283ea9c1f2b5c1cf89c29c0f042c6634e05803a09c2055c3db015537fe10e93fc9beb12849ff47a984fe1ea26f6c539260937a62c3916699d71414675471589361c52426c58510992dd601b8b749bc70c0c7024ddd8e3e4f226edc58527411b9e39086e69037145c40d454d870a15326ecc58707cd34e60928d389a1b080c6864dd5876a45f26e7c0332781372e01a83ee9b8f161c8a84d0784f64d8260bcd07182d371610092b09b7f080c9064dbb8a1a499a2a5c5350a9536e61d8919c9b0709f46c14db786164d5a6dac24f260536c61c5932a9b4f07f49434da3841a4b7a6cbc3d523b1225e1ea889690e3086c43847f18e621fc26cac73924b9363e29f911e9b13160c9c94d83811235f62e8825e9ae313942234d6d8232051a18ac6810629359e13293ca9ac3008c00c8101038203026abc065081935360f481e1038d35262cf840e9a8701840fc4d3d8b3208e269cc1ef03da34ce32c82ea9a4f150c06c81f8903f20dc40f4d1d88fe14348054a0586f20df45024d138bce027c29184469a1b0334983925a9a13033c30d844e9a0b0274276844699e7024c1394cf18416467a675c89925b21522670c7292631331e32782d494af295c52c4b9999e62e6265fc6ef0a551c56181871498f30c641ab4c5980b630b601d8105085602125bac49f07dd2c063dd821d0f260b5c2e693c4925b0c64174801f2739218617791d08e2b06ac36e93fe8daf163c1fb467d8fee218c2f944838256120a2a0d12b0eb514ce049827080a715042a193cc8087120c02980432416368a021c5eb27da010a241c04300a6070c9f440538086014c69393ed19d64fdc6a441f5843615fc9bf40438e1e1c1c02186f3008607d42418eab19e23a92241c4830db21b7471f44839d461b6c71d41f58a66010c02987070e2a19f489c86a90906355c7518ea51c361a845bd81f5232a15a48a48ddd04f638ea0face1b03ea1c541958dbb18060c4470186d1823a0c24948930e89071c1c38a867d22721aa429e86d10dae354c430892d0906337c2828cce925b)) (q (ReplayFast.packedGroup 6 0x2eee1418bbb1c51201620283b5076e36f438b91b91ca620147318d7f07b60434250803306024b7c68093d11cba39d471452df8432013499a4ea58066069c0584e75876a0edc6de91b91ca6398c6ed8d7e9cb70e2c60349ef838a069c4f74e3b8b32171269cc157076e1a5c2a0871d065a0d1c1b58d389c07189c96f4d53a8361bba68bca451936145464a4053a58a4d8a021c6d71cb6010c20e80531a2d010e02186d71aa6396a6cdc21b01121d1a021cea50086366c1818e3a9b37010c70186d71cb6160c9094d539aa63a92024c04907e5014e20a841700a639d26a9c4a9093a354c6cd4e95a5d621fa6a9cd531d29380e086810b1c064f5c74a509b821a1284245c64d09153aae7558fd9093a3f4a755c4a9093e426a18ac335059a1a04358831511023aaa18ac7cb0fa60c528cbc07b232e50a2106c191041a14840e452ed8a162262417c50d25d9209e41788268333082405d81ca832b06640ca54ab807252aa445c339111552fe0cd86c906e552f61aa91e8a9770d541634195832a00a2372c19b0dc952e636086c50af552de25c8d86903f162440f54b5897213946b88575091952ce1509148a95b011411444358a7614dc21a536d806a528c40583ea884b3544a568d4b19d215c4212936c887714ec29b808d0bb210eaa58c56f0c1d5286a5294a124a152be14a82c4886b200c3a4880f0fe610d400183eaa94714ec29b94a2a95b3544692934f1a954e9e25192518a6e14d49d3481f893a0fb492884878a6e14e432684868a3314dc29c864d0932146440f84868a3314dc29a86d909321462a55c095005152a600f91f0a94f14dc29c849d0c9a22149288486a94b14ec29b85cf08650ffe29d853907fd528e0458434a9431ffc41942d58caa0b5203ac02d00e904460268110a93f01242c7822ca93b1b6c2c285f48273034409c528da4e6159c946549b8076016c0425499876e1a4438e53b9813e4ee2979c06725e51a3e34786a8a92f417420d8ef2a5e7169c20752c18cb20b9a953c18325e64a9a5f2c6672581195e32d86570e3919a664d8bc30cd232621b3cbe506cd2226100872b11120f220d9c1fb073e029c0d9528184024a0297cc7230a2219b435892f90a8d49960689264a92b189c118859a8f6f1cc43db54938d1a1a2c2bd541b8c06506aa48c73b247a1a2c354527b840249eaa47c34d230d49ee93d80f0a91b0114112407b8e5a4c9203cc07b000201e2a45c5891076193c91f54898816318ca40c5a30e394c3e9879480a8fb2e7ca3e5487828204ec1dc80db03f2063495154858ade091aa41c6bb0dd952065e68af90cda2c32554c5b9155151fe8f282aaa55f4abc196406180c21032604c385072230221e3c201078d51f661f837918354cc6336850b21b904e6313933102720a7aa3dc50b08fe440a3dcc53b0762189c3dc829ea8f349ec077547782ae05faa3ad0cb083a3c8a944d28901e518362b3856f0c1951ce0ba8772a8e301740424047808e0fcaa37c5e3088151b61a78cf0a8d708441e849a78d7a269a93ac72b0f6f081493a413990321eda099c139000a04ca143c2870bbd51a61bf89c0a8cf4ebc7168530a817270c56b838b157929be1bf8a6e986330c4a054aff95fe2c1c28789cc9397144c4e5532d841e050c99681c49bc716146f14ddb8066376a0e9c50503a5503e394940e98b71c9c62d54658d7241129c9c69327250b8636182e0a5071af494145418d2e15028a4c5a72291389e2f08e269b5708746d54e1184f63842965c3b92595518e31a862d0585512ea25946528c63132a32c33706862fcaa31c33b17bd514e2e6827297db514c5f6833b06862f725f6cbed066e30f26a4c4571a9151868b283e699cb33941f5545da8ba271aa2fcc4b18420df4526545d95820df4566542f968a50bc4ef545b82d207e241bc8370fed516604e84f303393e362508f8ca48f162401b84a9248e19e2a2bc58d04512ff63208bfca8870ce455a4bfd8e1a1c14a2186ee97c72f8c19b834317f951561be8c1e8b4316841215443851e510aa29cacb15c60ce455850538b9e1744829545196ae48a45a1544fa4522b7aa26cb45066e2caa76fc24d1dbd3abe1268eaea8972bcc566833915653ba6128824d1dd1510ea2193cca8932b342178aeea88f3c34a22c24f2045317675a841d1ef52f8e62e833b17c52b465688ab706722c129bec20503fe270a75dc4171d752d2e046937c93cf279c5a54b39968e27841be8b38a88716349e254418946125c7a249cb8a0a272a7f1cfdd1fd212747f1543f86860cec5934e33849e38ca85fd43f0952127c85f543fa176128485a4f058c9a193c782543da87a3b4476b849d1db950f6a1e84a9093e3d12a1ecf3309423cb2a1dc64d0ced4b4e96984d6a8730d0c61b5307959639fc56f4cb18b7e16f46584b8797d231a49838b86a28b21fc01891448253197c09452c78ba209f404492c7015950de19c842ea86750cc5148b43070e3012a1ac509192550cea19839306fa2cd2a19c9dd06f6286aa18c17f02b2135aa17c37d07262cdaa16c387180d1c6638d8719167b048c24749e7967a279c1bd8a22a017402c24e8ffea8571c3438286f09713305412b8b88a8531cbc1e45275a4ea463a934c72d24d12cf61c9837d16794f3e91093cf23e930c6618837f072e2882618cc3106fa29aaa13c2652621) (ReplayFast.packedGroup 6 0x24ba478c47f24cd12164aa83ad12760f7c1f188f1125e24d449c94c7126622a40e985350a0a1adc92d84851261250691b880491e34d9c478853b12aa0eb449d83df07c624bc49a8939298e24cc0e985050d6e24c49068485a63620f4242890491e325541d6893b1282251c4a489450a6a074c28286b7120e151c340884510a21874478943712394d9e1ef83e308c6531438992d2a297452c9ca4a9587a6080c54a814a9e6f3cbc20b8f36a52f0d0c93a46b5882a008400d86b526ce078c0f882bb100a021494b918ea98b0f7c1f094c4a5b30f7c1f1867f25b12a561018a9491fb0d2c2b991868fe30e4419f87f091eb0f841f186b10d5e23d437288fc91e70f7c1f1867f0d0223ca40bc627102d4d261a1925ca4631d04678494f8a7214dc4a74943871648c2411c8232691241e1ef83e3120e4c6c4a154d98e520f7c1f186a319c24b6634092d8a9af0dbc1b881df0e02467aa0cd419107d4a5619992949a030e5c68054cf8caa533aa6ac207249d531606c845ca5ab033c06694c4878f4b541e354d383de1c72479c8f3263623eaa68c32f2439533e08b912986b60b5c89491d6a99b202c9d15335831e0dba5d3d335174d351616c8327064a1c2c6a254cb8ae638a2a64c58710fd531e30e861b298b23bc9c6892aa987161c13e85f722ca21faa60cdd1100901562ce8054a5b3243c98d895081df033410180ee9b7714540ff87231b764b6492f54bd8a3e4efaa47c2030c7d51be108834b07a124961f083e312221b9449253ff869e1dca9f6d31b120925660ef919e92af1ca42a3495592aa255c396895892ab1c9c3948954a7af082c1e8491da7ae24729dfc3e107c64efa9ebc2ad0ad94eee980854d0c4925369dd85170a2a25329ddc8bf0a222302290c52125ed20160138021004a006c402538d8c6a0f7c1f080e308b94da620e8f16a6cf0f7c1f0862d08b943fe23584651256247c87f935f899224c287fd2f712660f741ef83e308fe0fec87e90e3094643fa97bc19125ed4d4620d90e48def038c37b44db840e050c0e443a985b20ea20c5cfef1fe6136c7f8413f831604fc0e4534b8cb61232629cc5315dd4d0e1039312a66b0e5c6de4ba79b7a4ffc5d3530f840e4d2a666c51714952bfe1bf92fa9397272c57f44f18e3a13c474b46e98dd61ba438e4cc988a24eea629c9c724ba2bd2619cabf062a2b92537cae915ea2a8c40d89c694b74f2c2964a3194b6314c664925d1999288e5188a6f14460e5c6194a6f86fa29ba97fc39d18214bae39c939aa5d3158c16b52df806e0faa95ec64f05ad4ac62c185991c29385e14485328ab70d6c70b826084bf00d404480ad0eca1dbc8a387fd04be156c1f5529f806e129492a529b84ca0aaa5cac33b17294a26101929aa4a7055c8ce4133a4a604ca0b1c69702c547b627281288faf0844a3b42cd870a0b3497f87d7253d47561419138a37347b42e2517788a2355a85fc2951b0541d62f184eb088d3f8e22892f29d2f195c2494e75813211542214e6389d651ba72ec4ed037614a21fad37708a20fd4729c015002e4dec2074e4788964e925fac4e509252e4e177930e905f20bc5284891a1ba12a4866482f8e62486441e8513246648d491b842f16d230941978e5317ea0e3c5e7928719460b6441691a5243a4a4c117870b1c8e0dc4448819b04aa2e4c654829b08fe1bf44174e5390921fbc4238af49c8f0df41b98c249c531a44a474e0b8a2610ba702c2010726029c9444df185b248ea6e8c73d297908ee11d91629b7b4d7c9ff9421143136de08484929b5b128c6e54cc7812a372211bc7bb0432193c08587930e8e08dc6634da9859a41d26bfc65905d90756326810d26cd03ce153824481db03b40ea80f29a8b07a41b94d018e4a06142878e9699cf108422e4ce38d7e1a1210ac73d042a467a658c243048215bc7024bd78e7a33c25ddd0df04fa416a18ac38506292abe136809727d90b4e327835b05a52a5639692bd00f52a4e273848c94e742fc7f149efa5622aaa334c66917ca4ba2402c91d0051194e392872b19690b5608b82d48ca31a847d043bf877e2da41bf8b36877f0e541bd8c24877b32c457985b915e10ea6348832886234b3c0e242d1a71a08e214cc8051be227bc6718405076a0ea41db83b9076629cc705831115223514549828f05062eec7148e5d1ba22f5c1788d07077a0efc14c82970f4e1efc16882d30226043c329865123a92a4e1d988051be210145398e0b06220ed41db8dbd155a2abc7298a7695230a349b44a73900a37c41dc83b31b6e35fc0858a7305de398c3278a910582040c4028df11b6e35fc0858a7305de398c3278a911c5227bc388870903ca07b46a281c5034e2a4c1ad8dd11b5a397437786db04fe2da2549c405076a0edc6d44a91900a37c41478283051a2eec72e8dd127863512539cdb71afe20146f883b503ca07b41db83b306ae1a6c539828d177638a40e28d4505ee069c4fa4a73880a0ee41d982c10586089c8de8225239e159c2be8d0119ce0054234846f049e45dc2078e46900b20149a18e0a93df2a444f793431be127be1dc83b314e634049a88a911c5236dc6bf83b503ca07b41dc828d177627bc6a24a73880a0ed41dc8a73049e2a4a539c40507720ecc5dd824f152a29cc729c37b1c512a4620283b70772382c4028df106222a446dec24d0809)))) (q (q (q (ReplayFast.packedGroup 6 0x1cf48cf41d1804a134c0e880250d220cbc0ed88d1124e48ec19e820511ee0b64488814f24ee0dfc49441db89aa00920e8c32f004a0854402414f8e661aa20a6c1e1233d0526891883081471a4419540278cd60cfc4444025889a10540a481d1127600941e983dd00360f841f18913125e228c49a888f0dca2524266893103b619fc1ef88a90406152c4208829104a009c25a88bd0a5203040a6814f21de3e6401a80a701461d3c3a387690fe643641f58ea50b1212aa1efc44d099a076c4988149126a223c4a4893b07be009c4208956804f0744489818f004e24ec33f8149126a223c4a48729125e0f8c4148825110623c4482922b11f219ac86d86a305fa12aa1efc44d0106039c26681db029224d4447894907c60f840e889130dca10541ee83df0a5243f48778f43009e160c8b7444d9276247c2df88d28293132449d920d0292076e497910f111d05260a484d1123d05260a483fb126105262258027297a253c49d83df07c20f8c87d8e6d0aa243f4497888f0a1a13740ed90fe804f24fc013892f0a16223a013c027099224bc49d866709a2154449781d107ba0f7c1f1910322021482013c935004e15e444a8149068e19ea0a4c149089a1abc447444d92761fc448e8149125e14444ab884111064f041a1872910320eac1ef83e30af24c6c41f8879107a15143a5853b0dc61b8442783950afe186c30f862309ae17dc20a844c912b1fc448e83df07c615e498d8027127624bc0a4851112ae210444188190e5223ec98c834311951fc62bc8027127624bc0a4851112ae20f4394874b0a761fc41d58895065e19ec45288f511d6189c42748a5927615e444a87f1068607442b988cf05b2534244ac7f1125e0524428c511085d1fc62bc8027127624bc0a4851112ae210444188050fe24f0447983450cf51fc61f18579004e24bc40c81d107ba0cbc2b987f104a2093477581731f5d1fc64678d45119519ee1ef83e32636074449d867b0cfe23cc48b82d9252515e649d892f029214444ab8841110607442bc89010d024f0419d88ce8af324ec49781490a22255c4208883108a1ca43a5853b07c20f8c3728905075e1a049e08339067624742bc88510d5e23622bcc6271191009e49d892f029214444ab88490fde20f48d28841110620643a581d10af2009c1f083e305de1fc448e889505d2229447689010dca24248d988b7257e4cd2452c681066a4f0244ac93b125e0524288895710921fbc3f88805123a0d2c108919f0e0623f20a4c819125e074449d83e107c6246437289530a0a255c420888329b2052447f834111c1052640c893b125e0f8c1f081d112321b944a9850512ae210444194d9065e20a496c854507be2254487931b12a2135c23f9103096a14ac2158149282d225619d88e0903324ec40c892e8e9724bc49d874b1033199c49f474b8e9624d449f8819111f07441f083e312261b944994819927624bc288895710324e343a581d109b2223c23084631226228c4778939152a22a2447c3dd07be247c293910090331d2c49781d112760f841f1894b122a251c372851112ae2514420883d1052220c4168819120e19fc23f84b503ae48b240cc68127820cec46a474b8e9624bc0e8893b07ba0f7c1f083e3122624fc37286671266142c2a891008e9724ac22f891e8ccb19943308e708aef4aec0394521924611fc49244858d7e41121d6d0cd093a43621b3c70b0de109d61a1842e83a324ec3a583df07c6074413a8521125e24cc3338367263624c42a8947a86cf24bc3a581d104ea24ec2908933120a1a043cc935e84eb074413a83dd0e9624ec24288bf0cce20141bf83e3241e1d2c13a880506fe24ec24288bf0cce0f741ef90d521a205cc2688f29083222e213ad3ff0e9624ec24288bf0cce009c1ee801b07c6051c45a8385241d074613a848512761d2c46088bf1032247445988050cce253438f86b10aee0eb4458838925f61b8c0e883668aef121449d874b118222fc40c891d1166201412b88b1075b0aec15c88c3115e4aac4524275926a0eb497b874b0af20d6449d8027004a15dc1ef83e3125e24cc4a486671032074c48e893104ea4c6c83882ed213e0d6c88543ad87c20f8c1d68527275a1c0449d874b125e24d440c8805004e223c0ab946d0696455a447c3e107c60eb429393ad0e0224ec3a5892f126a20644028905062a51b447c48198d62081457f479991e2209c976474b875a24fa242c3ad090a1ac449f4485875a121449f8517125d12161d6893b07be0f8c49f892f0e3e0e2c33386e3111e22548d287d30fde369c48e880511de4aa447382b9057622a449c88d325aa531c6dc93ed075a24ec49f892f12621c7c333853927910eb61d683e31b1e121445e46b78e9601da242c3ad277e140ca5e893b125e24d439481ff243220fc8d1879911f236544a043ad875a24ec24289330a6e1adc9b381db286e1adc29b83ad127624bc286881908d624e44aa87e51132131c4984819925e14341ef83e3123e1324498847f07f6154487e41db88e211b449c891f298e2554415881903b64d7aa1bd3670896121487fc92f117a149487f92cca6cf121449d920d9256119422f89390b72247a4aac72707be0f8ca6388510cfe1a049f68930890b24cc49a848512aa201415d856c92ab252449d83df07c624bc0e98931263650dc48249498a0a) (ReplayFast.packedGroup 6 0x245e02191fe916f010c45b46c780861b1a08cc04302311c76021871c83f3010c0fc49078e3e4cba387c04311d6103a056c00f000a02b2383c589120d120e1a194248087010c3834199851a473a021c483241606649ee80428e0f1c3c38386ef03324f8c02149158b062dd2489c289239d244614191bc921f08ac486c0150489242e0888896921309f4a01490785f6410a379c10b183117960d4929e88934fcc2244133806e04ca1f4c037026e472c1f445438cee158c8e1453f85f6522a29ec5b90b7a27421f9c5e5148107be1a18bf8838f04446c441998a061c3c383853d03de150c0e3853f0de618241f9819908f1241615d847883cf0ac45c641c78a0607bc1f984db07e6140c0f381ef239e120c0e3490380723934042453f8a7a14fc47fc8ff194a32bc2858c9491ff23fc28885051951240647e8a510a0e292247fcc9b0a0e324a47ec5090a2a32a21f9c53f07e623ee47d8513286923ee52485051489162e2ba856b0c1d0fde2c583f691f3005472648f7850a39421f9c53d149614f471b8c9487e30fcc1f880150ace103a2f2d40714510ca63449266829b0d142f293eb06521c040a648f5813605dca2d48f38c9e161436d85d10cee21d48a387bb0ab523c69ad8251229523be2c484a30db21d4c44248ed814e4c223c6c0cd0f1906ce8d181b291d701946a148e783361b2427e849106e52386053928e91bb027c2f3827091b7081c90481c491b3119423382c891af42ac854849721452356070802891a708f4957401b80364e0205cc20703d2071405ac0b5017222d23c6c20323f9100e3c6840291a307bc69c488d8d7a1bba2e5c7130e0a1aa22e4c88d00a915662e585590b911b8e2cf948087a71b8c1e9401b8036506a467c01b2955233600d8d529197006ca5c419580360652188c01b0621232600d92ce9187006ca4848c18036524a45fc01b290d22f600d93e481a7006c06942db80360b6a45cc01b254518ce00d86328c53006c31448b7803646fa064c01b0191056e00d815a916b006c890415d803605722bdc01b0af522ce36c85f88ed7454c36c876b0ede21ac43486770ac62282458c10b0c9e36aa457c1ed29a522a610083c8914f0eec5d342d385f20b4a452c205232d228e067928087530d241d448958e625072447c65b1525211e2c48dac8faf0d2c3eb4831807608a21fac41f07e9036e00d80da904f0ebc6f6482586f2508240cc5870be520166e88bcc8fe31cdc95a479986f20cc46d4432d82ae0cb23a7c0cf24f51d2e10094288dcb07c415546e3904e2262370c6890f3119f635e86f08cf71fbc6d346558e82467a318c6310555188e395927a8bcb1c2c381895906e505260a493268a67006c07d932c8a5b12e493f44dd86e60dbc2f28532896b0a8416144858abe19f21fdc68d0b5105c60b880e301b20fea01ec03d01090fee1aa81750582078c0f5828d038905c6267862308ca12d4316854302e205d41aa8353065e1a946ea8529090a0fec628838f1791121651589fb07c70e4452841718c46118423284b501c6038406c83e306aa0d4c1978171010a006426e848505811376296848f09ba0fec5e48c95194a327c0968d1c89bb28ac73f8a4a87f719542178e0b1a2d0f8e311845908c2119425a862d01c60d34070824101b2150c39d835506a60d3419782c1090a13740ba83fb269601245c383e107c6093c78f44dd83ee1372311c62d0e7607dc2a184dd00360d34316845908ca12d407180e104821c2c2d486230d7214a491e86f48053006c0144623869a118423284b501c6038412086cb06aa0d4c197817d02ea0fc49a5867b0dc2188c4fb8bad17622edc6dd8bae8dc32f4455386b5a87a093c7d7467b8a5a19ec6188ca5195e4cc464a467b8c4619566238c4f1456310c6dd8c448c472e9c73f461f9e0a3c2c32a8f448af300c46f445738a1a145c2898cd68a430e2c5db44b588aa14842bc86c106a60d54364834d065e03640f584d502fa05d425591f11c4614c407180d914de15cc25a8c9b192a497462145738c3e15cc6de89fb14a2287497c8a4a8ae73b0403785731c1626a230fcc6f186e28dc91b8c128af3115429081eb09fe11942984573932e26644c6854d130515b60ff81fd03f6265a290c62d0e7607dc2a186bd09bb1a9438e44b594b227cc52a8a11139227fc51692952676211a255c50109f61af4298447b88f60e441c78a5e88f72f4c1cb89fe889b2bdc4e48acf24ba2bea1fdcaa315d22bd45778e8315990f8e7719031083240ba1f0c41708363c721efc58907d900961aa93d680370094269801a83a30fec769401b926a006c0e843dd883642c200dc01b0f6d076e20e841b2071068620b8f108037068400d80252996076a00dc01b0b7a234a0d0c1a1003610542b6802509a64e34157847a87a71a24478421586ea0bb20edc1a103a2237419b890c834300942b684d3099e07441d5801b057a0ac42b98e2903b614d4102873124ee507441e8843109218543f78215114e232446b88cd1b8a0334198815111961d5c35a81a1028622ba10ac1d1066e24120edc02509a6074446d833712150746a60802480430c24a3b401b8036134c012401b83a20094010801b03b60214468892729820094490832f067a0cdc47b89032476055c16c9417122248dc45c41d183b60744197802511a2240c1078337100a)) (q (ReplayFast.packedGroup 6 0x62c39d846f08d20adc07c8641020e24948d984cf23b5249613b911b124a45627afcaa115960cc45584e5396ea455a707caef24f22b32492d151076a37541b689251bfe1a3a6eac043227d1316628868f1249062e238846f08d209dc08182b7020a0afc3208645020e446c0c584c5044e089496e8567002a011420791b328ee13d6197910a898b041c07c8105228209dc89c83b7023213144c6418b84ee446c32282bf020a040c238846f08d213d48d7832f031637548d9910a970f2e1c86f4dd5a6ee394c114418b88d211bc23882bf0c8a13d48d7832f0316442a6ddcec3049e3d9a66bc27f04f63ac41278f5e970f433c7fa87072105062e234846f08e2040c08282bf0c82191408384f5235e0cbc13b913906ae0c1c88d91b325e6476c25f84b923fa4f2c910924f123e062c6ea8bb11c1e3d1488384a521f1062ea3a8b870316335c0198dba9bab09fc13d8dd51d614836867841d1e4d47f65ca91fd077e1bd428191ff8d6a443a8fecb87206a09f4778841d20ad476e205840d237f159c9cb5035a06a093c79351af84ee446c0828103235e089c1128567002a103c8d98bed221546be08381050206512ca1882772236050c8d786f520aa3de462e8b74a0ab46fc13f827920a946fe856827d20a146ce75d8d7f04fa363a8d7c143232f14a44468530a313089c1128569002e1112694c4411a52110a27ac2772236041c3228641057e03e408282b7020611c42378d63076a13d4197893301360db4138871d0ade15d434c910b097e456675d8d8f04fe0f8227ac2771ac60ed4a188045174e08a404d92da898b0edc9c984d70d2e150438e92f303d2131427a8492972b2b045778999159923ae4758bcd06862e52586cabb15ae0ce4586513fa27e10328abcc6f18ea28dc28a8c6f245230da45ec20f117a488a513c37b072a289a1dfc277077e301c1c48c4e98230e4c1cf83871821454e03488c8a2a309bc136856f27d1448e8918c3f071230128a5c7350ddd448e1ca837b1835034e069891ca2430e341cc839b1469443e64a842f1885442e61b87b718dd440e7369292983312a460c45e98bd215ea0f9c1e503e605fa7ccc09b04e522f60a288bc8d8f0ed438e86c71f31440638585e91cd943fe3649150a1fb195c8f850fba4fe4c52872c043082140e60318240839f073c878488b8d02222a255c045224a12aa373cae115ca2b8c55089c50dce2b7a75dd039083a3aea871c6910692053a699c225044e005469950d982aa01a2869c9c7235e2b02858c3472525429648b8246a08707fc0fd8978a0733e2420d8eb8a0630c8438e5013809e165c8ed500f894a251a805c947095248527ccc6c30af53d662ba82729ca3107420d90e321d212648724ccf80823942309c56b0c25297652e8ccb24ba333a478c6a111e1385e2b78e169e8b400420e8eda9e733ab420e8f549e3f1a847c94f05893e12a47cd4ef58cae3b4e09191f09d2f3d547ae849d1eb13a1e74384a5094e42ea743d0b70952430a741c4a31fc939c6738841d082e3b4a738ced108363fe2736c6950d2615ea726c2730aea0bb271bc5e30e39385e2ba86989c2b15a46794e0f928e381e25484a721e937fe35286a70e3937b670b85692325375620e8f6c9b77107481790c91fd6433483c804d0116126c6ff4b87970e3e026dcc1e303e2260c0bf44c39e1a428c20c90a480cb01942614dad806a2cf26d4c299083a33fa6d3d23f026d363e7438f31082e3ce26bfd497082e107477a48c191821aa26b6c0a714512e9e0b3816f03f10f861f08ba7218d1ba634c86e89aa732a4385814e9a87024c26e826c817f024405f4d3987ae0f648694d338ace091a68ec0a71455240604893a0895712ac294418b9fe6062c4808ca499af3c94a1e8d1699531ccc377415b848e23240ad81f898a31c2c38086a896eb31445ba8a2898a30e541c98a4097f307040de81f8923f247c8c4852697632ec41ca839314bd2ec662b839f14592ebe7078393072a274a5d3c41d1e3d2e1e20e8eb6916f230445b4b75873e30fa59ec5831c292bfe0bb8169124d2bee0bb816903f12abe0b5817903f113863508f868967249c06144b1812a030a07ac0ff01ea07e20ebc841107a20a441684b109661bec0eb84e0952b02740fc4495803e1252465c8cb09f12a4e38884fe94df0bbc1744a598b9a212a52ac65905d1292627a88ae93ff27fc0fc4a11832e00a24ffc19713e7064c01444c389864b824ccc37b24f1265e0f19298931b0edc0ab81f8930704f40a280da92b3083c06b81f892af0d1ca0b414d85b20532483c517120d255606d82aa92a70a0c46ec2a111b9037e22880de92a31084296406380c6017c0fc494fa43a1504248494d8b12495a4a5c2fb1c0d2526254883b23960f7a0dcc921037207e24a3c9471292403c2518ffc9293125c24c9002928f402c8094945813607e24a0c20b249d24fe5a8915918e123ae55c8a9b179a0ce454f4043808623aa371c0430dc523d602188f49277010c96044f1808613c249cc0431d2d24d602193428dd3010c374493380864ec2498c043155d24be0218d7e9257010c59e4929808634ca45fc043117d249e02193f48caf010c32b49258086522202cc04300b1248e02194989243010c6b6491f8086375232cc0430cb1247602193128247010c091491980864b2a449c0431125) (ReplayFast.packedGroup 6 0x82492752a792464292950c39f07262eda5a1c60b11812b562df8ad518c12b4e56a8ad293bb27745a14e1b88a24dec70d46f18e661bc292ed4bf27711bce25486f2980b1a4416d4a5fa2c647b498d4a2d8a2614445204a1f950216ec5b649cf872e30124d7ca1f14be0dfc5164995932a10bc4d741e583ca071229ec53d14da16fc4e74cb395b231cc2dd8c7095ab16f42dc8ad4995729346258cab24ba32ca94fca4d0b76293a943cc9915d216ec64b52818ace52c265accb5189a0e5c527523f949a32cc1cb8c4aa47b47cca2f85bb28b924f62c1893d07d948be0f081c48de70bec37948e187262382479c2f911e522fe10388bea24348bc9f04815a2422052917c38d2479252601b89488a7f12a429f4909806a24222e9c0450ba539861448e60999f0a246674ded851237b24acc3b912b1255e0ab8956a42b197491f4917845e245a1e3c1fb078d0b4610c82d09d2b00c474a51d38ba2530a0eac4a103a946fe1c592a6a25b093c89651a796c61edc5a25119970a2b341188bde83df07bc5f0833b18a923d604b88f4a1e70d1c8c34b8397062bba869c7470fe60fb2807d00f21a60cfc40b8af2a1a72b341a08c4ca01f2a8c40b8baaa017126c80790f29be311042218d738ade302e00e824497bb315c1ce8a2c8cbf197c8d8919891d72f744758c0b17e631348e98a4e98170cfc88c4bdd995a2f2419f8c4895f32be4a218ace97672bbc73f8acc974b04940fc4b83a1a62bd25abc9c515ca0e5c5654b538e761aa2505ca330676282a563caa307222bd255eccad23e639fc6264aad96ae2d4a510cabd155a0ce45634a05944228145d9838318152816502838f174928865178a0514412d5ea05839706fa2b225a9c9d328d2270a5a6c6f51693223429445218a422e72412c82525fd2d0632b88ca96770fcc1cb8b3986fa306a599c6290bd12cc62888c4e964322340ce410795962e0c1188bdc81a303440834b1da42a402c917894693d715144f54b1193f22ea41cb8bc0961f048c49c49eb93ca345a4f4ca0d072e2f724f2c5110a2629424f1c7232832497a4edc391151927669b490b690a32c944288b16902b278c4ed8b4e8f732ce45a446c7808a0c241124533848646fc1204471813a110a237c6c705d911a6031824485c72d9c5b18b4516d24d244ef42bd96c62d145b4925d13bd041e35887b880fb0af403e810714fd0afe19787b680fb11c403e82bd020e0afc5a242b787162cca03ec07d253e041c15e82b7102e276403e82b7102e083c94f82bd020e20543db815716460de49408b3a856f11bc03e82bd020e0adc4f28b56856f0adc237807d253e0afc15e810709ae1edc1978b4d06864a1c4f442b788de01f41078107057a0afc15b8469028614cc8a08b4d05c61edc4f2c5bf16ed205e19e83431799034e1be8d7280fb4a7c08382bd056e034c03e846f13ae27943988205099e27ac19e8b19161e2c842348817163927ae08382bd253e01f406989d713b31edc4f249d786a6230a03ec73b00fa4a8440a834d0d221aa240ac2bd020e2d8c3db833d066e2c4a171cb5716222ca45a9918f0462469a069d29f020e0af415f80d31672278c26782e3066e20545928851872e275240ac81513d62cc41be923b05b22d0240ac39706fe27646f889d685c7081440a40d3841e01f49508851065e0cf419b8b2516260dfc91d947702ae2c54171814101a54a861a981430172505a428c85116f22dbc982842e90a30e445918851163d01f610780fb00f9486635f914a93cb2c8c1c789e49187230c6a948158e62463c21787ed108a205259cd2a116f127765ad839713b9278e1c8838f13d5205628189e311ce2ce490c881513d54aae128824d1dc54aa625484a121954a8e0a2813d00514a7e15f82bd020e11c494ccb6324f22d128d3d1a724c92d36a1f8b4d066e2cba461c8c30d1a053a87fc4fd092243fa94ac22f0486245e2028916a50303e448e527b8dc64392812d025049e3c3a93bcae515be14544e24a9383da2a4a4e4d321139127de89089f7072a281a933c38713ed495e1bd8393143948fe1b5812505d948f61bd839313e91b261ba819314aa0dc2188c6c92605020638f867f01a21ee203ec07d010205cc1884a398a2a28e2915cc4324f232528fec2d9216146be289851113a523ee47d8ca5192a14345255151938e144c57446138aea184a083c643020d297652e8c5498a7314c566513f993611346218a4519324d2464a5123876a07e255ccab911d527464e889bf0672270a532c50514c91e562cc87951b69406691188bd29193dae00a801d25b608a2729c24f203130565ba818f2245243611382250ace2432608cf6b04f63de251ac2571581289e56c8c37066e38a45f443899822289c50c838914692e2613d8f6c924b3f1482690650e0e41ca27acc7328722b620c5cbc9085e2eaa083c18b020e1a4439d834d0d510dde56587b715bd041e08182bf04ee041c1138567044a005412382b725ba15ac00c82e908de011449281052236062c39d847109ea3144347910b241247c41bb8b8922a1041e0c58353124a04140c5873b08e211bc15f82b7020e394c62886a90d16354c89f817f24120c3409082149333305461c899918f52e26128943d17123b7a8a8cacb15be266455f4e5384ee358c6a9913f249e394a89fc1431ca5249608282772236))) (q (q (ReplayFast.packedGroup 6 0x4c7c4a78d450a62251c4d74add85c60aec56e8ae318a615444ec8af5138e145c5744ae395ba42e49f48c5d05c60aec13b863905062e5256ec2e305764fa431c8ccd18a613242358add15c62b944e28acb27f62b6a666c26f26324094141938c972b409482a94470b0e17448b5885f228e477c1ac85bf14650efe1cb8d5685c70efc32a821305c6512c90e86c728ed0efe1df865519990efe32a82e32896403c90e82d9077e4aac5ca4ccd96d2277c5b1918b168932c64d480a71495317e6588c5f073e28ba658c395072629aa476c20311d926464c89229196123664f58ccd195d0b8e9f4807d0c723d8432a93e900fa09bc17184c908d623648ee91db03410b8e9a582e2a8073a1c53f4f6194fe3a1c62e8f60a7eb01f423a53f3a4aa2e9a82cc5d10b9e41629f6c2c10c820aaa6abcd5707c14b86160864125c14fae02080c0a7d30a347575113a226072a179c2f306020bd47e542f39fee0bcc84253dda7ba4f1221ec43d0a514f9601b80311d9d1b868058c45189e301c5ef86e1188d1c3e02181f90e1e037401453e3916a01a29f0c27927154f760a180b6a4ef0dd41b8830924112d5e5658b5724ee513a9e4cc3718d2266c6398c6b004e2ee29e2c14311b54bb6281818a816f02f405b8945916a47ea04bc09712894b866dc82aa96372c6c5b3833f168902ce00c80b286774bb49708bcd06762c4a9bac54109ad4bbe0b3892725dd3e0e08e892892173e0c48541119f023d8c0888eb696eb102c20689dd8ade4dd21eecb7513b906861ee841d0341454e9a59447035a277a5e2cb9717422f145e386e1179d13c625d84f0a227444c8a953bf94e650f41258faea76311540fc49dba67629d44ed8a7a9adb31448a54d1d9a3a264a5c1c42d0ded076e12581da946b2a5c51a8b82932335b44c85377a6864312709c27704de0a0c70950c5989e1edc65750c1a36a431436e90c0a6874ddc98c86db288d3f265d889e08edb4c64812944704de41542c3808922d6217c43391470eda341c7528fc896671a345994eeba1463c3420e93429d0f271c053897296230934775416182c22c4267fccff1a3e1b6c68c4b1181c25052161c2c316213a0e7438fdd1d063fa21eec3dd1e1d384e98c902520aa00d42e88e12a7431074777538da0aa161c01a916b1ef745941f54ac7958e2b3276fc2511dbd3d8675a8f7b00623d842cc938ca65f29d49978aaaa72f1964186538d967a3dea9bdcb070f6e2b5a99dd33b15ae0e345555027a04e093c7895377a05a093c78d53679f024d7e82b827d219d4d763948cf6845b15ac116534ba88e4c6413f826e9c970be41818fc8877f0efc72553439e1a428c811803125614cee1cd8395153d4cc6667804112a912161f5848516792b3e567842f15ed33562878cd4a65f0e7c4de490b9f023d8c4858eb6a65b07ac0345327803a41d2990c2b122914c7ea25900f0612487298dcae915de2b3470589c6a6333c64127902aa62b249c0604c1d948a310c1be8c1ca627195c246495f92be26b2984caa31582271c57a854d15dd04ce0cf813297532ea45658aa1067e2b8a519d42514654c160229456a5ff291405389a4a5f717c463e4ae195c217c45724d57a5e6355a55bcfbb1ea609f47fa4335956e2c1419a8aa6a5f30f443084ab5956a2b3c1988aa48cab084432a52f7819e2382599c70b0d162cca976ca8b14ee0cd453a4c3d866a2a825d4c817187a0d045d44b2d965a0cdc5a352e186820ccc59752b3950e1edc53d46358c6a1bdc071947e918b231454388c712d626ec54692b314f13dfe17381f89aaf15042058d570b460caa72bc5df278a0aaa088c58302211e763c18e570f390446088887e9ae718d46b94eaf80fa03126b9c0e3055532c64d080a7147509be7bf82511d5d09b615086e3058205341378d7304d91b8e1508cb08d331c743718698864f39b419352db806201ca96cc031006e3b3296ac2a90b414156777824f202d3dfe75a824f1ec1304682a8c111efd459e8b38c4aa4d30484176467985920b0407c82aa8ce7458c3d2455d8cf21574339525587660ee416052418c3a49a2917c0d7248144de09082ea986b44dc5784b3b87060e7461a41079676041a632caad144648bc2dd8a3298b750a41e48c5b19b529962b9851114c925864b08c4e981f0de41c88c24946728cc607838b18c92f7623d8bdd17590b0e92a8c3f073a28a2160c2c100fa0b0a967cc75186e0e5c51b4c3b987a16ec61d52cb984a313c1be8a50a2474c7c5824d2398de10bc61b49afa24626bc6918c56a4ab0e441c78a40978331ec2178c38973f2e7ca3e8bc0a45f2ab451185bb2849126e24d90caa2474d744d74c279892307c1bf8cae89c7309c2718cc294bb297451885bb089944062488946a017310c64d839117850f8e1f18bab13f60e5c5e743e387c6313c1ce8a2a87c70e3c1f14fff99663e3c0d58f54946750945194cb3835a069c7ff41e983d248ba619c1950a012efe56787b715ed2e963899100963b00dc92a412182422e922d4c62b0b512b565588c3315c5251e58e8947094e402a569cad515a52ef654f87b7154d29265de87b717510b9e5248b0e824b0494090912305cd2aa65e68aa9154216ec5df4aa98b7e2aa21dec3bd196538de22385e18bc238da3b5c4a70ed54b065e8842f17594afe2f085e31bfd4aee272848ea56b) (ReplayFast.packedGroup 6 0x2096643839d147d14862908dbd114e20922d0d1490482168402f845c8a43229c2908dbc96bf29441c28a1c96730e741c18c2491ab037446a4b33975628ac1c18c0694370de450d43678e060d9a196c32d06ad2cb668293b09617134c23e4ac98a624ebc5484ac789aa0d5a548c175275506fe0df81bb03f10f4e6118ca1194e0f4c5f947e18fc20e92535c65d262129866248505188d0dae0fc836b226d26467608991083a3ffa4edcd73058d27260d581ad1e71266632b91f693233c9420e90cc92373d0c7838f251dee533c79e490ba63a2c2a462d08d20c643bca6790ea917f2ce461f43ad875a437245cd4411e5a126479948959812315c1bc8c2891230aac163476d93922bda32dd3cb02520dc41b7865b23611b864488ff28ae730c49e585730a1729ac2858a608c0f4e3c30346c98d7e24ea354cbad0f6e2f42345c12927964662303c2432072485448b4605824e5162300cbcf13f60e2c5d045ff97022b241188bda824b049417444c59ae61e9437b4311a59e455a16fcacd15de2a5c573889524e249920edc23d03b50af616c91fd0e160dc2125cc4928aa292a0edc157117e47ea088c5e3234102ce45c91fa80d33dec2fb40658ace15bc2b8940122050086010873b00ca01a430285ff118101a60108d6d00cb076c010873b00ca180430388c080cb076c15d806904960194563802109a60aec7074065804238a4088806900ca076c15d84d509a60af405b84cf25563ba405982230db60bfc5cd8337176d02ce39d86a90d1647dc62880b3275a1b8419b833d172d0af615e8b9f2555092e01081db09a60aec0348111129e0f8c95541db804201a40328dd1044e0894a468569002e265c13993ec80cb190403283b500d2008439d8e2918a20a0c36440658c8600846b680210e76374426984d500d20444714807d03b611d47af89db0c5a0f8422c894f040e063c48e93f3240a019448f41db9ba2133c7148ee9239e52341378c51123501a601080690576134c46181db27ba253a034c64300d102ce9a98451098901a601080691ada050c32a84d303b6253a034c06900421cec354868d26a6195403e85cb09a6135426781db05de044471486391ada0c34248892f003e054c20891fb016623141c4890b07c226444cc42239e76107420d90e880d3265c90480210e761aa4346868b18a2195403e84d3099e35b4186837509220b7c66788db049614c42f391f9013e239c11188b50052498c034424b862214ac4a38b5d148a324c97f8c431a02326a0edc76d051e1db4110807d27ba0aec01081110e7618e41588ee91aa6133c26a84d315220a0c1378edf25561aa4628868b166649dc29889af1862282c8fb89eb08ea092c3d7845103b6474a505d1010619276612682511dcd1db6321807d004219549708ccf04de04447748e290eda4aaa48dd209123526464c88a2d190a145c51d491b86e64aac248827f277e2cb23b6c27f28990af67af93dd16ad044632186551396008439d8639099e135426982bd04ee0a0c3b6816f26a631446b689d906ee068485c891b098a49ec08881bb236a282a4ecc0210caa35b426993768edb195401082bd09a6133c4e5863911b64c6c14182771c261db42488a72857b272c15e8af911b50af60108d6d0caa134c62980211ada195426989cb26960af24e5c07d0caa0a3466792e1239d04462268b57155a4f2c29589cb13b10086010811105764f74807864316be044415d8021033e18e45ca86f516c2140c2929448972b008408893dd16be0aec0cf863916c22b1c48d4b6184ee09bc81293192686333414180350bf2014c9d04b5f851a04424f7cb9313de2f3205bc0b711b52cae5958b5f166e0f4c5b041118042044457cc14329190446088920700412b8e87e894695bb3a5c7828f8d1f250446088865500420b0492a88db0f7304ec0a081bb01b62e9a088c021038647ec0a9865500fa0b043209330804300843dc860902221bd2505c44b18ba068485c84510bf2217c43387ff0ff64e8c7898d892165044608884150aa24dd401081110f720aec30485510a0609dc20a86cd27d201f499b944b141527461df89d09417112c62e81a121721144a249025204e160c89a41ef83de2be23dcc643004219543dc914b0e162b723dcc11127d2317403e8655141627648a987b89417140c2a88a0a9237511c77541118042246c32a8ae3022218245f69381230d04469f4891b0caa2b8c03e91dd186e2d440888393146d2d2692b942d14552b8e32180210e6a11ac32a891b16924b2456ed187289528560cd94bf05be0c424c8c99128a1282e5058b45085e2d8a505ccb1085e34724afc04d0b3246e248dc91b0caa2b3456c87b722f5246e01093e90c72246c3048ccc92374fa432a826f00fa477423586432632469c658827f1cfe34723dcc07d0c723d82312c517139900863218020877f282c1a1833714290b8e62f87b880430b8c15d8add0042189448d8465082a2b3457a89c7077e512a48dcae30c4b2b7417182bb04ee0a0c312821328964c7ca3b46259dbe086c955807d0c72512c8078cb505de3514a078343184e257c992891b1456313c3128c06804300845ca846b15b12e560108ae385c60aec4a7cacd15de2bd44e38ae9072e48ca010cadd05c60aec955894f08d6084c5f68ba900424872125cf2f049640fa4a7d44b201e)) (q (ReplayFast.packedGroup 6 0x197c20a852909d2443c56e89e504f209fc492465f86da0c1c88d85db0a0605b41a782c112b20d1c1a98175065e197c4dd852b279613a41c489e595ba2adc90784a926bd26ee03e8bfd244219e43d291b328663a3232fcc55178216fc56745db86da0d3c1a3807d0cbe515c2c680150bb619e4940824691a335fc13c8eba8cbf05b41b6834f058225641a3835302ea0cbc03e911b060e1bd432f844d1116251c32d8a8918ca1054373488b9376315232fc6f500fa197c20a86e707122e045d846e78dea2e1c52e91bb13ca1b8232fc6f500fa3a5c3d291b3182a3a32279d22117851136445844c86db13cc1b683cd24aa05d407c8933044a4f6400b801928ce4bac59044f386da0acc1a5924d06da0acc96e836d06aa0d2c0ba91d1044a089c9ec80190ad60ba403e84f3099a47c44a3928689e701f454484d70dea01f437391b30972251c68b899114890db60b68175065e01f4160895923a2089411393d9002a00642b385690ad60db4267834d09aa10448f88d3309e6341473f44f38dea251c40a8a3117c611341f092fb20690db61138569044a005c9ec816d0582256410780f924aa01f432f84f3096a3b9c139832d03360db43818cbe89e7089c0b682c1041e197c28183570ad64f6407c925502ea0cbc4688c7928ce48845e1807d09e62adc98d818b245604b494f48d185564abc9e68a5b226d197e1ab822500324f648e8816d0582256407c925502ea0cbc03e86f5102a3024781865f054a234487e8ef69e0701f437a8c0906ae05b44ac80f902ea083c154832105ce251c915465f8dea4abc32f8ef7928e2972775c2a920613b9e04d83691eb244da74bcd7308e53a3603e83e118764c1a73fc07d05821bdc9db4e538b0615fc2c090f890b33c3485190af0b1221625d7cbaf2001385ea068a28975f0c0c87c48518b0a17ec8b2915a902b20544284ae1975e4aca4fbcae114f9216696d803110b121464fb88509bdf083c03e92f90581348e955944699070c4494c920d22ce49e48dd4c5d9a4642e462e827f234d23ae4758c8198222f0a51aca3514fd2b7e56f8c811905041e20283b5020e37ba631c07d0779317e792824f20652f5693f82ab1ae6318a50cce531de11d4e2c487528dcf1b9c6dd8b87156e176413e935f20b61c1c824467d9b1e088c2c28d8f1d764b1c6bf4449824e1122279ca190cf9112604e84f308912e965d290b0976b2ed42178bd489f313f48f282730d8a13e261dcc5f0f6e2b4c61d4c5f9902385c62f4c818b7e16ec640476b8b0a1daa0dbc7b7224501e60db80789caf1c443774a8996ce2a245a84e178b7a320a619c18d222e385c71b4c0f8a024cb46194961a1a241e417d8fea8e47303c4b0454f8e46153a720c993085e26a2612c387073e30925c4cb891f21388e27984429b77335c71182791b75388e80d824f1df137be7208def0e0e35e270dd06501123e42709c0351d5936f65a0818a896703140e084b293ef4a844fb4b3198862cc46244bdb8cce222252acbdb14a935b67d482fb203d355e17c83031f492dbe235861095170d3c16445d99d6e093c7b142638bb2098a4f0c23117e126ee5a389e116d64d245b7488b94f629dc4dd8a8d11162a2a538c0a714e11a6632b8698999b050c2984cbd851e1842602c64319992f8e5a38e7f16d52f0e5a49298944b0f541eb90e08103313c6228c41180e31345c286b1010123f629a85390a7632f2312ca250c4a2c1a285c8fd0a1527ce1b7826913e52d7e197830b128e11325a1c175159207325a0cbc9178614445e746eb8c061bac5a148cfa6e6233a47ec8fd16812b462118e1a86930d2460248f384f623ca532c2911d11298e05d92b4846f0bec11b440387ae100a332c3d50cc906e601f81b891630bec4584a6197c62b4252bca611885142e52b8a650a151b96929817e8c33185c30c87928c672d7c5348a710a0e298a16ec2dd1cda0cac31986e49a3b29cc1268fae8bb750ac2ed4d0199ce06b40d58f5099b30944a1e4a19873244841c08a1893ab2c944ea851516452d7e5af85150a123362673cfdb215606a47bc4a6b823a29aa66ad111217529ae7468a6b05c933369ec828f0c2236541644b49969250ba665ca4f0726313262acc550f6e332a5cec28f05911cde21086f68cfb44845ce9267162d147e39b851f0cf931863078e57002a52123dcc3b90f71317e66d87b718c1315e5e78bab06fe2e82629c42b016d22e6101932a8f5f22e43d74c3f9e363c3c24e8f1498633ae475f849d1d890bce17994049853036c1634c27808a2482611c12105c92d069fe8cae952715c45498b408b431e9437b85a0983700649c28571273930262aa8744939f129c4e74aed897a12ec7bf42cd95ea2bb45758ab315820b345514be7a796111a5edc3b505c9233e71188ce97a3105c7814bb79e6a105c7954b3ba1a2435420c8f288dfb4f8c014463f8dfa18fa512d1af0ed90e1659d8a71070a28925afccd519bd2ce659c8b5e9753005c11546a38e521a8a5cdca3718d21434636425d86b6097250bcbdb17ce0df450b4249863209225cbc0d9276d2e565ee85211703196c4a349cf89463faa45fcff7094a4342453cce708f10c760f581e303890c6e18d831d06d622bc0fc4383a6720e0ca088a4087070e741c18c1a87e70fcc45f88a7139d2d861d983b50a41229e1ac838b07e5) (ReplayFast.packedGroup 6 0x41642fd920f0b76217c33189370f250b8e03e832f020e135491e8107099a1354268807d054a2ecc171929f157a46a40c542e3992a32b464f8a4b18922f2433f866b03fa367a0f9cc990686310a083c0790572318c269810715b2442c61b8311067a0cdc5dc90e317d1041e63180f9020a041c10781f3076e51dc40a923a83e71afc1078079020e041415782b901f2318c03e84d300920a3c14181f311161bd426984cf26a6314440a837105c649fc1f085bd14450b8e46286e7166227ac1718573171a0cdc118902283e701e41478c6309a6222c03c82af020e04140f9820f241240e49118283051e1afc07c8c6309a60124267810301ce09bc46288fb09f639c46c783e100661b7c33e44fb898245dc2b88ed309f523164ec936920491afe03c82af0572318c03e84d30d7d13de04e84f7115d1afe7078aef15e22a5c4a7945d26fa490435f85eb1951222e29485310d7a32a242cce0f129e479ca2e4195832a2a5a40ac04506122482363c6c717811cf6955836c8dcf26bc95585bd223d0cce5cc833d06662f82363cbeb066e30e2173c1a1204a09bc96c858307d61ff43b7938b015e3ee40d39050820f318c1aa8353069a1a9c35284d302ea05f41978079041e01f415780f9051e01242398283020e24cc17386790e1a1bbc9d78b9507c2442a33cc6a70d4a11746ff809d11d50b9e22b82e6820f1c449a382990dde2d846d4810685cf07b445782e70ce61bd44a38bdd245519ce27785288cbf1034925840a836f2b4c61d81b68a7b14f44e28a3f0b7628f231bc5d110a1126e0f681eb0935177e83c8eff083241ea03cc10500f10a961528bbe8a032f947228b24845b00641164079820601e224dc12308990f76252849a87a321641b6d0a9215e127485142e397fe2fdc28b8a12854b447c2dd8c5480f30db403c419595ce2acc7018aea82b331a404dcc970b72326203cc19500f201f41434079832a01f40ac8dd1096a446c26a84cf24aa03e403c8c51054a52b4a468ba7195215a42b5809b0cbe09cc50a852b190623ec4a789d918b90a960ac807918a2374488d84d5099e01f4654853119060f7440a82e3061a27ac2488991128e3f220acd255032a03e403c807d07a20a840ac8167174e026c80c80d50842135c0b0847282b306541e882a50566446c92a8079041e01f4a3b817f241250c40a9815908c617f42808c090cf214c457145018dea14a435e8501260612442b5830d044d0f4688d9255032a03e403c820f05824b747b58d950bbe01141e845df841e01f40bf830d02b212449438531128d0a1e2c6828687a3059c08c8ba7142224c21c4c4cf09aa172c87d4215813a11120cac36d0329065e5b285bb16cd065692a80f900f2083c03e821502ce2e9c1c48415084e118c21084d5099a0f449d7804504521b1ca4685670afa15a42b582ef23ee177c53f81970566467c38192930486035494381950f5e23ec12782512051065e073929905c6065c4f59019088a012c48d916f1189177e9d7807d0c22083c60885df0566467ca6b87032526090c31b8a348bbf222c3d78251129d0f46982820f0d8e52341e89381244242c4a258c8089ef13dc2234389842a4c142ef821500f201f43738047008a08a436385670ce631446e8837119060f741c489e70b7a2ab2339c4d70ce601f426b916304860acc54491b317da3042373d25501f208545d38079041e1b9c36383d10dea4e041608e5d25261312373c07d08e5177e10a807d291a177c1de4637982236ec95545dfa6c2177a2a0c5411c52135a306c33d06662c9a10ad25500f2083ca3b817f2412054c0ac8215084e13543069253207215c415991f10c6e14c44a386788c6f083c2b8807d2502234490494770dcd1836107817f02b201f430686370a62282c943467983de44fa31bc07d1b2a2ff433c460d841e05fc0ac925501f201f43068531250e251c769856b044d183607c860d05561c1438692850ddd1836a3582c0889b3b4c31b90fc842b113403c820f286205fc0a9920928ee314430692530ae20854186460d80fa083ca1885cb0bbf374433c444d80f21134107943102fe01f42e585df0e7a1ccc33c860d24a5177e107943118a2172c0bf815524aa03e495382ab1bdd1136107943101f237440bf815902a64824a3b82c117aa31446548375102a0b94179844d1822446c69992ab0bbe3d7a475c4f71c6d2346107922528ee4824186815323ce0bb2445cbb124551b9e8f388ea8dc72dac93c8b468bb7176c51d45df91a20f820cbc20f03f2065c5a445dba4f228a2279c53109f9113640a8b2313aa48a458b407980f20db626884d318c501e6279807900fa16342ef407986da0d1c1a7816d0582256427986e3052a0d4c0ba832f089a446c07385db0dce105429484e9287a1ad403c8fae8dcf01f461d931a8bb7140c8874369813604841b48e4c889b05b41b6834f0582256427982a501f24954107834f068e0d4c0ba832f00fa1bd42ed8c09089a222c88d894702462bb487e465fa3ca066c9dc45db841e0d3c1a3835302ea0cbc03e86f51812176c88d865f082a1b9c570923f0b76332a32fc6f5065e135c5768c3b16bd176e0908369125d13ce1b6834f01f20b041a3807d09e6515c2c68c6089e70db418385db069e05d432f84f328cd197e1b683072236176c281816d069e0b044ac8175065e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x449c3b48863273e02c41c58e0887230e441ce8397153d0e464de839113850cb6381874106591ba6683835b0f4e1f7c1d246e787d621fc70946c99f0e3dbc7628f771f2a0d6c3f093a48d7f00dc01a8f5c8cfb11e444984448ce7392c6068fe88cc7229c23e465f80420b1a312c23d05d906fe37a81bf222a395a300c2071255162e14288908a4b01c423e4333893611f20f6c333156907960f681e48937126c29286f48aef0fc497980208ae714e429b8c9c8937190c292849b039a040c96681c9893614940e682910936155c29281c903d6117c0e6846708ca15cc940942b11f2117426484108ae7126c2ab85250bba445c0e444fba4061ae437644c5906e0fba25ac8d5174d126e29286f5051e149498286f4892b022c0d24473a6c64b14704446d80e20b12226c203223905660f5818f02b10c6e18d8124881315ac2b3892c87a704141e8c03b28e10e3685390a921564fe4851438980e22c2a0b2c16503d10e062738b0e86f74fd4239437780e20b221b8c2110e824fba18ac64f0216369a188c3110e5a2c22188cb030e4e2c12122d24904890b9e2e8826085c73e4c36d8f80834b00d40d292b685bf16143de87bf0f76218c2b288750be60b362d58670857318943b64271916a09cc13880db12690ade2a893f5276d0ace17d8e18855f0a8413692dc85170a2c94282a580e20922042c019003e0212072c05701c90926321828f151508ee24c9474841f39443d741f3986a29fa0dcd0350bb209f450c41b79e52107486841978ad211120c6c733279a1b2465441638df64f020b0c551128d03e658c8b5b16520c5459a40d9897a3b4a05dc2b7169d02e659c86008167069c7c840af9b6a410203cc495082501ce2a8919680e302cc0b980790166050c0398405076e0ecc9ab934d157233f4127807101764952038c073080a33f40268079033e039c69d9255005a09dc038875f0ed202ba059c07303da0ee41d98079275602ec160408197922d049148baa80e7041408180730102011c040816702ea01e40a0814300e6083c03e80f9099211cc06c8d27126a0634059840902c208ec05c85a081f301e4039808102ce065c0ba8143041e01f407c8ba7126a0644495816324fe07cc26b854118a22f5c0db86f1037218420f9c4670cbd06e626b8541051e06de62886f1036e06e40f98723178a402a0f9d2ab1c1d06e686290b9059a46d439e922a836f289c885419780fa2e5c0df41638102059c0ba80790282050c039820f00fa03e45d381bf222602e40b184d30779058e1c484d681734fc488b4081810201cc03c807d0172236c0e693ab1ba20b040c78191031a1a9c352834d09a62d0c9db8e3728c613146ff86bb1f3102e61078079063a020426793ab032224ac46d8073039a140c35386a5069a0cbc90882b909a601f49db8e370b421b5c8ff9448816b30ec0db83768103318c039c4d500f2083c05c814300e602d40b14073884e118c05c80f900f205040a1846d041e01cc26684150842059c49a81f9037e444c117948d00f20504464804b03224f6c0a180e7055e0ae469686f5201e43146de808107220f4205cc07300f2083c05c817e82c703dc0dc407382ea040c03c84cd08c6083c03e86d700e6058c1a7834b12820acc1e693d925ba49340e693ab0936140c0c892870d6a2cac5608aa3070227920b1c07301f21b5c03c84cd08da0cbc107807d02c6255c92781cd2756140c564819117fa24ac0cb910f28921ad459583d3096a16ec4f28c2106f6312a0cbc58b25021ba20b1c4cd065e4f64112822702da005c2b4856b126a09cc76981cd0a06058c8879449032e27941c68381180d01ce07c86d700f21334236832f082a067c10780e704ee298c15c828f055e0a0c0e693ab262e48442818191084224ac039821f0052012c887943d15ba00b42bb80ae80e701e40e68503065e067c03e80e702c6443ca2486b5287a2b74124802d015e1d9c3b7875d0ffa01cc6c4804f12c22ebc84387a920b9058e5e68bbd0b762ed20accf99055504660ac853d025a2aa2083c1632652104a06ace17071e286a03cc079020e135426883b70766512c20283b5076e0ee41d982e322321edc4f08b8c80f3041c213810300f1020ea2e8e0e80f301e40838083041e0abc2318421054a0ae426684d509a209dc03e80e701aa0b7c07c828f05060b9c08c86f50e8a113418881f304a21eba188c6f5227e32ac1b685bb19690b7e06a8079020e020c10782af08420a9415c84d509a209dc03e80e70a0614a407c828f05064f2c16f822105ce2e9c18484ed09d22e94a25910f247a0db2173d477241240e4a2582e685bf309ca3b924d15720b9a06ac10700f20ae426880d5051e1bd44a740d580f2041c041820f055e118c21082a505721344294837105060c440b3889b117a035411782de8623041c04182a509a201e415c831086e301e40838083041e0a9415c84d101f20a0c6138311a4122162152c107084e0a92171d45d17650a9603e8079051e05d41978107099a1354268820f08c60abc15c80f912660a9437a8c090936251c89f42a581f224cc083842100f20abc15c81810a06041c268852909da13a40cd82e3068e14c4366867302da13540418283043e0c1c60782430b220a9403e923c854b01f403c828f02ea0cbc08384d509a2105413b8d39170e0a945d98abd0afe) (ReplayFast.packedGroup 6 0x1a413d8ff6929b17447ae86bf04fa01a2214c42904e124de024900284e300ec03e9471200a45740428639242e40542bf80492006105c49a883122d215a47ae91dd16a209c413e8fc6926b09dc141828d1f8e1afc2e88068925b482c7ae49218206247e215949a8df7010414681030962402490590150afe400c6d28ff7124218e437d8edd083a173c1468031123e01a414a827b1bda3f1a490c28d239e040c545491fa9921fcc48f91471f6a0abc7e3827b10e1247e3f9912b00621664026824f256218e4a57823892370a3447dc041230123ae027937926b523460e689de80c349fc6b9806117a9162e3b9847c81bf162c14680df028606620afc15f064923164628cd52185231646290bd093a42da462d111093242d207cc0f916b1229e453836e9183420c36c90808b1705d492a871b076601c40fb8405045e162c0b989ca917b01c416346b3a7da0b22167d0c1215e42ac36c90ac830f1acc1678186914f0ed40ef81eb031e309a44dc03514a5222e0d58859894a20de01b813723960fba346c07108ed11d66798f99038905c603894ba82ab063c535836e817b134c03884d5017a04ec0c783b5174e050446a8474817b134c26a818f076a01c423e837b017a05c449940bd876a063c26a84d306f6055455780dd017a45a49d54155831e1354269807108fa0554010929d275505568fd815509a613541bd807108fa18b41039477048e1cec346891f25e91ef687890f90942400205ec207031e07141da84d500e2484405e88b500b247ea3b3c64d080519662c48676816702cc800431b8cb20c6a191c5d122e639ea090c12106462a54014460b848e15c493446038db61ba21bec6550589075e23f850503ae48e2125c24904960df441b923d0ece4b2c44587350f79092e42c876725962d2412591f30e660d4c44d860b0c06230244dc7330dea2234269852884971a6c91e8c070ece4b2c42c8b4913ae47cc3958071131e09240fe82b128ba2dfc1a183c9019a1fb4311877500de371460981ad08d6092a448c1ab085d222e1478b4884930924304c07112c90926304945f111628ac0738767259621645a4889b0e66182c301824911811826515876725962d243048891149e226e65486f518a2140c2a8832f049710bc1254891969228ac100872b056227c4a2e80cd0686188c1e4806f0fda28dc422846b264a092a445c639247921665998859143a0de44fd485986fa0e3c5d048378ece4b2c5a484d3049620dc1478ca8906f1d9c96586bd188e133c6228a2b03fe301c6758c1c902b03343f0c72900de33123dec0730de91e9e03889928ecf1d9ca048a2a8ecf0e5c72d426b8046005c13589548de301c40b781672629107e01082b122350cee254894c851710849794075809e106403a40df82de037a12fc4211fc5071e3d18d82807b10a401e40df80e24bba02ac1c71ba2097c02a908501be473c9428f7704fe428212fc0df00aa0a2c83b81c7237a52343eb833a838f037c02a91bd1e16071ca4f90910516107412f863900420a848e79285209e3ddc8e990a084bf0a2c83b80df00aa46f47858251293e424420e85830592039c8a241c78582015602a828d1eed015684281c71e16015407380df007609dc9ea91d124e64284848857d006a1bc420f405b87d602c43fb405581be071c785803b04ee0a2c83b8055049a47448109091251a016c141829522c2413c20a825e80ab037c0e38f0b0076474493990910afa00d43b3916100aa01743fa936f21291d9e06f91d1212200d40e38f0b27aa4284939857d04ee421420a841f8fc20faa02ac74d0f2e037c8e8909100760a2c83b916100b601748109095082e015461e91e087d300ec8b041c78506413c0168277210a0a3c85081c72122161c05887f71b11071e8e880df8516037c848858f24c20c3206fc3e921421d9c7bb80df082a161c3d38f0b10fe1fdc016828b20ee421413f80b1209e071c14187bc81bf037c84a88150f4e3c2c1f490a1051641dc2bf8251083601249c3909081bf1e9c785828b20ee037c810841f038e0124848441f8f4e3c2c145907701be408420f81c72121037e3d38f0b0ece3ddc1f490a10516019c06f48158f4e3c2c3b38f7707d24284145804b009e013484a902101bf1e942d391630826112c93f841501be107c84b9091299a53223f0c7f701620a0c82747a7851605cc186476782060a34062828b02860c321fbc6d700410fa6147828b260a0c32145c767210a0fa40be8f0b24163ddc1fb9091083a160c145904f04f202243d387df81ce09223d3d0911eee05f474a8f0a87ef0fdc1f44767a7b20fa63b383e902fa3c2c20e87a68ecf0fa43d390a10ece15fc0be8f0b006221fc3fb913927a6421413b82831eee02c482747678ece42123dec2af20411e9e8e890908ecf1d9c1f481988ecf3f641f4817d1e1642847bb827f034e1d9c8488587034a21fc005808b01121fcc84b904f22560a0c4a992dd20421db614a824f1a791d9e8e883e987d21b5c848473d8506446a1f4c30b1fb2421439e8f77034e428413f82ef02fa3c2c20e85871fb20694007808b01120fa42f29097209e3aac84f875d89ca4ee239ec103051a446c84891950afa159c0be8f0b083a0d3c1a382c9058218e414a912d204223e4123472782d22fe237dc0fb15fe030a378c415082e51c484a40b18112)) (q (ReplayFast.packedGroup 6 0x1cf47f588ef015a09c41418fa923ca358c7f782950b9e022c71980eb083a37a48df81a481f70c2c1ac80ad0e7a3faa056c30b1ea63b3c0168075060e3f2c3278d771af601e417788ef1b121fcc3fe87bb0ede0b5c007810f015a044c95b80e901d61e3a03cc30b01f60bbc03a8079060e3f2c10e864f022e05f4767411784e23ea42cc873d1fd600c420e824f078617c495840fb80f209dc1858075060e0bbc13f911b24aa09c408b8fab1eaa3f346f691930c9e0a542b4856b19e60d64a5f80fb1da21e0c3cd87bf05ae31dc08484931ff9045e03c827104ee495413f830b00ea0c1c08b864f1e9e3e946f69193052a15a467980fb0f3a3b2a08bc07904e209dc92a830b00ea1b6c13f8585060e0bbc08b8f4f1f4a37b48c98219052a15a467980fb1d961074166912c822f01e41388277061601d436d827f0b0a0c1c177821d022e00c4477841d059a14cc0ae8f4b049e12120aec27124aa446c6f680412326024c14a82a30ad215ac8968cf31f6252fc7d791b1091a22d40ae80f5229d14ce33b9245112d045e03c827104ee495488d830b00ea1b6c13f82ef022e3ab47a588310b3215a42b588f504ee490c92a82730a662b748d88afa8a670f5413b85850cee21d443d8b010ff60014442411787aa01e4138827724aa446c18580750db6161418382ef2326024c2b4856b04e60d64a5f80fb1d8e166408b85330b9e01fc76a453387aa36dc6d5411780ea50f476b8677022e2c0443a40fb9bda0a8c07d8e61031e2bea1e1c41d00620b3459e40798616255c050827700ea161418382ef065e446c8c985670ad215ac299821b04f617446bd8d771fd63f2c6bc83d50c9e17bc76793e511de3fcc03c88970fe61fe43c985990b2e3ea47f68e9f00be1e945fc834510d6164c32785850cee4d5436986cf0d3a16c442787810fce06d41e189c280f33fac20e83d50ba2086c03a8585093a3fc48cd8fef011a53243f987ff0f264d9421b859709b2112c03c8fec8bdf35e42f7453384ee0c2c4ab8d690a663b242f7caff22d114ce1858075060e3edc327821d1f761b6c13b911b1f7a255c8c985670b0a0bbc018853311de0a547e182cd020625aa166c3d50b0a17bc6c487f30ff21e4c43582cc92d710746b4912d1f463a7c02f8bf9018914ce185827722363ef4018841d00ea1614299824f12b2039c162863925612566026824f083a39aa4abc5eb156e09ec13f8f4c8a670c2c7d182c1068a14ca4aacf1d04f63bca4a9cedb1e123d244a48f30929f010406347b3a3b21eca4a6c3e104460c0c738493784f2277a14fc61d053d24d639a8b4c925b042c32793de91b30c0c085864f22510ade22582b69173190423e48b5838203645fc47df818612cc04780d8871313541c4436b8b0e45b2079c71106d500f6082803c80bf017c079479f813a388a391c3d91449197610280711171052e101814a890b15fc2424507a31e316a278c4f121f901a62c3806886d719741b544df8d5e141c26f471f80e225aa37fc28f16dd1bee3918c568d7f0ebc38f86810dfd1a0e56a8aa080f312e403c439187222b5c555838f13a518f66808ce71efa069c7f2461198ea141c636460f91b2345a091d19b09ca15d473a84931ac2048a068c42108a20ada03fc04102060a34258407581a201d41388fb480eb01fc76e8075202a1b5c214900281a301fc76e86d7200601d480a8fc701a23ed4214c04d0b0e1074157c24f270d034603f8edd0dae400c6c4841d0fe61ffc0688429200a013c15740d180fe3b7436b90031b121fcc3ff822f01a24014214c6bf0515034636b900300ea40542c3841910fe1fdc43187f30e92451c2e883d504a2165c9d2935b1fd207d437d86831eba253413e8d8323be18f40688e08855f01d480a86d72006161c9c3427185060aba005c41d0b06002a03ac92d00fe3b741478075250a094413887df1fd109c636b900300fe3b740188d89049e1ff47fb8fb50ede0abc9f08fc680eb01fc76e858d051e1b5c8018271050e183c7e385dd2012160c20e8d890fe61ff43ff87631696112c03a80e7180901d636b90031cd601d4026842920090726308847708fa07248ee433394ca0ccc30846bf889611445a59008801739ac0058e9488530a2c7da42718c8640541388fc70ba21b5c801858700fe3b740188639083a253a138c6d7200601fc76e841d006209c431c8283055e4ac47da42718c86405403f8edd0c720944127857f1f6a09c49909005083624d436b900284e33fa4321901500fe3b7431c911b055e400c7e3841d23a61bec7ae4169812a00e446788b517f101fe21581692236400c03f803b242e405408282c9237a51c4a4d834f200a3ed46ca8fe9082e09344fb41698076485c80a857f04ee0a0c1468ff71f8e3d742158169126e05de35f805a82d300ec8b0805d200a105c49b407f8076485c80a857f0c7209c420a8429200624d441885691b4a1e7c7e39243055e3ed42cc807f1fd2093459e8e3b0d7e215c6f6912b052a453203fc8f504e601fc0bb816913fd1e7e01d9217202a15fc31c8271082a10a48018935237a254c001879f1fd23fdc183827b00aa39ec1ad885f228e0b9a3cfc9530076485c80a857f0c7209c420a8429200624d403e832f1fee09ec73d885f228e1e7c14a837d0581254e01d9217202a15fc31c8271082a10a480185d1129f) (ReplayFast.packedGroup 6 0x864332435185de12a420e802f0b0a0fb43fc886b0cea158449e8639250e0d449154595800605f41838eff005e015415290830b0a1b7428182ef095214cc20e83ed0c8e19343f9907f0e9215442ca842120f64d6c25691f10212484a36ec30700aa0a9400186f50dba230484084a719351b7615286f5060e015400186dd213a1b6c36b8c9b0952423236ec30700aa0a9437a8003094e1b7464d47dd84f638023ced2bb004652d23cdc4ad09724d6c849478f805e24b23c3c7dd05651dae3dd82b28ea709fc2e7808b23864b147524727849e4102373c27b06b6023417346d3883a093c958415d89520572367c10b043a1f0c009894b009e0c3c3d290c68d8f0d4c26b469d85120d646798569235519c63d489df050641c230ccd890ffa180e3bf81308bf7042c60c45ef894e16bc17786d9062a290483c8f731e0209fc3b5806f13a5002610e853f062a193c004802f0cee3cc4795886b11e6173c77985650b3209c477245dda41a1c1a2ebc90b15c9175632792588b5f00cc2d745c19b8215722d7c02f006e3ae22cacadb069e0d1c363459395ba069c2afd2a9241d05de2c381768ab70b1c1d782aa8a87082c0e244859d6609fc78443c38b0a162486743af85060b221d1d0e720ba180c7c443a18356069c7cf435d8db616142a142d386c2158c4284263834e00cc085864f06b6470409b425d91e62364876415d8b12042c3278e9c82271d4c1ef40e58b1a0a3c028c5dd277900362c08050800f240407a84b28007003467c800d051a003402082290ace0a94185800302fa01c4258900720023d1403a83071fae3b6c7fa80310b020fac3f987fd228e03943b1830f0226001c7d9411384e2090c7e2829506b60234131410f852a090a006c6d700060a941858f5b00ea16040be8edb20023d14038800d050609b47d98599049e1b9c6d687f30c7244ac71082c4801b0c2c152817d00063d1476d830705de01d42c09001005a0fac03a858120023f140448ff504f23f5c1ad8da11b3a1fcc3fe87f5228e1eec0ae87630e9a097495e855f0bae175414a800d021e044c16982c70c72170496d869f0d3a33ea169cff51fae3f141ad80750fe61eec63b900d04f2451c8eb90070ffa1f8c1dd83a10746067c0d686cd1b5e4042072c7bb225636d41698fb304e23f1203cc0711809014636e84a30a6500168d582891c29000e18580750b0a0d74002803500a21b6c03c83af0bf2219c3fd83eb05de0394477800307ca05f473880d11b123b621d7c3af06ba0c2c03a82ef00a21b6c0728005006a23bc00185eb02fa1084068845125e61bd476c8fb1083a093c57243af86ba0c2c03a82ef00a21b6c0728005006a0f9400180790b0a05f47388de907d617443fe87f90ec61f8c4358671075e3efc76485bb23050ebe31c86db05de01c414191e5230a0b221b0c5850cee49146cb400586160c1c0028f4f00ea014403c82ef06c20c4c7a643638aa213944394361860e0b7c001435d86160d7400286d71ea90d7636b830b060e3f340728003000a01d402886db0b0a17ac0be8ed106ba3fe41eb859706c20b7c7de4361843a17448f58d0686bb0344228842125e6073437a8cb31f56093c4e942dfa77252fc08bc28323c903961858075060e193c07286d71f9903962b18079061601d42c280510db60c1c002864f1e9e17ec43387fb0c9a3f4c3238003006a211c1f58fd501ca4e42001c005061601d402886db00f2161418386d70006158c323864f0c9a17ec7a78fd11f9a3f4c42f8867011600d43ff87fb08720fac26c848d01cb12e40be8fcf08323b2a001c30b000a1b5c03a80510db601e42c282ef000619dc43d88770ff6218c2fd85cf1eae365c7fd4003861617ac00286d700ea014436d80030a06128c0e686f51ffe2942001c30b000a1b5c028807900ea0c1c17780031eae3f447fd803506263f040be8ed51b1210743fe82710ec63eb4003c24f1bf9000e0be830b0dae01e403a858500a21b6c2e785fb10ce1fec18380031f9a3624765400385de161436d85cf0bf6219c3fd83d9043a0c4c8b8800304e2001c2cc8ec6800f36242cc8faa800b33e408b850300fe0c2c03a80510db601e42c2830705de00140018e090626217c4338d6f1f9a451c3ff87fb1b123b2c7e888711696041457f82950896507c0728726800735ac7db8fc100063ef2002c041060e0a248d5890116d215a48fa8cf280070f54327821d0db616142e78dc705be45c442f88650b2616543ff886b0cee19c424e869f0b6216ac2d78485000600140038439257a0ebc1ae885327050c4e36d85850ba2382442f815da28e1eec327855a822f0c2c02880790bd61bd403a86db051a2da2074c041198d0146185805101d201fc7f740fb8512179c92e8cf281d30144146830b01d23b3c07d911b083a3faa07dc0e9061601d41838fcb0c9e087403c85cf07b23b3c2c2911b1fd64f94a6480691bd21fcc31c86cd0f2616b40f940e9861635e40288aff051a45a2028c17d06160144056c6d71fd501461858f5301f63eec767802d00ea0c1c7e5864f00f20bbc47780ad06c60d8404485851aee35ec20e8e9501d603a4044858507aa1744016864f043a21fc6f481a500d21fcc36981b10c32451c3c08d83234a1d5c42787870b36014418940fb86163d4c767802d00ea0c1c7e5864f00f21614177825501f6))) (q (q (ReplayFast.packedGroup 6 0x7d425384a90dc203a47c082d700e6154429881030e6a11f20fac0fb033e1614099864f000607d420a87071f020adc16bc5d10006002401781330216087403f842121921c8c863808d202507d6099800305de17ec177800302fa04cc00480fb033e07d47c082b70ba21614099864f00060024017810b043a01fc86483d9011a0b5c817852d24fe1b3c86584ad104507d62c2864f043a0f841a88707218e0adc1eb804f0b2e100c0fa844b10ea0dec884855121990d462e88707056f3e04151905681f71b5c2c280fb0ba20adc099864f00060024017810b043a0bbc14c8f81008201fc86483d9011a0b5c81786cf10fa1e448848591219a3a7c146800685af0f6404692f0856f1614099800302160bbc0f040fb8b0a04cc001810b05de03ec0f0c4a9106d03ee0018009005e04cc08582ef01d204dc3bb87bb05660d6436b8f81000a415a074c0030616129c25086d70dc20a647c09057219646ac66782a3051215a42b58380801305f407d804900123c74794800305de17ec099400982fa0c2c001813301f6078400480e905de0124799810b1df60c1c15b835b04f6161c01b87a9106e3b14a1e865b0b290ade07482ef034e3b1477d835b021601241a8827b00820a3416b40e980920bbc2c286db01d200dc254892c81d31b6c327810b1de625541ad88d927861e1c7958eb9033e03a2004c1e101f601240018133021605f4152830706160bbc15b86f506a2161436d83610a7e0024797836f839a17ba1b0c19f05463b021a8cf331e8e161c44542b783c203ec02480030266042c0be830b05de0d44799858706c23b140d38837287a1d747a0827f01163a943b287ff056e4e8a1b0c17d1a3e078407d8049060e00148d58289199e0a8c2b3856900fa4c34917893f17f21304111435183c203ec024813302fa000c18582ef0c9e161436d836110ea19dc254943d05321d741b78351000a46ac1448ccf05c215a41c0d22f11690dbe79587531d710d860f080fb009204cc0be800305de1eec40e82b306b200141b08eb91bb60dbc79643618db6193c254865906c214fc43b838710c6371c75e93b90eba136484d8ebe83c303ec024813302fa0a940018f491e4e3cc41c08ef903c220ec3bd8b3e87030a940be8f49000603ec0248f31095204cc3278f2705de0d6c13182b31d861f043dd80410efa21d441d8659033e0e7c46c8cc71e7d03ee099817d054a000c20a80fb1e923c9c1c08ef906b60acc3e087fb06761b5c7984381854a05f407d8f27082a000c183830b03c21b5c4a941e1833e069c1518ec281f71b5c0be80fb1e5204cc20a80030e0e3c7207dc415026605f400182ef090a078432785850db6044c07d86d71d72069c13f84730dd2129c7798f2f06df1d743a98f2a81f70bbc001841503c204cc32786db022605f407d819f0dae0d42089c0370952044a1a8c2a31de6255446c80e91e5503ee0f086db090a1054099817d00060bbc4a48cf90532002407d8ef312aa07061ad878681f7010418391ab0512333c00282a30ad224041b981c1221a48bc386838080131b6c2c2813302fa0a94001830705de3cbc25388f31de603ec00441e1890a10540018133021605f4183830b05de163c2998cf9082a3ccc2c381e1033e0a8c77d92df0fe61fdc8a388631c220d4216bc90106de2cda151c041051219ba0f0cf330b0e010468f841502160bbc58e84a51e8e4b7c3f987bb05ae191c1d2827704f6240477d8d43000e0a8c0f080d8874b105496f87fd0fc60bbc2ca83a5297e1b3424684c70a4d16561468b368b1f3b140d3827f0dae3ccc0bb8efb0b0e21640d28f4701161d747a04485882a000c099810b02fa0c1c18582ef0c3e122c242858f1d8a00cc0d381370ef61fe46cb86d71e65163e0be80030266042c177853305ae1f0c3fe85951df646ac2c78dd91e65165608582d70f821df413d85d11b0a04d2299c13302fa0d641ad80051df51216185817d091604cc00182ef0b0a1b6c239848489171b5ca1e44858db616140be83070c3e1054099800305de23cc33b887510f61eec3fd82b306760d6424584851d71122e0be800519f23bca242c73d1d6111ce01981a706290d460748f4082670c1c0be82a500060bbc36e83511e121b5c84780550b0212a444b87f3103a1ff43bf87f910d611cc84c8749083a00bc2a8879b242604248f8864702261b34099853088e700bc086848b22aa45fca1d43518dae0c1c02a835102fa0a9400182ef08e63c0424281031e02015436d8ccf1dda09ec31b448589521b6c24282d31d6511ce36e8003005e14cc2a88071060e01541a886db0b0a000c17784732116376c6fa8f730a8f067c1468e8888e70d4436e830700aa0a94001847300e614a432283cd09ca11f423c8737058d11ce14c819f08e601041469195038215ac3ef44738db616147b9827f08e61d4c82582df211114ce36e80710aa20d441838055000612a401782ef083a16141f687f50e9a1b6c29985610fee218c3f98749248e1a7c324864b0ac61b742a385bb0be5151e28185c50c7218ec23e84790842112c9d28dfb1bee213c41e854715ed0d4636e830700aa05f41528003065e420c77f86d720f210742ca855106a219842cc85970b62407c83d87a508420d1498346618cc241e4254841d005e420c2c283ed0fe60f540fa904905be09c483e901f0b9e) (ReplayFast.packedGroup 6 0x4bd406b824f17f222d474f903c81d31b6c2c284a703560c52046ccf9001900460068cf9001a01040558133054a000c7298011011a021c07482b30f821df441d819f1b9103a609980ab0c9e01cc004800305de1074089838b129102360558003095201cc004802f0266042c10e82a505de0234074804d01f61eec4a582b3061e0d6c34e90690f4a406a07dc4a9005e4cca074c3d5021608743a387510eee21d43df815c811b0f54027841921a500461528e53001a04cc055864f043a000c18581a305661f043df80e91c0e1ef4008808d012a03ec6b890e70b9a165c1eb8564811b000c004802f0266042c10e82a521da0f643aa804d009e41044a890e680230c2c15287bd0156000c703813303460acc3e088070012004404381e1037a02348738597274a22c42e68431233643b2046c2a5060e03ec25c90ed111e02341b9813683c3010405081e081d3000c0558133001a068c15987bb054a394c039800905de03a20f0d131018d068e0398133054a0d641ad8137800a4192074c0410142193c017810b0eee21d409b8677033e0e7c151906504ba44c4935400d826602ac327807300060024017810b043a0a9417786d71ca603a400681a703460a2c131813720ca1ddc3a481e121ce0f5c0278597274a227c3c9844b086217f4876428b854a03a417780030266002403980ab0dae394c0d1800d02160c2c3de82b721ce12e414542b785de394c00681a31c0e1ef415b802f021608741eb88eb095a0a2a15bce1b01161d74876428b8f7a381c2a8828b21ce069c01782ef111e01c4564813122961ddc23c87491c8d0a2e25c84210d8d07860018073034e02ac004802f0266042c10e82a505de098c2ea813720ca0c3c3bd93710f4a43b482083d9011601343a841a3801a069c08581e0801b193c017810b1f2212a420e800d163a0fb408981a30fe61b543c5876a81d301cc05586db054a1b5c72981330c9e0024001830b05de03a414581131eda2e2415b88f306b63e2c2538add0f0e0d8c7c74113883a044a15bcf6d17122362145c6db005e042c0d3827f1bb611cc374853f094e4184831828b0ea6417a145c64f043a139407d83a3051612b495d848d004615d4223428b8b2e0f5c475935b010e200452c844681f712e43ce40e9854a1b5c72980e905de000c055807304fe1b6c09981a70f0e0d6429f864f001200bc085821d060e0a0c16f82711ac60a5407d804d0b32093c69e88c70f2e0b44425808728a503ee3a9903a81d301cc05582a50dae394c099864f00060024017810b043a0c2c17780e9094e12a456e8f8f0eba3e2c1ec85cf01f61e443bf81310156000c36b82ef061604cc0048073054a394c07484a9094e3e3c56e875d1f160f642e780fb11620e1c17780ab054a1b5c72980730db604cc32780030616002407484a9094e3e3c56e875d1f16173c10e83d901f645c20bbc071075d03ee2cb85991f1225447b240e98db61e3a055c2a5015603a436b90f9000601cc7d081a7001200bc099810b05de1862074c28d01560a9408180e90a8e1b5c0208003001204cc08582ef0186023c87c8ea72326394c2b5841d163a127c2529105116a441a074c10301560a940208ea7018202440478932815703a403f830701d20b7c36b807100e6000c004802f0266042c0be82a506160bbc0fa8e5301f61544068822302ee35747c98f6f1f2a0f541ad85d10b2e36ac05586471f3613949c88bf50a52149c25d8023033e1b3433e844b0d9105de068855103ea00bc08581a7051605dc41b887f1bca41ac24f87f30b2e41bc3a4935909ca12b473a86010a510a2e10e906721d20d6c2e8808923be0f5c02792e683eb09ec13f8f6e81d301c40398003001200bc09982a5061603a407d8041051a030c062809109b503a603880e900820a3492a816d096503a62a88503054a1b5c729807300060024017813303ea3e4c7cb841d1b1203a43f98f6f225609c47b4804d049e25643698d3d1a1a2bba0fac2a50dae394c0398003001200bc09981a704fe1ea40fa828320ce41b420e849483eb0cbc5b187b7069e2d1207dc6f50742073407d86df14a103ee7cf827f0ce103a6a6487a30dcd01ce03986d721a20f540018009005e04cc085821d1b121fcc0748f8700820a3407d90d5009e1d1c043918081f701cc00486d702fa06dc07d9037049e108456c40fb80e6002436b90d11b121fcc3dd813305de1e9418782d512a2436a074c0730dae43440048d89054a437c3f9817d036e161c1ea8003005e04cc085821d060e0bbc19785e521ba1544074804d009e40dc86a87a508420d1488540e99b361d1c82d808b05be435a039c07305de000c0be8133001203a436b82a501f617ec327810b043a0c1c18583c3005e0bbc0fa90c907b2173c04592f10c0640bc40887912746165c225828b218d07d61e180a1005e07d4863842101a21bd41b790cc83eb0f5c027859705be504c82b407383ea1b5c17780030266002407482a5078603ec2fd81a9219a067c14c80a1005e0c1c185892d0b2601cc2a887010e0a14c4294914b00e252fc27284792192198c225913503c607c4071827712624d9a0fac6cd0dae0bbc001813301d217ec0d493a9219903ee36b8133054a03ea074c2a501d23e1467c82a501d204cc07dc00302fa177486740e98dae03ec0cf85850266193c15280030616)) (q (ReplayFast.packedGroup 6 0xb2e00590fc858f002c89b42b780164afa159c00b0bc10abe00592a6854b002c6ea429980164392145c00b174d0a260058aae84c7002c8524261801637fa12ec00b2071082600588b680c7002c031415b8016056a021c00b008507e6005893a83ef002c49c41f5801624ca0f8c00b125d0796005892a83c3002c49441d58016249a0e7c00b0cad016600580588383002c44941b180161c720d5c00b03f1069e4b28a4f14864d7452541a380163bd20c2c2cb0256039a0aed48d0006467a069cdd10d220d340388b53059102ee9e587f11b46277c06980ba827343cca254137826a01541818fcd083a3b2a09ac2f705f201d2099c00b027605040dd84b48263134c293411783f607f43d3411384264502088c6ed0d7a13ea086c0350019042e00584211c4e114407f837b0222375425f8555115d03fe2288b7481f70c0c36d82d281eb09fc8e140eb8006102411540e780060c32059c00324e502b6056800980123b3c038891f00123b3c01d807101ce105420b80b281cf3ea40048ecf02fa10ac7ed824d15b1035e2c383ea8013107403c8ff50b0e00247a9887f0fee218c3fe876f0fe61ffc3a480d7006235dc6bd80e71fde173c04593a327660dac6e38439034a033c30d80eb0e42143c0c286af03621e04409882d0eae213c684922d095e4d6a073c0791fea161c0048f5310fe1fcc3a49147085a039c7d482711f76360c14a813922924e947f640e9806201da073c04d00f23fd42c382ae801301e47fa94c901ae01e47fa85870fea1d34146808d00ea3f6c00482511fda108453e40d780f23fd42c3827701ae09c47dd8957043602348e780751fb60bbc350825101ce1fd43a685590b8e17c42b082cc81cf01e4a648ff481af3ea406b80d980621b4a06bc0791fea161c31c887f0fe644ac026827700e21db416240c799622d8a059d4711fd902be03891dc815707d483982791f4102a697f8b5c811b000c8e7400b811a0124005408d884e002a039c6810d4500be2c192e48023190c9c4400b80160a3c92a400ba4aa002c38b87090e221bbc20283b5076e0ee414682831a7e34d46ac8d5d1a5e1b6c1ad85fe80170a0c05082990b061c2438886ef080a0ed41db83b30016004471e817d26a638741268ab9155a050c0f24011807600d413b83b9076600446e68de50db6041416386390bf2219c3fd83eb082a105ca388dd6802304142e884050b3200d41ea8219076a0edc1dc83b3058e18e42fb832300d2217c3238415082e451c0429471005d002e14c80350b0609dc1ea84050432002c008807319ea347c67f85990ba218dc6f4917119da305c323864d269e343a039c035080a08bc38d81f707661b4c31c855a8023160c38487110dde09dc20283b50766346471e8ddf083a093c0448aad033e0692005c27701ce0044202824f001500ce038855a805f0bb47178d071bf1004601a8cf51a3233fc2c392c6801b174403440098d4209449ca400780064742002c17500120014003828d29a9001e0048005031e001c99a81750006473c113831d128238b420486b2800b001c83290cf000600348e78f9104f20012006c277226200160039065219e0cbc001817500120044006908f233200bc1af90f921e21934800810d0f7a067c10d80890066373c00287770ef244ac40e8769091202a4065817d1e6201b4075808d104e2a6a017c7bd17450036008800720ca433c001835b005e433c003906506b600240cf8175001a4002017d1cf162a09e47c8400d821609dc8988089006604c43bb91470f764ba4130400982ea40040039065219e000c0068009002200bc847835b13ea069c898402f801200440ba900100064664878810d0f7a00bc09a8777225605f4798808d268900460ba8010801b473c7c880b3126d002687c800727960d640ba9001219e000c2c0830300120034847802f00e61a6c0be8f310d1643c408687150c9a04d487a87770efa44ac43d86770d9a02341ab80ab1552134429540aba19e0ad415d890d0e4e4cba046c30f063202ba039cbcd03aa0d340e7402f82ea4004001802b006644c4112400da78e00bc0be8f308013196c3de4007a3aa0024798800721da000c48990cf01660044141811704e24104127800d137a07344a08d13267500465d790ce801b433c0019139175e29d2003c00312263e4404590cf000e0024798828304e244e4113822525ba4104059857d0ad2005c5d78295049e09cc4de912d249e250431c8209075d00260018910800f000c48884151b1e001c8ea9000800f3cc400190cf12263e440d3812b005a0a0c1388227044a41042b38015175e086402684110972001687887bd07b6043444f4003826602ac0398003001200bc177800d0022161436d80050a8e0c52002c00d051a00140cf8e890019001600280030156128404682ef001204cc327807300221b6c0898299005e03a4006804101ae41848318007051a240406280c7011e464c2b580f501fe0362003c00d051a001404680030156128417780090266193c03980110db6044c8308299001a010407d81f1000d03ee006808d05de000c00480ab0266193c03980110db6044c14c8041116a15ac11440d78db609ec0e04005800602ac250808d05de0024099864f00e6004436d811305320034183830b0546333c0028289235601f4104818f261a0b8426e856703e6) (ReplayFast.packedGroup 6 0x154c615404f8002002403c8d5b1a821b6c29b85350b9e529440687ff1002217c0278c9319361fc464a404f801201e46ad8001093a35442a88d4123860f5c13d84b91a62352c13883b91a5500260048535009e3252082c1052935013e29c84c91921004e29a8c94801300040278585002614ec14c82a5041a00241768e55094236041ed8e4f226a09fc71543db8aa20dec22a8e5d05150bb62a8853b07ae0fd425c8e4f1c924e8c89a880d04fa20046e983b904e236ca004c013054a08342a88001009e161429d8035294e12a41eb83db07fe0fd41768d8d226a09fc00443ff8aa239bc6c9853518de10640b98d1087b714ec06884b91d0244d413f8e3487af14e429a8c9e877314ec29c840685db004c106811f0aa20dec29b853505da051446a828b09d23292176c55106f6047c0998045028d083614c820d0002013c2c280131cb200f401a94a71d260f4c20e803526da0fac74287f306b21d241da8e72854b0834000804f0db638e42a880010cce14e429a8c9f099e32b214cc0130091083600084a30932129c1068e552286364a106c04f00021b64009820d009201e429c85351c92360425c93db193e1fc4651420d8db214dc29a80491b020ee428e88330e920bb40dfc53b2749013e0098079009e012472f404f800216240098079009e39dc0df8e9909720d64745820d054a128c6d091f71d424f6c2b884e902de0a621acc4b908a2103447e84490aae010a0dfc079009e39dc0008589093a08342438e8b104203443fc88471d41013e01a80010b12004c03c85370a6a105c028936d103e128c7458e991d4215442728c7e802701e40098427037e397a009c427037e004c2158d02802700b4000858507b6105429d8539084239241eb83ff0b2e23c402788091c1a1eac14180031c56374c683821b0ba202249cf8df30806004c1ac864702120baa1edc41500f2000429c81bf084e10842158e5f1c92394c68183ff11e2202470687ab00060f6c1278db304e2243485f8dd287b714e44788e0d227236040018e2b04fe0c0c53a41bf88420f6c20a80010b124db401a807908023a2c73b80510952128c6d08ea1023e13942a892bb1cea149c29484bd037d10062c4936d006a035c3f987f90e9220e41ff8e6907ea4e9c73943f58a6e14d4272855119490f6e20a8001006a207c03c8e9901ae1fcc3a483db084239ba1edc41507fd0f660e782f7240612ec27381b085db05cc6814209823e4d3c25c82ed0ae215d42b5840b091e115c54982090aaa135a1e9c1731a290f0e0828ce8877306b471543b780e22682176c613269d0a96254820da946202c6e541c9884212e407f4051882e0f7c8ba83fe807b128c2548d9880030004754803d00a2357c063c643041901461db853b00023aa401e8051054a3a3c0638e7d0c86348429a841918de319c233828f03910a9601e80011d520a949458e64854b014469094a30ffe1fcc6c440c79992114404c809d054a0dea028c00127a23aa201ec0011d52163429a828f0c86482c0288d5f007a117c2318cbd05da4a0c06342ed8a6e14d4652403d8a7614dc64480011d5200f428f86fe807b14ec29a8c8a800300f400082ed1d1e0fd4732807f1abe00d406b87f70b0e4dc46f3827d0162390a1b5c05d08460fa2176c03d05da39942c3936d294a357c40787f725be037c03a42ed822a000211cc239294900f620a82ed1a42107401e42ed882a0f4c0004239a2660daa000ce7d0002105420b803d8092399200fc03501ad00061dc8d21007a370c000824d02fa3892000c3ff0e92215c01e8dc30b3a15fc1e1801f0432000440487590f5620041eb8539047217242e28295061e18e4236828d0506390c6af8de71a0e17449cf805510960d6432382ec87870ee46168d20807b0ee462c8d2080030ee469083ff0e921fcc000804b007a035c73243b98a7614e402784011006203c1dc8d5f294a01fc74743b98a7614e402784010e921fcc01680d7076f1b5c73243b58a7614e4027841908010d9e92682ad1a650cce3d9859a85ab247416342918dd60d9c0a7420d82060a44199415f8aa2057c1068cf90399083603884d1040e08340af84c90aaa0b542698161076731a457483af8b7e326216bc895175a2e8c1bf8bd285ab079416a845b08ee18bc16b420d82be083216bc7192522123a0afc4d10992134c1038071028605cc0ba8141008e0ebc0f58191119207941d9927f004249fc3b98191031e06ec24d855501fe11dc22b82d702be19a437d838d21ba436c868849703dd0ece0ba83af0ee601c40c784d1008e05cc0a184c909a6126c33493c90df62cea1d7c071099204ec0a0828b28e62354268804702ea05cc0a184d3093611dc2bb866904464f221d2c20128f106f601c81bd00b10e8e6338c3718ea266c5a880cf0e4a0e54947401ba726006c8fe43a180c6098a152c55705490d960c18364824745a404780910511002e00581228717002c57d43878016182a090c00b024105a600581688703002c37840978016025a0c6c00b03190c6e005831a86df002c33c436980160da21b1c00b184d0d860058eea86bf002c6114351801612ca1a2c00b08d10c8e0058c32862b002c34c430b80162bb2183c00b26290bde005899885c3002c27842df80162cb216bc00b1f050b56005931285a7002c5fc42d180161c3a166c00b272d)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe44358fdb053206641778075061a470c1ae85cf14e609247414299882a3f7496c8fe701ae1fcc89587f70b0e016c7668f5101623ee41388fa700421e0c14a846c80b709dc147828d05063f9c7ed8f511f72161c02d4249a3da3f820d3c1a714560bb452582990f6d069e15b807d05da271c124869b0b7e28dc15281a684a708c499187cf0f42094a152c249138e16dc2d885bf056e0ad44f8807d05da292c4b28299054a291c33f88bb00da093c1b88a0f02a24c8c19987d10f96189c310882b11020ca4343876719c10bb615b89c7049211ac2df8a3685330a6415bc2490d364a7c4e34299853228ac197865485330a6412442a5856e28ac15282490992292c15b927514550ade30484cd146e092426482b71495069e23081a684930bb41808a4d00e225944e383071456092450783371149092652782ed060e28ac4e3815706620cf44fd83a904910cc61808a4d05da0c1c5158071114a2592183cdd1149d0c065278dd105da28ac15f82ed145649e4527830113be0e544618a5086030c0451b8a2b00fa259417682b1138e27c4037814886030c042308a42860301f44b282ed1456293c4e3830109aa28da180c73100de33da176ca4f09a6292a15bc2b70b72293215bc203056a271c40a89f0854b0eec2678a4f09920ce419f8a4b141e27ec34b91fd0493092493c42998686271a149c26505910a1654f842f154d09d6380837284733144491422d80060662091c28d0246473a106c6a50e760adc27b845503e9048e14683530b9633e403e88f90e76013c091802083bb1b6c2e0949c83ab08f41a441cf8e560e920e4c62908dd070e2df855c837f081ca1841bda0ce41842508fbc83630f74056416988ae102a085ca7f16ce2d1413a8b628003000435f4109800221b2080c001267903de00081dc81a3000442a40c58002213a060c48f045a123202ecb1b00ba034c3068a7b066229da031c063048d017653a8b1716360cdc0698b1280a3273c45f404f98a20aba01fc03f190a28ec28b8c7a807f28b451c8c7c807b01c413b84b0807301c445c40378c8a06c2005c15f2321002628181cc80031b5c0048001001600dc01c8d471cb2129c06f8d80807300dc00580090002128c01e80df1aa900de0058039006e00c402780df001600e401b80310002014406280c10ffe207402e8487009e01e4000853b0a6e034401f8e99039212e4745843b086615cc6f085cd24fa0a1467940d180f23a8474981cf03923a12062c039006e00c400085890fe60fba02ec079000239cc01f8e7680a301e40008d99007e368201cc0c50016002403c80010a6e14d46a38e5f1cb21b64a508e4f012a00e4419851b033e4faa01cc0010e9201e472f800b1cb2528472786d9006e14ec29b8535037e39242288cb9196e1fc465d4037818a002c0048079000214dc29a80371a8e397c72c8d030db200e4a508e4f012a2b444678e49033e146c41987490772247c6d94039806e340c0058e590002129c0b98d80806f002c000803709460f4c01e403781a2002c01c8d15006e037c6cc403780f2002c7508001006e073c742809515a20144739403981a201e400080f7006e00fc68d8039000200dc01f807900a239dc02e816b02fa05e40ea8e1f00520c040848c1881ef034406280790002037c6d08cef085605f4928949b1aea146441988351aca1a841268d930ffe1d348f094a51b0e0d646c640d180021624062800b001201e46ad8d5519d2128c28c9251009e20cc41c80370e921fe41f38415293634ac1dc8424818b03140818009078503160058009018a002400080d101ee128c0818d5481ef00c4000804f039e040407b803f1d0a042c7398419076a45d41ef403f8b1200fa068c00900f2040c6ad40c58206351a060c419076a45d419d404f8002162400480791ab6355401fc4c524a1002e03c800b1cbe013c0008551007e38ac36d8103018a030413d8ccf1ba50316146804e818314dc29a8b730a462de201fc04f0082002c0278551000201e472f85850a621b3403880c5018209dc04780950126393c6e9913d08761ffc42f85f50c720a4c331400b809e002c009c03f03860e02005c04f0016004c0b480d1037a33bc20c8d86837b0a642a88079000212a410681bd0832346ca538d10837b034403c80010a6e39dc152909b103a21d46f18e3082d3013c0098299001615440008169037a342c6c68419095239a411c94a71d0108e629c8535097233020dec2990a7214d4a5281cf294e327c40684a9100233bc6c983b5296d05a6009800b00f2107468d40138016105401c80fd02d605e40de83068017154403c80010a6a002c01c80fd1bd610ac31c816902d631ec1a884a904ee368411c8d8c8017154400085350532207c00582a5084231ba005c0010532207c2a8801305da002c6c942ed89520cec10683d70fe5004e00085510b120bb4254801287af1d241da8d1085db33bc6c6843507690a962a880790002361c7378e77095208340e78e68853300c401b8cee82d303f4467816902be11541bd404f8012351c0278d25001201e46ad8037000212a40e78d4f0aa20834a538d50841b14dc29a84e51985073e90094a4809f00240278d510002127424388210ff2002444b817319d1013e00481cf009e353a0e7c0091a8214dc29a84e50eba47b496b84531a62196c69b81cf06b6) (ReplayFast.packedGroup 6 0x9e41ad8e911eb5095e82682791ee903664f793cf111a124c06c413b844e15a496e913906a2446c09d813304b62bcc5c9866b279e2e2c56d8ac3026e095c824425ba27204cc96e83510372335c1818fd6836f0064113856b05d24b7488d80150482096c09d82ff111a124c0db8af30d6a2db20dbc66b16aa16fc540413b80aa04d409d90d121be06dc82d91d31e51096e5e68a750b7e2c6212cc2bb018508de15d80c302ea109c03c817d082a0ad415d8741069e0d2c31c864108c2089c112924d0afa15a42b58017003200ac266842123e2111452a872305da08dc574848b12be3eba11bc2250056089c2be92dd249a1ad40dc8b8b0156335c002892507da09e412d82590fe63dd47b382371eb50bb653f86b516b900de038847d117200da172c0ab17750b8e20e8bd083f3057c0d340d9953a2a3c5528257287a3ebc06c81bc83bb07740fc42db84ca0af20d9c515036509b65748343193108ee3ec80f083bb0b94198835e8397102c20685712951051e2668490823b0474021814681d7000c0758015183506ee128824f062d040e08182f2828747448de890d004102de02180b682830d1c16d41278842116423b41258f6e32b203fc127024a37440a0834b00860f3403f8543099a0c8a0a0c28f024e0d3c15d807102be010c0cc81cd0a860c740c88663279a149a09dc135026606647c34133826a0bec0564127824a010c6294125857600c2063c2b108f9010e0ba81431a5a010c37a93d70375010e57c807102be010c09989050375010e021817502e6050c69680df024a174c8e8815f040e072c0c880c7233e1c0c949836711fe19a487b9047220e10a47a340c78282050c115856b01be081c57c81cb018e010c0ba82831a5a04948e8819f201e049c46282d6808705d40b98141028608ac2b581250ba6474409d8dd12476021c26a804303da06ec3d7825103ba09241d6823b036d07766e881bb027605040a1822b0ad6021c8e881250ba648ec02181ed02e605d426784d50ace2e7c10781d9006106ee0ba81730282050c115856723a2081c03881bb0f720d1432f404389aa04ec0a08143045615ac0438af91ba205d40b982830ace34b406f91d1024a081c0cf812705ae2e7c46281a1037604cc0218332824f0db47bc90ad21462424828412582ea0494093415580e211e2092caf9031e04ec0a08143040e036ca13889d131a1b0c092412795f2063c09d81410286081c1158283114e159c0aa8127068a461a0edc33b065503a617c83128063057c292400d801a1cd436680032236008413682ef018618e46a9914b111a00c435c80e904a22bcc35086511e3e3dbc055841d0ba215e2074ceb91d863b1475886a10ba209ec0ee8c310952480c756400d801a000c15a82fc8063138475b825115e50036061911b00060b04010862f04da0bbc31c800d0d4200c475c8ec31d6e3ac436d85d104f607745bd8c3109521cec34782f71d5900c63508e53004218e41288af30e763144491804f0f4a3aec2ac885d10b61d8443180311f223db47c082e30fb900c602580e8801b18e47c98ec51f423e1c7b780ab083a00c400640c380fa0104061808f1d5e23e447b8199000648c48c982c10d66159c49081db048d006e00d91fc814302841764103820619ca159c2b309ed05a62cf816883bf07ac0ef433180fa0cc2058c27b01610da60f5836e86470644191430b8776141a0d1c30b0345077e0ef8368864b0b6419241d9a6d649fc01041b391da4c040ec81b3107d006e34a801a86b3190c90c435180064f6209cc139201d0d260d48052867748743499400867318bc315862d18164fda199c40f0996104a198c62f0c5a4a420d6c1ad034d0c1e062883c860301e460841b9a5ba49340cc93d903710bfe2808e7885fb01c41be42ed8256140c0d488d0856f000c8de42a580e21dcc32a847c853320945e6424995422b2c5588799157d07860ab8e3e838719742b68a2e824f1c0c385871326220782081c2ff05fa01d207ecb510b7e2d9a06bcd4d23f5031e093937e81270f343a24087899e47c2029c0531cf5016e02d86d71fb9016e02d8fe727a23b34063808701263f846c487f30ffe0a1c7dc8b4b00e2112c124409380b603947f3408780b6190c7f3405b8b0e016c7a880fd1d9a4b6420e80d70fee218c0e180950126021c7f08fb90c7245b413d8fda810f03f496c8ecd083a035c3f987ff018e016c7a88087012a024c7f09053086e112c08182498aa211e20e1c05b12363d4207ec05b1ea203f4215828d1205016e7ed827f006a0f9406381c31d9a0bb406b805b0ff21fdc8de886b10c601d418682ef0db60d746e3824914e5070e7ed827f0bd60f94035829904fe00d42c382ed1b12016c3fb8a7d0162093c15240c7818e18f40e681a6818f031c9058cf91fba10ac76684151fce0adc06b87fd0ec60a3403f8fe10b9e070c2108d8b1fbd0ade21592d8818f031c67c8fdd1fce161c1768e8328c233e47ee82ed1fce01fc7f085cf1fca01d436c88190c720adc0cc42ed883a105c766836b1fbd0ade1778fe71fca01d436c8cf91d060a3403f8fe10b9e070c7ee858707ce1fe4435855d0d361bd42eb41c399f23f747f28587239e0bbc03a8e830db2070c40c85bd0b7649b20e1c86710ca1fec43581c307cd0a967d382711f710a6620a8fdd25b23f9c06b87f710c6)) (q (ReplayFast.packedGroup 6 0x1a62e88f1d0b0600d473d806910be105405183e10ffe3c849da92f2838f15fc2de863b003e0bb42cd81c6859b190c02b80b7059a11ac49a42cd8c864e0439a888d0dea015c010932128ca0b64073920305990b6609482cd8aa24b4a02bc0570c861cd437a80c30aa24f145a640578856015a165c6430019030e11693e900b202dc061427b829e09ce12583e083fb00141ab41f785c6421c20d8f0083db190c31c8e531ce205946c78d7f1d7646cc2d78348829f053c0e4c0050ca9053e61b81f703da0cbc038834d068e053c1398963134626140fe838f099226744cf866b039109ce0a781ed069a09cc26481df0e5631ca139c14f03da0d1c1a68c7318ea2ee4264933f18d5053e0a78c6e83ef053c0af8c6e83db07dc34d872b029e01c44cd8c6f08ca13240f641f783ee2d4c63941f780e21a444cd8c730d221a5c0fb846509ad07c60ab81f083ef1a44395869700e207b61dd84f506f6077c0bc414f8f6e07b41dd832f09ea1a440a741ed83da055c3db832f03e301640e041ed83da15141dd84f5007e10ba0f6c1ed024631d48c58545077607dc5ab81f1067a48ec4fc82d907e649e20fbc32f0086016446d41f187762d5c19b8a0c83db048c2a2842f0a0607b4308842e83db063401f41df82be31a41dd84f518d608041e487ed0fca190c3f892191736304c44c8c6c839319fc1e2417998ea31cc4cd8c6b17b631a20b5c643229505860ba80ac81d309ec07440c785065232051c4151fc60f82043c12d01f9021625480fc80fb32bc99289ac80b310ac01dc0570576041401d91d124e615ac02c817302c2150403e808502c22ae41748103179a2a8c2df8a4880b301f4042817302d6058439d80a30b96021c52a8103154634740f686a88077012402b822102e60c3401d817900fa01641e88085051a0a0c08282cb242a411406385a90c8a190416681c8818f01f4042817302f21c0c38981f1249e4f2c0fb81730a5e251c063405782e605e4082803b00fa46f48b0805900ae077c32a827283bf01f40ef86550d65077e0ef80e684e70fa441891bd003a015c2b48d4504e61aca165c1050a82058626481730e7e4b8c235807d01fa0584320808505950bde5a28b67252e2d8a142c97f16a201bc53f41dd86aa1dca0dfd27f0822168c8c340d78086035a0c6c043261d059679b841d26a104be0af8043037d014e0b282bb02fa0cbc4a3850300a61ad41424053837a0be47d782bb02fa50f403c86391ca61ad4097859900a6170c39d8857225636d4187818d033205ec1c8924f03b906f617e82f882cb0be415d816505fa0bec5e6812f857605f434d805300f209dc4a38e530b7e1ad40b28199050615443229197033e0bdc19792ed128d014e002832f128e140c02985510509014e579800506ae0c3c0be943d04ee01e431c866b00ea04b409782ff00aa0c647d7819905062b747298795083a1ef402981bc85ff04d490742fb869a0bea17ec1351d56094a17dc2b1249905961588c790e7605ec0b242f785ee2b7217cc55f01590bde1298eab034a04cc09a808920b50bce38184bb0595021e042808685db00d467242e58c7e278a16fc2d7249e2f72162c441088615a45d442b584b62b7a149c66b01f9095e13f82568523007c43f8eb484db3c749238f2884b716e42de8af284b3172c34782f681f712a407d416382c6241a129c961026a01541818fcc846f13cc29541f9840207f44b4419d851604f40ce41cb8522354a0e0c04323f506e602188da836f12e40e540938d4e024a0b2c3190c0d05664ad89790a2a25ea0a4d25b108618541018251238d00960ac8149004a2e720acc14923c61bd20a4c6430dea126c1bd85030246230c197814905761b5c82286bb02fa081c267804302ca0d3444782df0b42031c35a94488293081c39986432736126c1bd88c30292190409181590b4e0da454841598ade0fec22c8025008611d435941498292009416041498e66190c24d938127360704103837b0c82052406985a1233a0b7a0a4c0e30c6a056426081aa82770a4c6b940fd95d203f463481b700fa2694037813b065e05246218773192a031c15a8b8b089a18544218771234a080c06687e11932034c5f78231264a1be42cd41b781fa06dc292413b8292310c09d800506aa4a1a09dc0fd00e20524621858b15d203f46348071134a01bc0a48c43018e0ad43b98b8b192a033410187e11932133c069813a836700143b9414982922ba407e8c69018e01c44d2806f16ba06cc64c872b24ea38140fc8c948367052426987b7192905260638ae904da0cdc0698bee818f06cc62180fd00e226940db8c95018e2ba407e8c6900de05245c541b781fa31a457484d3075d06ce07e8c6915d20aec2de8c96827732441298bee81fb03f426a8c9881fb1a6c94380fd188606cc15d82b5027506ce2688c950d3603f46218071134a326c94382bb046e2d740d99231034d04ee6ca8071058a08dc0a140fd89aa03f4235928681fb325426a8c9900e22694100826d1b221fb4422928881b307ac95c4005869e0aec112817d000902ae07e8a7e800b0ad41a580150482006411b82bb0e820d3c1aa863904b2089c1a8913925ba15ac17481b702760014015c2e501563e1a002cbcd0032089c2b582e90ad24b7489c835122360054120802b01b206e466b800504ae096c2df892484b7) (ReplayFast.packedGroup 6 0x42c4035877317d901ae269813d008e05cc264806b091e0b748fb849121621b0426493ff0a3e01640bc81a10aaa05a418a406b808e0d4202ccacd00d630dc02c84d30b7e3132035c4d100b3016409180ed189a312402c80d708c231043d3872919ee03f40988acd040619fc16a834700d6313c1288ddc85ab312402c80d708c231043d380ed189a1ca467b8acd05aa210412787cd17be512c991413181da403c5d58c49189a01643d3820301fa19ac1744123899a3112076c4d500b1035e02c84d5189a312c2dd8acc80b3149461b87a7062600946278c49040601640d3930110861854566806f01da03c406682e717090166189812306f61cec0128207008600dc36b81f100b2035c01092090262168427583a0862730dc62685bf15990b9e3d380a705622d1216ac7a71892080c90f854f0a92312c627850305aa1af452b4187809a02c62e88089005a01dc35b875b0ebe451c3c980b1030e0b9a17cc617291d0bce04c838a80d7312439486d70f4e4a2467b883d00d6469401082f3045e49945c282b100ad0bce34d87a717561344807866b1892080c174c4cd1cce31120d4ce711d7615440d381a902c901ce90d807282d70c4c5b1402589aa1ccc269802502d506c64c889c903610b7e215800e8297052c92f4143828611b216ec71305e50b56321917885a7010c9d541e980f21a120f2c6e50041013e39d804e82d701e45a6411585ba0c9a07dc73b065903ce13f80fa80a7010c4a24031882a00c401bc1c30a06010c002815f040e00dc05e8353004a1b5c09193ab063a06440be84cf03ca190419782610d96089c02980f3178100de001803681e70cbc02982f9159e0b7c06cc06f001900de002926f01b2057c1bd803703861164169403782fa010c0f4831d01b2070c2818005065e081c08a80370ad60b540e3813705d100de0b581c30a06057c06c8043022a0c740e381fd1cda07a4002832f040e0ba409b80f3006d0ba60af818a82d7081c021831d03d215d416a80d9022a057c0e18503000a0cbc0e3818b026f04dc129841d001903660af837b0c5a070c02180c327560c7406c845d0bc605ac9d741c38086030c0e640a185d2197405081c286af3a0c8fb88c480a30144370423f847e22f21a8c8c501f90d360d38b67014e05821a4c2a91179028610080a084c70d8413141c7829e07f2038c071038d05e6038817880fb01c403e428580e20a120fcc07103f104ee038813a82b301c40ac402580e20092093c071024d070e03881c2867701c41d1433380e2500a198c0711c810cae03886b2864701c4331431780e23a1a189c07119610c3e03893c885ff01c447c42fd80e24bfa17dc0711d450be6038899485db01c482140bf80e202fa174c0710ad90b8e03889a685b301c425b42cd80e2261a164c07113110a5e0388974850f01c44b9426d80e225b212cc07112b50936038897c847701c44c0421b80e225ba104c0711365072e0388970834b01c44cd41a380e226c20c4c0711351058603889aa825301c44bc411f80e2268a08ec07112b90416038897a81cb01c44c540a980e226e2050c07112cd026e03889b6811701c44da408580e226b2034c07112ed00ee6528189183d00be128800c8023027c27c93b8801f05f401d817d001e1dcc292400f80e2041416481c70d1900360d280fd001a00440b0400d8142003407e800f015a00462548f28801f011489280a91e450036050800d0022160c1f280851d6e0bbc0178309015a3ca42548069254a3b0441b800f113501a67868f290d420bbc36681cb059a026c136402f801a087c0508f0d00e203f40548f2301ca3c84073811f1e521a842518f250aa2047401781cb1ba21cec2958c2909d20a2a017c0851d6e022c00680111e1a00d42c18af3255601a412d828f07d600bc793411d9e1a3ca4350825907b22bcc38992ab21624b52072c0a91e463ca4251913b1e4902a624e8f28814302dc006401f808a007a006c0111e1a021475b800d015a028479285511e521a842548b6d01522f5c37140a980e202140548eb6805f173c3f987f70ffe218c21c8dc709b24f9a00fc309023900369828f271e1a00440428eb707ca29fc9558271001a007c7784011810a3adc13b802f1de209f479380e51e4200447918129260a02b2094c64300e224543f987ff1696112c96684788023021475b802f1de209f479380e51e4209dc00887f30ffe4d9426c9305015a3ca437981291dfd00460428eb701ca00d42c183e500e20fac1f7841507c200441048f25094a02b2017cf0d010a3adc1f2807104e23b8c9558021049a3c9c0178421050e116422b821b0ffe1fcc6cb847d0aae15542a881a304763c92143c4210d19086e0428eb70896114410d402f8b32021475b803507ca0f8401786a11e51093613883e500420a1a042c0df015a3ca467c80851e3908ee24b8f2284374e8c79041c78506276a00fc57f0ba2086c2de85ad003e0b640d2401f803e193c79441a58dae3c7200fceff0b7a15fc13e80890ba2071c00380eb1e3a3b8c01a801f1bd2069417687f30d5a07ec8a38d83273e0a5c11d8364838f16f42bf827d01121744786824d0dae3c7401a81c7003e37a40d287b10fe61f548a38db1273d0b661ea91ef003d01a678680691e4e1b5c00640698c860a3c5b2400d84e23bc42f580691d6e0664146800d16c9))) (q (q (ReplayFast.packedGroup 6 0x3f40d380f5246a144c08581a700b249e48c5824b003620ba01cc0590f6e0b7c01180590042118400583f7045e322c0c48cad019e08046c881cf03e21f9c0b591a5056249945c6402380b2008400582df07ee08bc01187b703122fc410084d5099a32b464f8e9b1b21008e01084d52895008600c82df07ee002c1bd85a10dae00e4152814f0042008c8a48013056252cc02d804f0286403a027c067009d016e53f80d305ed008e22580c30c8618e437b8bb71d76363c16093a304ee1ffc42f857f22d9008600c82df07ee002c1bd82a500720084011845d0dee07ac0f180dd01c2265c32283452546169480740238042006416f83f700160dec2d081f1054a452415894b3050a034c093900e80430b7c1fb80190dae002c1bd85a1029e06848a480c3056252cc180828480170b7c36b877308d61544010800b1d0603f2010c4d3013e512a00cc6d7003211940118461001e016c01080830c8a02cc051809901120ac405d80d7022214c452f802509ad035e06180ec81770064230800f0046030c0dc40898c86363c0618ebb004218e416088dd052a35fc2e880891afa451c42f949d044502ce0e4801908c2053c2328ad900b22fa419b910a8133008c00c84610549020e228801880470064011862d0419015e02c81a70f6e2bbc0c4806f01e5008e00180230456089400c856908c20124007845108aa071c0ba81f51a0a015a011c01908ca0cbc02d80230032118400784510092000c0e38455008a005c02b9075006e07d42768d050c8a14bc2b785751199015e061828303d9008e00291a68033008c001918900320ac402b8445002e007412240578ade15a448740198046000c8c482b10032026416c93f108890066011800500ae000c16280070bfa020c9fb84450ad215d436291b70456005400c826103ea05b40fe81910f3e13b40cd82eb01f6041c059846b04f502ce3219483128e183c5ca8c5f15d1020e011809d03e9015e0598569088a0854179402380ae110c23880990512008c02b82b11be20fda02bc6d700ae0b7c01185fd05624f2c15d8021264202ec05b827b08d6020c125802e8177090c4ee824080af0b7c2fe802327960aec02d86d707ee4c840d08057016e092a02bd0a30186190c31c90511ef204348564023a2360b7c0108d290bfa016c061864300460dec3b980bb00b6028c5a84023a2360b7c01083391a52008c091918900b6030c235813109fa015c0c6863901ae277a098d11b05be191423591891cc604c402b85308263008448b8043040e0792091c64505c1008e00c8023032e08a202dc1390e7604c413b911b05be008402d8339047234ca02dc277223604e409880210672016c00e804e80b709dc0e481310272446c01082c10186048c39d830102ae08a40ea85a50ad24674222846100b6049a0abc131027209dc88d802106721cec09180c30602005402282af20ea07340934139824604c409c80c306020b7c0a1c0c30372049a09cc123018604c418081c904ee190c88d8143044e46f4112841f0ad2005c12f84452366118427a41318392048c13b80c30c86446c15b8003044e08942b48017088a118422884552366053c699832a824f09dc32182cb062e00bc13c827f04a23be2091c5fd08c209dc8f293b90336115446e81f5001e0fda088d295264e090207fc89124f103d6656834315dd03ce02c8cad15de0624079872b1c0a03340f382f681e732b431181888197032c07840d791ca035a063c2630555027e10980fe80b700dc0e0403588da0724160401380261b5c7874013802601e478c40139e36016c75a809f00263c5c2518034813f09fc006403580b63ad401a80131e2e22143fb88630ff221ac45088b30ac6213400685b9018d016e06f805a802703f400983e5187d004e02d858707aa004c75a8f1b01fa027c78985cf003e3bf4006821d0c9e09fc06386db082a44d48b8844b07fa06dc78840138026016a04fc3e50222027c2f38d71187d031e2c383e505221fdc43181111d6a3c6c07a85cd0b9e3c4c04f80c7187e128c6b88f16818f0f94088858705221fdc4318eb500b63c6c13f87f910d60d7417780c680b70f9478d800d00b63c3c0798eb51e1e03f406f805b09523c6a088cf1b1dde048c088805a82473ad478780f30019044600f8efd01d2003207fc15700d605fa06bcb6316d2238c9dd8b36804f009c07e406b82ea002e0b984c900d6002c321873f0366134c36b83f724fe03f418782230aa219a4088820e801701ac2698aa902be084c0b984c900d6134c2aa80d7001603fc97e8047233e092c09184c30bbe0bd459d40ff834e15442aa804701fd048e09383628017057c0d385510aaa011c26984c90426002c07fc0fd233e239c02c93db071e235c19f8ca70a1a0eb2005c173099201ac00581bf01ae1554023821302be467c13940d780d6134c2648773061d01ae2a880d709a601ac9ff84f481af035c03580df09a6011c0b984c902be4ffc07f927f0b4604e206bc0df008e05cc0af80ff27fe035c02384c903b208841bb40d781be011c0b9815f01ae03fe1f080ed9d7606b40b240d7a7fe035c035816709a604f40a284c90426057c168927f082207ac00e80ed033a0c94a2540ed81fe232a06bc06b09a604f402381730992057c24782dd0922035c9ff94bf04e649fc09c40d78992134c248813d05ba) (ReplayFast.packedGroup 6 0xf3408f832122720acc0e24053a32601040cc8567029a014c17d82a3129e02fc1238375011e1c34155803480a70664046814d2326159c02082df0416063c67880630e0a00d4135805280bb4c0441f91a3107a1f4c28a854d1b62250c0c2800e804307742a884d102ea0084037810680430774093800f0222206c1d9400f801e134401040578cfe4f02010c09b09a6003e00782cd004200e400780571ba22f342dd8aa48043008402e8503024901765a08021801e015c5e4925b10921fbc02e8bab0e96008440b8aa480432f2402e8bab1b7e00840078081017a11ea040c00f05ad0086010800f154a0ab40078bab2582009440b405d855a00860078081163d003e02b8081179204ec007824d24b621243f78021175601743a540218102003c53a813900ad003e5e4800f02862eac09d842f065e0b7c05b400f8042050c5d58bc90276015c08e8dbf019627b410291c510921fbc3a5814f004a281c41e882d001e359c50184cf137a28040a481d708fe27f41fc8b8309bd053e40b89bc8287032c010807f055a27b209dc50300f21bd45a040cb9792032c2818505022604ec0f486bd178d04ee5a080cb852a00e401080810196093403f811c8197015c5e4820324b64ab4065807f1379032e0408a74804304ec5e68dd1175604ec5e68bc90a26067c06580211b7d032e09d8bcd0196009416440cb97562f240ff80570a26471433d884880db01b4065413b8276015a040c05701022f3c0128bcd027716ec5514081810204e455140818d9a2eac1ca8080827316ec4024131852a00d2093c551024b01e437a40838b7e041a033c067014e020a007c69b004a14846e8800e824709dc013411f800634ca08ccc750be203d208bc2670c61044e14a8038822303d4572811106aa16ec643411182221dcc64241118a8a006a086c187053d042e0e585bb023d041e12d80dc81ff09dc01a4005800a046207dc005069103de002823e81eb00146384071800a01c2079c005056903b600281f88127001404940e1800a04ea06ec00515e103660028b6481af00140b840d3800a05da019c0050065033e00283888193001419140c3800a0c4205dc00503e502d6002917c8167001456f40af800a02d2054c0050a79028e002830a813f00141de409b800a2aa204cc00519a102260028a66810f00146694085800a068a041c005013501f60028c2e80eb001466d4067800a29b202dc005171d015e0028bca809f001466e403b800a300201cc005117900de002843d02a9009e002837680472dec53880a8803700142924019819217a2007c3851799002e00281548013489c28540058012134c005800906a6001400c802715de006c007803718de008406c401b89aa002200cc00b000a016419780188013002c0028059065e006c235800900331edc0c4400980160cbc0028059003611ac09284cd0016001402c8201003611ac197872b1b221fb44228009264a327a004c00b000a0164100832f1b221f9c8d287ed108a1cac00d846b08c20024444802300fa00640d380271916033c01c82b1009e0d1c0438bc8807301644708b628033006c23584610012002c0028059065e006494183590f6e1f9c3e987ed04020eac6458ca5183e00ec067918d01ee2f240a8834717e1008e005800500b20cbc444866701f9006e004800b000a01641978037034e045c07f80230ca60f243f587e9110621e401c84c902f2016c004800b065e001402c8037034e03fc01181170ca60f243f588830fd221e401c84c908ca1fb43ba801b00ce01d499f85bf15d500e66568caf072e058c07e40238012002c0028059065e00dc0d380ff0046119402b8c6e8047002c0028037034e003c004812b00b20dec07e812d004600e403a805b80b60a1a03ac00b000a016401b81a7022e0cbc004812b001e0dec01183c90fda1dd403380750b7e2b9a03ac00b000a016401b81a7022e0cbc1e487ed0eea003c1bd84c911461d3c5518083050a044c158819480cf2bcc4518c8c8047132437c872b02c231cc6468ca1179a113c0898bf28013002c002805900121cc4395865315e60584656849b08ca11ac03580fd034e32340078c730992019c0378ca107e20742004c00908d6057c0d3802301fa00e4024806788d601ac007815f08ca030c0d481b70aa206c201cc46b0992002c002805903be0692011c00b000a0164197800902be069c08b83c90fda1dd4235846500720e5c01192ce80730024235806b0159006e64788a315e9002600d82b10016001402c832f018600e41038043249e00240c48c1f11521f9c8d2804f068e2f241bc80ac8013010c004842e8073006c158800b000a016419780a107921f9c8d28039068e1edc027c18915de32b45c68bf1292a16fc645846118dd00e60138cad1792013c1498074804f002c00282bf00b1006e005800500b200e400d8027034e0e4c056804f82ea002a013c00b000a016419780370386140c2178331195a016419784cd0006062c0138c9e803700e4005800500b21194235815f00d6069c00d804f00ce020e57392f7050d019e037805b8b7e0582027c46b0992002c002815f08ca01640d280af03be0cea00dc00f0186006c75640398016001419791a708d602aa011caf5010a228c6474021804a0f8a00dc333069a16fc057400b8392008426a802300b2002c01c900f03e2)) (q (ReplayFast.packedGroup 6 0x3bc07893410b6602c2035c0dd0572496a034c1ff01ba187403580dd0e5a18741d8810502b209b43408075107a469408080c50536086c3578255279601a203ec0dd15de1cb4022861d00fe08441d8834b00b637440a6919f15e61c0c879822f099a01f40ff8083020a056410d82970a961ac433f83068107037430e806a80fb037430e825900d7166c938807a80971344577946b0696134401280c315e61ce402280dd0c3a01fc03c83b100d6096413681ff0d02012c03a883d018a1aac377404b8a0614240254075a38a0372035cd95001e51ac1a5832f004a2bcc03f806a80e704348e4406b81ba03f48a88ab30cd601cc92d406584a22c4202fc4cd23ee109c3d7825106ad016e00482df0fad011601c8dd1152e2e442dd805a808301142688009028a04f46668d950072036c1458e5d008100ee01d8bfb01ca2df49858bfe808f004ca22824f2056407480b80e9205901160218551008a01bc0128530808b01146e8809e808b03d42a88503004e00e402c8045004a13d421780f2808b03d43978503001204ac02189830a560a2c6b3818107e6176c91483c7076d0026004807d00121084035402181ea003405480210215002602384d102e60194005805f00864644266948d02de05d4022801f05060d8c8db8071224a27cc8cf81eb08aa15aca35870100ea13fc0049309017227641c64065884e011e023808300bf05bc0ba948d00864644022801f05060d8c4f982a700be0194926408382e605d40078083010a06840fb82f107c10216041817502ce0214043806f0072134c070837a810f37440374083803e020a042c1db25f9020e041817502e6010ca468283243a00e4a358dd129ae0e0c6918682810752340b98175055a487402180450106227413481eb02361bf2041c00f01aa348c124407d8842006a03ac455095501be20a809e80c74e4c10f8221028215ec21f801880af2a341568a9880a728cc6b382db0c66014c21783bf066e0e5c601405394d20e5c66f404b85c607a201ec415003500ae6b9800a8053009c94d8038804709dc013801180ae084413b803d00a601e400b842b00960d3c608919f0022059c00f8045027a025c13a802903d6108486c4011807a012c1a78d9500461514015801d0022051c11b404b807a01e4975827700ae00f40298023099a00ac13b949f0a8a01e44f5853111ce03041a88175009602d417e8f9c80af00f41978211002e10ac8cf80630022059c03794d704ea025c02281eb0326015a037c011002e08448cf8703230e09dc3684011807a08448cf87050e0209dc0118545085600749048997028e0dd400880c880c70cbca35802b2549015e21086fc8097001c4a3403d84ee00d401e80230a8a002a011c4d100ae008c26a8074804710ac03e80230be201bc025402380ae018c2688277006a10ac04180a7010e003c0118084810f09dc01a842b0732005c01185d8810b005c001826e81070824012808a80fb1344577405789a22bbc03e806309a209dc01a84cd002e10ac02b800f010602141a780a7004609ba041c5f10006012a02bc3410b760e7c07e8099010a145c0968057014e1e140da407d80c61344266808301fa013c04280dd1b2a029c0fd800f07320d04096866b060a1f243e387890f5a06bc96181b50502060c043850304aa43fc03e40838b761a6c03184d1099a01e40948afd160e0bb4053867f1b2a2bdc007812d073219ac041912f110e1e240da81af0a06060c6718ac481073654a37833480c7134401589cd09aa29a401585bb011100ae00a8083005610ac1a781b88057020c007820b00f209dc113948d0ad215ac047831d08ea0b1c031802a8107008c07f40418e6e002a01ec015002e09dc6b991e50e6d008e00a80230e6e08b409187730015008e020803c802b008c00a4081869e003a00ac01501ea16ec56c406785be3ba2011c0150d36020a00ec1030039005613b80271ba209dc013802302fa008c1e683cb010201e413b911b227202340018227044a00d48ac800f0ace005409b840f1a92038c18d402380460b7c09740238ee603fc579801704ee51ac16f804b06f635cc151826f00ce17c4011408f80a62502040c2df0036048c0ee8081024e04640258af28103006c0938c75023209dc01381dd15e60b7c037c079002e000c007839b2069012e03c80171dd24c6200bc079002e09dc01382170e860574138804b0ee603ac001802b001e018e099806304ae420c13e904880c704cc7b883031e9d005e03185a700be46b400b80c880c7005c13b800b0dee00d2025c277004e084413b8035054e009c02991950ad6159c0cc804101be01bc0258091017e04fc073862502b5012e13b80df033200d415382a9232a159c138804b00c501be13b8035054e0aa48ca85670332010406f827105fe2404123804b9232039a00ec0e7001d005e13b8017044a000c01391e904ee009c00b82250006020446e8079182208a42b4856700de446c7298035054e1c0c1e7801d047a0484949401d84ee009c39c808122360b7c03c88dd0f4a091c8ac804b003a111c9e581a7184a00bc006938726cd005e13b8035054e009c16f88dd002a005c022808f079e02541b3824701ce15bc5f38386812b09dc3eb8026811f011413b802705be1f5c108811f233d020604a88fa80df0b7c0dc8277004e082c01a82a9011a) (ReplayFast.packedGroup 6 0x4e00040088015000301e40018027000a10ac0008009042205fc00b801d0ad600d2002c0cf005e01bc03585bb004900060138081004e1dcc0258027003e001c01780cf000200a42dd801a800300f40178203001a001404f84cd000216ec0114001805e01ec42185b50406185403688410f9a20a439685bb0b5a0004009800f004214440a883290d0e1a240dd848119ee100c2f682f8800b009c017803100ae2bcc00286670a2200ac1724007801600bc06785bb000d0036013821105be00643eb870300590006000800c80630004098402f80020362016c00102b900ae00080ba802f000400b40278002009a014c0010e3d00960008b58804700045bd402180022dc200dc0010475004e00088e8801f0004597400b80022a1a003c00116ed00165408001800200141528001000e01bc16f8005016e003c02c800b024e02a40598e0b0765002e0898059000e01bc00082df000a02dc007801305060a341478c750092002c1cb80a8801f0a0c16f8005000202dc0078861013e00946e8805902260cf4019801b0045003e0028001001e0a9402e401985be1f5c00c8028801f008416f8005016e0a0c0008dd1004a0164007802389a62d5a007cc75066e00bc4f4800f07e5008603784d300020b7c141806f1ba2044c02480050036016401280b700560cdc01680310042142c0114031942e0e5c1bf8a08805b000416f828300de37440898049000a006c01280b72476003c00c89af099e00ea015c00105be0a0c03781130092006c0128005016e2ab415c8021004714ac267803102c9006e1f084cf0061001e26980010035001603c8002800310ac00080090045000600280070ee6008c1dd828f04ee084400f804d0002467c381802b230e0a0c00c8047005e01940338edf0db616140748e0910d21f8c1d3803704620944770402b800a01340038211233e1c0c0008023003200a408785710082017c07e40238856008c002800700720844904899702fe054c00e8a6f005a0a0c3618374804710ac00280070422013400094772412008c0158147084e347407e4007851e001a01dc02b09223362002c4d5051e0012000c295000100e6177805a806f0a5401d400985de002201ac2ef03c100ce177839080630184022402d85de0d7a007c2bd001d00ae186800e805342c40074023852a0972010cd670089007e6ca800e80330c24007401785de089a005cf79005a3de482890ad2146360c2bf9398800b00148078283000610ac05b84d1000a088401c8db90016059c020801f05161bd400b88d3174a0274951401780b2274453081ef004248ca005c003085600e46dc805904420a0c05b84d1000a48240058033022e00a408a89d114c207bc91993cd002d002e2158003241200e414180b709a20014154802305b608f407b802b002e4e4c11080190af6002c01b92c900c500ae0178e0e804700e402c89d114c207bc919923700424b445108343066e2f62010c05913a20e5c586834300a5005e02c84831559001600184d1000a010416786f500b21edc9bd804f0b76337a002c003084e03f400e814714e5000e0be800300e60012001c005000e005c0018025002a01fc0554003802e001c00a800500060bbc1a5835500fe010c07c4017802e001c00d4017800a001c00181270222077407a82ef00420a641ce85bb138900160028031000e0cbc0af910a800b000c1778009000e000c024800500de035c06984cf00c22532002c00700060bbc197800500b202bc01282c3002d0016001800705de049c16180ad09a6001200bc0690fd61f1463a803f178210bc33694231475003650f80d8800f10ac01a801700060bbc0048007045a150c0c8831d1282008c17780090796057c26a834b00560d7c006403580060bbc03a80068057133403f8af3150a29e45418a8703a62a02003c22d00060bbc266801705a606440048207262e123c01384d1000e01c40054007800e0bbc00480eb037a03f200bc32f0006008c01584cd09a2135401a800705de002400b800d028e1ad407e403595e600d41568a8113be2a1c541866b05da399a015c01701a600e4268802a801b003409a80550606355c1278eca801b00341278d6d206d00a6013803904ca0dd43868028802f000c177805100ea05ec00b82ef01f600e456382a709a20a8418c831f047a06ac03e802500ed01f61778009000e094c01c84d101420cbc2818059085e105405187ed0fca01dc3669221140a4f945c3807d085a13b430281bd09c501f682c8de880ef024c29584ef018d0146028800305de01d61a5836680a309c400182ef000e002417786f5172a014407e40038006003a039c35500dd01ae0378ad880d30f048af80ec80bb01bc27a404d855a0112025c023002900d601c80010069010e021808e800301fc13b84d1082a011406e804b15de1cb403e804d04b2274c45688ab137e080c6e88af30002270415c814a80031a04101861d019a1cb41d886b10202000408480d10ee21ed42d985ab0fb603bc03980f0809b1344025807d15de01146e88af3050e01fc03481ff01ba187413b8415019a01ac28a930100ba523c686878d107a17b4052804d00ee46943ad91cd053901ae06e80cd043207fc396861d082a237c55d8235046601ac41e8843234a1f4c30a886f053a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30377 : (runProg 6 (evenMask 217) (s30377,get4 s30377 0) p30377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [24, 34] [30] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h76 h82 h84 h88 h94 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7135,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z5109,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1787,Z5651,Z1787,Z1787⟩,⟨Z2783,Z6426,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z178 76),Z3858,(R Z7584 u94 94),(R u76 Z178 76)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5201 u84 84) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2086,Z5783,Z2086,Z2086⟩,⟨(R u63 Z3025 63),Z6607,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4424,(R Z7793 u122 122),(R u104 Z394 104)⟩,⟨Z1304,(R Z5306 u84 84),Z1304,Z1304⟩,⟨Z2347,Z5990,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6808,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4797,Z618,Z618⟩,⟨Z1505,Z5453,Z1505,Z1505⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6131,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3451,(R Z6982 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,(R Z7331 u122 122),(R u65 Z27 65)⟩,⟨(R u82 Z908 82),Z5134,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5677 u38 38) u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2821 63),Z6488,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z247,Z3886,(R Z7632 u122 122),Z247⟩,⟨(R u88 Z1156 88),(R Z5225 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2146,(R (R Z5805 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u52 Z3086 52),Z6695,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4564 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5334,Z1376,Z1376⟩,⟨Z2378,(R Z6027 u122 122),Z2378,Z2378⟩,⟨(R u63 Z3266 63),(R Z6831 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z679,Z4864,Z679,Z679⟩,⟨Z1521,(R (R Z5523 u38 38) u102 102),Z1521,Z1521⟩,⟨(R u113 Z2633 113),Z6163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,(R Z7036 u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,Z7360,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z964 u81 81) u84 84),Z5156,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1918 u102 102),(R (R Z5717 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6530 u94 94) u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z295 u102 102),Z4176,Z7683,(R Z295 u102 102)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u108 Z2224 108),(R Z5839 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3162 127),Z6727,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4624 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1409,Z5362,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6059 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6862 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z712,(R Z5061 u84 84),Z712,Z712⟩,⟨(R Z1627 u24 24),Z5550,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 Z2668 52),(R Z6290 u122 122),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3560,Z7074,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,Z7447,(R u65 Z127 65)⟩,⟨Z1048,Z5183,Z1048,Z1048⟩,⟨(R u104 Z2062 104),Z5750,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2966,Z6564,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),(R Z4252 u84 84),Z7733,(R u79 Z344 79)⟩,⟨Z1268,(R Z5274 u84 84),Z1268,Z1268⟩,⟨Z2318,Z5882,Z2318,Z2318⟩,⟨Z3198,Z6766,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z556 79),Z4757,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R (R Z5385 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z6100 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z5081 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6343,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3603,Z7110,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7151 u122 122),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),Z5115,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,(R Z5656 u106 106),Z1809,Z1809⟩,⟨Z2794,(R Z6450 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z200 1),Z3864,Z7589,(R u1 Z200 1)⟩,⟨(R u82 Z1108 82),(R Z5205 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2107,(R (R Z5791 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6622,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z4452,Z406,Z406⟩,⟨(R u82 Z1322 82),(R Z5310 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2352,Z5996,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6816,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4825,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R Z5466 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2549 49),Z6136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3719,Z7339,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z5138,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u104 Z1857 104),(R Z5692 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2834 127),(R Z6494 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,(R (R Z4016 u38 38) u102 102),(R Z7637 u94 94),Z268⟩,⟨(R u88 Z1162 88),(R Z5232 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,(R (R Z5810 u38 38) u102 102),Z2156,Z2156⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6711 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4588,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z5342,Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u106 106),Z6038,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R (R Z6838 u94 94) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,(R (R Z4872 u38 38) u102 102),Z689,Z689⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R Z2645 u116 116),Z6234,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3524,(R Z7057 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3764,(R Z7412 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z969 u81 81),(R (R Z5160 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1923,(R (R Z5721 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2914 49),Z6535,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4196 u84 84),(R Z7689 u94 94),(R Z299 u102 102)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5257 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5847 u106 106),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3166 127),Z6733,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4640,Z512,Z512⟩,⟨Z1424,Z5369,Z1424,Z1424⟩,⟨(R (R Z2476 u40 40) u44 44),Z6064,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3318,(R Z6883 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5066 u84 84) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),(R (R Z5555 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u52 Z2672 52),Z6302,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3569,Z7095,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z7459,Z139⟩,⟨Z1057,Z5188,Z1057,Z1057⟩,⟨(R u104 Z2066 104),(R (R (R Z5754 u38 38) u102 102) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2978,Z6571,Z2978,Z2978⟩⟩,⟨⟨Z354,Z4305,(R Z7740 u122 122),Z354⟩,⟨(R Z1285 u81 81),(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2328,Z5955,Z2328,Z2328⟩,⟨Z3211,Z6777,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z599 76),Z4765,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1490,(R (R Z5389 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6110,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6931 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z5086,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u38 38),(R (R Z5608 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2750,(R Z6348 u122 122),Z2750,Z2750⟩,⟨Z3615,(R Z7117 u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,Z7168,(R u1 Z14 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5120 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨(R Z2803 u102 102),Z6458,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R Z7596 u122 122),(R u65 Z225 65)⟩,⟨(R u88 Z1118 88),(R Z5209 u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6628 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4476,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,Z5317,Z1343,Z1343⟩,⟨Z2360,Z6007,Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z6820,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4849,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R (R Z5479 u38 38) u102 102),Z1513,Z1513⟩,⟨Z2594,Z6146,Z2594,Z2594⟩,⟨Z3465,Z6999,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7344 u94 94),(R u1 Z39 1)⟩,⟨Z922,Z5145,Z922,Z922⟩,⟨Z1887,Z5704,Z1887,Z1887⟩,⟨(R u127 Z2847 127),(R Z6499 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4128,Z7643,(R Z272 u38 38)⟩,⟨(R u88 Z1212 88),(R Z5237 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2210 u44 44),(R (R Z5814 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),Z6716,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4600 u38 38) u102 102),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1395,Z5351,Z1395,Z1395⟩,⟨(R (R Z2400 u102 102) u106 106),Z6043,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z6846,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,Z4898,Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5537,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2656 52),Z6254,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3538,Z7064,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3771,(R Z7423 u94 94),(R u1 Z102 1)⟩,⟨(R u52 Z990 52),(R (R Z5164 u38 38) u102 102),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u104 Z2004 104),(R Z5734 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),Z6540,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4216 u84 84),(R (R Z7696 u94 94) u122 122),(R u15 Z320 15)⟩,⟨Z1256,(R Z5264 u84 84),Z1256,Z1256⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5857,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3185,Z6738,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z531 15),Z4692,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1433,(R (R Z5373 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6079,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3323,Z6889,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),(R Z5071 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z5568 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,Z7099,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,(R Z7485 u122 122),(R Z162 u12 12)⟩,⟨(R Z1072 u81 81),Z5192,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2076 104),(R (R Z5758 u38 38) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2987,Z6580,Z2987,Z2987⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4340,Z7757,(R (R Z378 u24 24) u40 40)⟩,⟨Z1289,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1289,Z1289⟩,⟨Z2338,Z5960,Z2338,Z2338⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6782 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4774 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1495 u94 94),Z5406,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z6960 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5093 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5621 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2768,Z6410,Z2768,Z2768⟩,⟨Z3620,(R Z7122 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R Z7296 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5127,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,Z5670,Z1822,Z1822⟩,⟨(R u63 Z2811 63),Z6472,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7621,(R u65 Z233 65)⟩,⟨Z1142,(R Z5221 u84 84),Z1142,Z1142⟩,⟨Z2142,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2142,Z2142⟩,⟨Z3068,Z6667,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),Z4512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5330,Z1369,Z1369⟩,⟨(R Z2369 u38 38),Z6022,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),Z6827,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4858,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z5514 u106 106),Z1517,Z1517⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6155,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3501,Z7023,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,Z7353,(R u65 Z62 65)⟩,⟨Z940,(R Z5150 u106 106),Z940,Z940⟩,⟨(R Z1896 u38 38),(R Z5710 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z6519 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z284,Z4152,Z7650,Z284⟩,⟨(R u88 Z1222 88),(R Z5245 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u108 Z2217 108),(R Z5819 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3151 127),Z6721,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4612 u38 38) u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1401,(R Z5356 u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6052,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z6854,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z702,Z4903,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5542 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2664 52),Z6272,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3543,Z7070,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z7436 u94 94),(R u65 Z116 65)⟩,⟨Z1026,(R Z5174 u106 106),Z1026,Z1026⟩,⟨(R u104 Z2010 104),Z5746,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4236 u84 84),(R Z7719 u94 94),(R u79 Z335 79)⟩,⟨Z1262,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1262,Z1262⟩,⟨Z2295,Z5868,Z2295,Z2295⟩,⟨Z3194,Z6744,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4724,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,Z5380,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6094,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z6895,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z5076,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6320,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7106 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3847,(R Z7578 u94 94),(R Z166 u12 12)⟩,⟨Z1084,(R Z5196 u84 84),Z1084,Z1084⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5769 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2991,Z6596,Z2991,Z2991⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4388 u38 38) u102 102),(R Z7768 u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R (R Z5296 u84 84) u106 106),Z1295,Z1295⟩,⟨Z2342,Z5978,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z6791,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4780 u84 84),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1501,Z5414,Z1501,Z1501⟩,⟨(R u113 Z2537 113),(R Z6126 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,(R Z6971 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z757 79),Z5105,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5636 u106 106),Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6414,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3637,Z7128,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7136 u122 122),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z5110,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1788,Z5652,Z1788,Z1788⟩,⟨Z2788,Z6436,Z2788,Z2788⟩⟩,⟨⟨(R u76 Z185 76),Z3860,(R Z7586 u94 94),(R u76 Z185 76)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5202 u84 84),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2096,Z5784,Z2096,Z2096⟩,⟨(R u63 Z3030 63),Z6608,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4432,(R Z7839 u122 122),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1307,(R Z5307 u84 84),Z1307,Z1307⟩,⟨Z2348,Z5991,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z6809,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4815,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,Z5454,Z1506,Z1506⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6132,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3452,(R Z6986 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R Z7332 u94 94),(R u65 Z28 65)⟩,⟨(R u82 Z910 82),Z5135,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u104 Z1851 104),(R (R Z5678 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2823 63),(R Z6490 u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z249,(R (R Z3938 u38 38) u102 102),(R Z7633 u94 94),Z249⟩,⟨(R u88 Z1158 88),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2153,(R (R Z5806 u38 38) u102 102),Z2153,Z2153⟩,⟨(R Z3094 u44 44),Z6696,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4568,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5336,Z1381,Z1381⟩,⟨Z2384,Z6030,Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R Z6833 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z683,Z4866,Z683,Z683⟩,⟨Z1522,(R Z5525 u106 106),Z1522,Z1522⟩,⟨(R u113 Z2634 113),Z6164,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7053,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7361 u122 122),(R u65 Z68 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5157 u38 38) u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1919 u102 102),(R (R (R Z5718 u38 38) u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6531 u94 94) u122 122),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z296 u102 102),Z4180,(R Z7684 u122 122),(R Z296 u102 102)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5251 u84 84) u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2235,(R Z5843 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6729,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4628,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1412,Z5363,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6060 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),Z6870,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z715,(R Z5062 u84 84),Z715,Z715⟩,⟨(R Z1628 u24 24),(R (R (R Z5552 u38 38) u102 102) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 Z2669 52),(R Z6291 u122 122),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3561,Z7078,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z7449,(R u65 Z128 65)⟩,⟨Z1049,Z5185,Z1049,Z1049⟩,⟨(R u104 Z2063 104),Z5751,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2968,(R Z6566 u122 122),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4277 u38 38) u102 102),Z7735,(R u79 Z346 79)⟩,⟨Z1273,(R Z5275 u84 84),Z1273,Z1273⟩,⟨Z2319,Z5915,Z2319,Z2319⟩,⟨Z3200,(R Z6768 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z4758,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R (R Z5386 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z6106,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R Z6921 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),Z5083,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z6344,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3604,Z7112,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,Z7159,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z5116,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,Z5659,Z1812,Z1812⟩,⟨Z2797,Z6454,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z7591,(R u1 Z201 1)⟩,⟨(R u82 Z1109 82),(R Z5206 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2108,(R (R Z5792 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z6623,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4456,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1328 82),(R Z5311 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2354,Z5999,Z2354,Z2354⟩,⟨(R u127 Z3253 127),(R Z6817 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4837,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2573 113),Z6138,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7341,Z35⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5139 u38 38) u102 102),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5698,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u127 Z2837 127),(R Z6495 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4121 u84 84),(R Z7639 u94 94),(R Z269 u38 38)⟩,⟨Z1181,(R Z5234 u84 84),Z1181,Z1181⟩,⟨(R Z2159 u44 44),(R (R Z5811 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3124,(R Z6712 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R Z4592 u38 38) u102 102),Z459,Z459⟩,⟨Z1392,(R (R Z5343 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2397 u106 106),Z6039,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3271 63),Z6840,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,(R (R Z4874 u38 38) u102 102),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5533 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 Z2652 52),Z6242,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3525,Z7058,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7413,Z88⟩,⟨Z978,(R (R Z5161 u38 38) u102 102),Z978,Z978⟩,⟨Z1977,(R (R Z5722 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2917 49),Z6536,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4200 u84 84),(R Z7691 u94 94),(R u15 Z305 15)⟩,⟨Z1235,(R Z5258 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2276 108),(R Z5848 u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3175,Z6735,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4648,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1426 76),Z5370,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2477 u44 44),Z6067,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R Z721 u94 94),(R Z5068 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1649 88),(R (R Z5556 u38 38) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u52 Z2673 52),Z6304,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3572,(R Z7096 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R Z7460 u122 122),Z141⟩,⟨Z1063,Z5189,Z1063,Z1063⟩,⟨(R u104 Z2073 104),(R (R Z5755 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2981,Z6572,Z2981,Z2981⟩⟩,⟨⟨Z364,Z4316,Z7744,Z364⟩,⟨(R Z1286 u81 81),(R (R (R Z5279 u38 38) u84 84) u102 102),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2329,Z5956,Z2329,Z2329⟩,⟨Z3217,(R Z6778 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4768 u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1492,(R Z5399 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6111,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),Z5087,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u38 38),(R Z5610 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2753,Z6402,Z2753,Z2753⟩,⟨Z3616,(R Z7118 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7169 u122 122),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5123,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1817,(R (R Z5663 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2804 u102 102),Z6462,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,Z7603,(R u65 Z226 65)⟩,⟨(R u82 Z1121 82),(R Z5210 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2134 u106 106),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6659,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4480 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,Z5327,Z1356,Z1356⟩,⟨Z2361,Z6008,Z2361,Z2361⟩,⟨(R u127 Z3257 127),Z6821,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4850 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z5480 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6147,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3467,(R Z7000 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R Z7349 u94 94),(R u1 Z40 1)⟩,⟨Z934,Z5146,Z934,Z934⟩,⟨(R Z1892 u38 38),Z5706,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6510 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4132,Z7644,(R Z273 u38 38)⟩,⟨(R u88 Z1216 88),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2211 u44 44),(R (R Z5815 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3137 63),Z6718,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4604 u38 38) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1396,Z5352,Z1396,Z1396⟩,⟨Z2401,Z6044,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z6847 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z695,Z4899,Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5538,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 Z2658 52),Z6255,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3539,Z7066,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,Z7426,(R u1 Z103 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z5166,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z2006 104),(R Z5735 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2930 49),Z6546,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z7697 u94 94),(R u79 Z328 79)⟩,⟨Z1257,(R Z5265 u84 84),Z1257,Z1257⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5863,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3188,Z6739,Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4708,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1436 76),Z5374,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2494 104),Z6080,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3324,(R Z6890 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z5072 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z5571 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2712 49),Z6311,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3831,(R Z7488 u122 122),(R Z163 u12 12)⟩,⟨(R Z1074 u81 81),(R Z5193 u84 84),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5759 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2988,Z6587,Z2988,Z2988⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4372,(R Z7758 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1291,Z1291⟩,⟨Z2339,Z5966,Z2339,Z2339⟩,⟨(R Z3227 u94 94),Z6783,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R Z1496 u94 94),Z5408,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),Z6122,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,Z6961,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),(R Z5095 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5623 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2774 u38 38),Z6411,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3632,(R Z7124 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,Z7305,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5128,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u52 Z1828 52),Z5671,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u63 Z2814 63),Z6480,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R Z7622 u122 122),(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),(R Z5222 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2143,Z2143⟩,⟨Z3071,Z6668,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4519 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R (R Z5331 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2371,Z6023,Z2371,Z2371⟩,⟨(R u127 Z3261 127),(R Z6828 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4859 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,Z5520,Z1518,Z1518⟩,⟨(R u49 Z2609 49),Z6156,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3503,(R Z7026 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3756,Z7354,(R u82 (R u65 Z64 65) 82)⟩,⟨Z941,Z5153,Z941,Z941⟩,⟨Z1897,Z5714,Z1897,Z1897⟩,⟨(R u52 Z2860 52),(R Z6520 u94 94),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z287,(R (R Z4153 u38 38) u102 102),(R Z7651 u122 122),Z287⟩,⟨(R u88 Z1223 88),(R Z5246 u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u108 Z2218 108),(R Z5822 u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3152 127),Z6722,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4616 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1403,Z5359,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6054,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6855 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R Z5057 u84 84),Z704,Z704⟩,⟨Z1606,(R Z5544 u106 106),Z1606,Z1606⟩,⟨(R u52 Z2665 52),Z6280,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3553,(R Z7071 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R (R Z7443 u94 94) u122 122),(R u65 Z117 65)⟩,⟨Z1027,(R Z5175 u106 106),Z1027,Z1027⟩,⟨(R u104 Z2013 104),Z5747,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2955 113),Z6556,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4240 u84 84),(R (R Z7722 u94 94) u122 122),(R u79 Z340 79)⟩,⟨Z1264,(R (R Z5270 u84 84) u106 106),Z1264,Z1264⟩,⟨Z2300,Z5869,Z2300,Z2300⟩,⟨Z3195,Z6746,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z550 79),(R Z4751 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5381,Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6095,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,Z6899,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),Z5077,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5597,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6328,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R Z7107 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3848,(R Z7579 u94 94),(R Z167 u12 12)⟩,⟨Z1085,(R Z5197 u84 84),Z1085,Z1085⟩,⟨(R u104 Z2081 104),(R Z5770 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3018,(R Z6598 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z391 88),Z4400,Z7770,(R u88 Z391 88)⟩,⟨Z1298,(R (R Z5297 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2343,Z5980,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z6792 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4783 u84 84),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1502,Z5417,Z1502,Z1502⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6127 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,Z6972,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5106 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R Z5637 u106 106),Z1770,Z1770⟩,⟨(R Z2778 u38 38),Z6415,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3639,Z7129,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7144 u122 122),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),Z5111,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1789,Z5653,Z1789,Z1789⟩,⟨Z2790,(R Z6446 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R (R Z7587 u94 94) u122 122),(R Z190 u84 84)⟩,⟨(R u88 Z1105 88),(R Z5203 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2099,Z5785,Z2099,Z2099⟩,⟨(R u63 Z3031 63),Z6615,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4436 u38 38) u102 102),(R Z7842 u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1314 u18 18),(R Z5308 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2349,Z5992,Z2349,Z2349⟩,⟨(R u127 Z3250 127),Z6812,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4816,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,(R (R Z5455 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6134,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R Z6990 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7333,(R u65 Z30 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z5136,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨(R u108 Z1853 108),(R (R Z5679 u38 38) u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2824 63),(R Z6491 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3980,(R Z7634 u94 94),Z258⟩,⟨(R u88 Z1159 88),(R (R Z5228 u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,(R (R Z5807 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u108 Z3107 108),(R Z6700 u122 122),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4572,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5339,Z1388,Z1388⟩,⟨Z2390,Z6031,Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R Z6835 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z686,(R (R (R Z4869 u38 38) u102 102) u106 106),Z686,Z686⟩,⟨Z1525,Z5528,Z1525,Z1525⟩,⟨(R u113 Z2635 113),(R Z6166 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3762,(R Z7387 u122 122),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5158 u38 38) u102 102) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1920 u102 102),(R (R Z5719 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6532 u94 94) u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4189 u84 84),(R Z7687 u122 122),(R Z297 u102 102)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5254 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2241,(R Z5845 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z6730 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4632,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1421,(R (R Z5364 u38 38) u102 102),Z1421,Z1421⟩,⟨Z2454,Z6062,Z2454,Z2454⟩,⟨Z3316,(R Z6873 u122 122),Z3316,Z3316⟩⟩,⟨⟨(R Z718 u94 94),(R Z5063 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1629,(R (R Z5553 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u52 Z2670 52),(R Z6292 u122 122),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3566,Z7080,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,Z7451,(R u65 Z129 65)⟩,⟨Z1051,Z5186,Z1051,Z1051⟩,⟨(R u104 Z2064 104),Z5752,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2976,(R Z6567 u122 122),Z2976,Z2976⟩⟩,⟨⟨Z349,(R (R Z4279 u38 38) u102 102),Z7737,Z349⟩,⟨(R Z1282 u81 81),(R Z5276 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2326,Z5922,Z2326,Z2326⟩,⟨Z3201,Z6769,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4759 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1470,(R (R Z5387 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z6107,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z6922,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),Z5084,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6346 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z7114,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,Z7161,(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z5117,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,Z5660,Z1813,Z1813⟩,⟨Z2801,Z6455,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z213 1),Z3868,Z7593,(R u1 Z213 1)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z5207 u84 84),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R Z2130 u106 106),(R (R Z5794 u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4460,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5312 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2355,Z6000,Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z6818 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4838,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,(R (R Z5477 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6139,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3460,Z6995,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7342 u122 122),(R u1 Z36 1)⟩,⟨(R u82 (R Z915 u81 81) 82),(R Z5141 u106 106),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6496 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4123 u84 84),(R Z7641 u94 94),(R Z270 u38 38)⟩,⟨(R u88 Z1210 88),(R Z5235 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2189,(R (R Z5812 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z6713,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z478,(R (R (R Z4593 u38 38) u102 102) u106 106),Z478,Z478⟩,⟨Z1393,(R Z5345 u106 106),Z1393,Z1393⟩,⟨(R Z2398 u102 102),Z6040,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),Z6842,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R (R Z4875 u38 38) u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2654 52),Z6246,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3531,Z7060,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7421,(R u1 Z91 1)⟩,⟨(R u52 Z979 52),(R (R Z5162 u38 38) u102 102),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R Z2001 u40 40),(R (R Z5723 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6538,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4204 u84 84),(R Z7693 u94 94),(R u15 Z308 15)⟩,⟨Z1236,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1236,Z1236⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5851 u106 106),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3177,Z6736,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),(R Z4660 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),Z5371,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2478 u40 40),Z6068,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,Z6886,Z3320,Z3320⟩⟩,⟨⟨(R Z722 u94 94),(R Z5069 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1650 88),(R (R Z5557 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2700,(R Z6306 u94 94),Z2700,Z2700⟩,⟨Z3575,Z7097,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z147,Z3826,(R Z7467 u122 122),Z147⟩,⟨(R Z1070 u81 81),Z5190,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2074 104),(R (R Z5756 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2984,Z6577,Z2984,Z2984⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4320,Z7746,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1287 u81 81),(R (R (R Z5280 u38 38) u84 84) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2330,Z5958,Z2330,Z2330⟩,⟨(R Z3224 u122 122),Z6780,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4771 u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1493,(R Z5401 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z6936,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z5088,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨Z2755,Z6404,Z2755,Z2755⟩,⟨Z3618,(R Z7119 u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R Z7172 u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z5125,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1818,(R Z5665 u106 106),Z1818,Z1818⟩,⟨(R Z2805 u102 102),Z6464,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R Z7604 u122 122),(R u65 Z227 65)⟩,⟨Z1129,(R Z5211 u84 84),Z1129,Z1129⟩,⟨Z2135,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4484,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,Z5328,Z1364,Z1364⟩,⟨Z2364,Z6015,Z2364,Z2364⟩,⟨(R u127 Z3258 127),Z6823,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4852 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,Z5510,Z1515,Z1515⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6148,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3498,(R Z7008 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3743,(R Z7351 u94 94),(R u1 Z42 1)⟩,⟨Z935,Z5147,Z935,Z935⟩,⟨(R Z1893 u38 38),Z5707,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6511 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z4136,Z7646,Z275⟩,⟨(R u88 Z1217 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2212 u44 44),(R (R Z5816 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),Z6719,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4608 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1398,Z5353,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6050,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z6848,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z696,Z4900,Z696,Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5539,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2660 52),Z6256,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3540,(R Z7067 u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,Z7432,(R u1 Z104 1)⟩,⟨Z1023,(R Z5172 u106 106),Z1023,Z1023⟩,⟨(R u104 Z2007 104),(R Z5736 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4224 u84 84),(R (R Z7704 u94 94) u122 122),(R u79 Z331 79)⟩,⟨Z1259,(R Z5266 u84 84),Z1259,Z1259⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5864,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3190,Z6740,Z3190,Z3190⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4712,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5375 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6087,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),Z5074,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5581,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2713 49),Z6312,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3591,Z7103,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z164,Z3842,(R Z7567 u94 94),Z164⟩,⟨(R Z1075 u81 81),(R Z5194 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5760 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2989,Z6588,Z2989,Z2989⟩⟩,⟨⟨(R u88 Z382 88),Z4376,Z7764,(R u88 Z382 88)⟩,⟨Z1292,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1292,Z1292⟩,⟨Z2340,Z5970,Z2340,Z2340⟩,⟨(R (R Z3228 u94 94) u122 122),Z6784,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4778 u84 84),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1497 u94 94),Z5411,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),Z6123,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z6969,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z753 79),Z5103,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1762 u106 106),(R (R Z5624 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2775,Z6412,Z2775,Z2775⟩,⟨Z3633,(R Z7126 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z7320,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5129 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u52 Z1834 52),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u63 Z2815 63),Z6486,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3884,Z7628,(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z5223 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R (R Z5802 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u52 Z3073 52),(R Z6670 u122 122),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4520 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z5332,Z1371,Z1371⟩,⟨(R Z2372 u38 38),Z6024,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3263 127),(R Z6829 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z4861 u106 106),Z669,Z669⟩,⟨Z1519,Z5521,Z1519,Z1519⟩,⟨(R u49 Z2610 49),Z6161,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7032,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7356,(R u65 Z65 65)⟩,⟨Z960,Z5154,Z960,Z960⟩,⟨Z1911,Z5715,Z1911,Z1911⟩,⟨(R u52 Z2870 52),(R Z6526 u94 94),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z290,(R (R Z4156 u38 38) u102 102),Z7674,Z290⟩,⟨(R u88 Z1224 88),(R Z5247 u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u108 Z2219 108),Z5824,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3153 127),Z6723,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4617 u38 38) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1405,Z5360,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6056,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),Z6859,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z706,(R Z5059 u84 84),Z706,Z706⟩,⟨Z1618,Z5547,Z1618,Z1618⟩,⟨(R u52 Z2666 52),Z6286,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3557,Z7072,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,Z7444,(R u65 Z118 65)⟩,⟨Z1044,(R Z5176 u106 106),Z1044,Z1044⟩,⟨Z2029,Z5748,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4244 u84 84),(R (R Z7729 u94 94) u122 122),(R u79 Z341 79)⟩,⟨Z1265,(R Z5271 u84 84),Z1265,Z1265⟩,⟨Z2303,Z5870,Z2303,Z2303⟩,⟨Z3196,(R Z6747 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z551 79),Z4754,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1454,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1454,Z1454⟩,⟨(R u49 Z2511 49),(R Z6098 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6900 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),Z5078,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5598,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6336,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3598,Z7108,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3849,(R Z7580 u94 94),(R u76 Z172 76)⟩,⟨Z1086,(R Z5198 u84 84),Z1086,Z1086⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5773 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3019 63),(R Z6599 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4404,Z7783,(R u104 Z392 104)⟩,⟨Z1300,(R Z5299 u84 84),Z1300,Z1300⟩,⟨Z2344,Z5982,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6806,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4785,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1503,Z5442,Z1503,Z1503⟩,⟨Z2541,(R Z6128 u94 94),Z2541,Z2541⟩,⟨Z3418,Z6978,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z5107,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1771,Z5648,Z1771,Z1771⟩,⟨(R Z2779 u38 38),Z6418,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3641,Z7131,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7150,(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5114,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1791,(R (R Z5654 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2792,(R Z6448 u122 122),Z2792,Z2792⟩⟩,⟨⟨Z194,Z3863,Z7588,Z194⟩,⟨(R u88 Z1106 88),(R Z5204 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2104,Z5788,Z2104,Z2104⟩,⟨(R u63 Z3036 63),Z6616,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4440,(R Z7851 u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u82 Z1316 82),(R Z5309 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2351,Z5994,Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z6814,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4819 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1508,(R (R Z5464 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6135,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,(R (R Z6991 u94 94) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7335,(R u65 Z32 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z5137,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5689 u106 106),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u63 Z2826 63),(R Z6492 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,(R Z3984 u84 84),(R Z7635 u94 94),Z261⟩,⟨(R u88 Z1161 88),(R Z5231 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,(R (R Z5809 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u108 Z3116 108),(R Z6710 u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4576,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,Z5341,Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u106 106),Z6032,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z6837 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R (R Z4871 u38 38) u102 102),Z688,Z688⟩,⟨Z1526,Z5531,Z1526,Z1526⟩,⟨(R u113 Z2636 113),(R Z6168 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,Z7056,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7394 u122 122),(R u65 Z70 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5159 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1922 u102 102),(R (R Z5720 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6534,Z2912,Z2912⟩⟩,⟨⟨(R Z298 u102 102),(R Z4191 u84 84),(R Z7688 u94 94),(R Z298 u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5256 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2273 108),(R Z5846 u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3165 127),Z6732,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4636,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1423 76),(R Z5366 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6063,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3317,(R Z6880 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z719,(R (R (R Z5064 u38 38) u84 84) u102 102),Z719,Z719⟩,⟨(R Z1630 u24 24),(R (R Z5554 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u52 Z2671 52),Z6298,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3568,(R Z7081 u122 122),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z7452 u122 122),(R u65 Z130 65)⟩,⟨Z1053,Z5187,Z1053,Z1053⟩,⟨(R u104 Z2065 104),(R (R Z5753 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2977,(R Z6568 u122 122),Z2977,Z2977⟩⟩,⟨⟨Z353,(R (R Z4280 u38 38) u102 102),Z7739,Z353⟩,⟨(R Z1283 u81 81),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2327,Z5954,Z2327,Z2327⟩,⟨Z3203,Z6775,Z3203,Z3203⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4764,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1471,(R (R Z5388 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z6930,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z746 79),Z5085,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1733 u38 38),Z5607,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6347 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,Z7116,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7162 u122 122),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5118 u38 38) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R Z2802 u102 102),Z6456,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,Z7595,(R u65 Z221 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z5208 u84 84),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5795 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6627 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4468,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,Z5313,Z1341,Z1341⟩,⟨Z2358,Z6006,Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z6819,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4840 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R (R Z5478 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6140,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3462,Z6997,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7343 u94 94),(R u1 Z37 1)⟩,⟨Z917,Z5144,Z917,Z917⟩,⟨Z1885,Z5702,Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R Z6498 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4124 u84 84),(R (R Z7642 u94 94) u122 122),(R Z271 u38 38)⟩,⟨(R u88 Z1211 88),(R Z5236 u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2205,(R (R Z5813 u38 38) u102 102),Z2205,Z2205⟩,⟨(R u63 Z3127 63),Z6715,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z479,(R (R (R Z4596 u38 38) u102 102) u106 106),Z479,Z479⟩,⟨Z1394,Z5350,Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),Z6042,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3273 63),Z6844,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,(R Z4885 u106 106),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5536,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 Z2655 52),(R Z6250 u94 94),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3536,Z7062,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7422 u122 122),(R u1 Z92 1)⟩,⟨(R u52 Z980 52),(R (R Z5163 u38 38) u102 102),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2002 u40 40),(R (R Z5724 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6539,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4208 u84 84),(R Z7695 u94 94),(R u15 Z309 15)⟩,⟨Z1254,(R (R Z5261 u84 84) u106 106),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5852 u106 106),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3182,(R Z6737 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z530 15),Z4676,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1432 76),Z5372,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6071,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3321,Z6888,Z3321,Z3321⟩⟩,⟨⟨(R Z723 u94 94),(R Z5070 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1652 88),(R (R Z5558 u38 38) u102 102),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2706 49),(R Z6308 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3577,Z7098,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z160,Z3829,(R Z7478 u122 122),Z160⟩,⟨(R Z1071 u81 81),Z5191,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z2075 104),(R (R Z5757 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2986,Z6579,Z2986,Z2986⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4336 u38 38) u102 102),Z7755,(R (R Z377 u24 24) u40 40)⟩,⟨Z1288,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1288,Z1288⟩,⟨Z2331,Z5959,Z2331,Z2331⟩,⟨(R (R Z3225 u94 94) u122 122),Z6781,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4772 u84 84),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1494 u94 94),(R Z5402 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z6945 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z5090,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2757,(R Z6406 u94 94),Z2757,Z2757⟩,⟨Z3619,(R Z7120 u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7295,(R u65 Z20 65)⟩,⟨(R u79 Z794 79),Z5126,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u52 Z1821 52),Z5668,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2808 63),Z6470,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7611 u122 122),(R u65 Z232 65)⟩,⟨Z1141,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1141,Z1141⟩,⟨Z2141,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6666,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4492,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z5329,Z1366,Z1366⟩,⟨Z2367,Z6016,Z2367,Z2367⟩,⟨(R u127 Z3259 127),Z6825,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4855,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5512 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6154,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3500,(R Z7015 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R (R Z7352 u94 94) u122 122),(R u1 Z44 1)⟩,⟨Z937,(R (R Z5148 u38 38) u102 102),Z937,Z937⟩,⟨(R Z1894 u38 38),(R (R Z5708 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z6512 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z281,Z4140,Z7648,Z281⟩,⟨(R u88 Z1218 88),(R Z5243 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2214 u44 44),(R Z5818 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6720 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z484,(R (R Z4609 u38 38) u102 102),Z484,Z484⟩,⟨Z1399,(R (R Z5354 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6051,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z6852,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z697,Z4901,Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5541,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 Z2662 52),Z6264,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3542,Z7069,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R Z7434 u94 94),(R u65 Z115 65)⟩,⟨Z1025,(R Z5173 u106 106),Z1025,Z1025⟩,⟨(R u104 Z2009 104),(R Z5737 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),Z6548,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4232 u84 84),(R (R Z7711 u94 94) u122 122),(R u79 Z334 79)⟩,⟨Z1260,(R Z5267 u84 84),Z1260,Z1260⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5865,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3191,Z6742,Z3191,Z3191⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4716,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u84 84),Z5378,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6088,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3327,Z6893,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),Z5075,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2718 49),Z6314,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3593,Z7105,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3845,(R Z7577 u122 122),(R Z165 u12 12)⟩,⟨Z1076,(R Z5195 u84 84),Z1076,Z1076⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5763,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2990,Z6595,Z2990,Z2990⟩⟩,⟨⟨(R u104 Z383 104),Z4384,(R Z7765 u122 122),(R u104 Z383 104)⟩,⟨Z1294,(R (R Z5294 u84 84) u106 106),Z1294,Z1294⟩,⟨Z2341,Z5972,Z2341,Z2341⟩,⟨(R (R Z3229 u94 94) u122 122),Z6789,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4779 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1499,Z5413,Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z6125 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z6970 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),Z5104,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5634 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2776 u38 38),Z6413,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3635,(R (R Z7127 u94 94) u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R Z7321 u94 94),(R u65 Z25 65)⟩,⟨(R u82 Z907 82),(R Z5131 u106 106),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u104 Z1845 104),(R (R Z5676 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2820 63),Z6487,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R Z7629 u122 122),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z5224 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R (R Z5803 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u52 Z3082 52),(R Z6672 u122 122),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4556 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z5333 u106 106),Z1375,Z1375⟩,⟨Z2377,(R Z6026 u122 122),Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R Z6830 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4862,Z671,Z671⟩,⟨Z1520,Z5522,Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z6162,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7033 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7358,(R u65 Z66 65)⟩,⟨Z961,Z5155,Z961,Z961⟩,⟨Z1913,Z5716,Z1913,Z1913⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6528 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z294,(R Z4164 u106 106),(R Z7677 u122 122),Z294⟩,⟨(R u88 Z1228 88),(R Z5248 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2223 108),Z5828,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3154 127),Z6725,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,(R (R Z4620 u38 38) u102 102),Z491,Z491⟩,⟨Z1407,Z5361,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6058 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6861,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,(R Z5060 u84 84),Z710,Z710⟩,⟨Z1619,Z5548,Z1619,Z1619⟩,⟨(R u52 Z2667 52),Z6288,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3559,Z7073,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z7445,(R u65 Z126 65)⟩,⟨Z1046,(R Z5177 u106 106),Z1046,Z1046⟩,⟨(R u104 Z2061 104),Z5749,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4251 u84 84),(R (R Z7732 u94 94) u122 122),(R u79 Z343 79)⟩,⟨Z1267,(R Z5273 u84 84),Z1267,Z1267⟩,⟨Z2316,Z5871,Z2316,Z2316⟩,⟨Z3197,Z6764,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z555 79),Z4756,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1455,(R (R Z5384 u38 38) u102 102),Z1455,Z1455⟩,⟨(R u49 Z2514 49),(R Z6099 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,Z6917,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5079 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5599 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3602,Z7109,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3854,(R Z7582 u94 94),(R u76 Z176 76)⟩,⟨Z1096,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1096,Z1096⟩,⟨Z2084,Z5779,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6600 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4420,(R Z7786 u122 122),(R u88 Z393 88)⟩,⟨Z1301,(R Z5303 u84 84),Z1301,Z1301⟩,⟨Z2345,(R Z5986 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z6807 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4790 u38 38) u102 102),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1504,(R (R Z5445 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6130,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3420,Z6980,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),(R Z5108 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1786,Z5649,Z1786,Z1786⟩,⟨Z2781,Z6420,Z2781,Z2781⟩,⟨Z3642,Z7133,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30377 ok30377)
