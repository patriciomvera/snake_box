import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s39001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 909820589391822890) (lf 57349)) (node (lf 10478164982626875768844) (lf 9150548910053085855760) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11585104751532957909034) (lf 7600959377255090946100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925349) (lf 111063492853834) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432583) (lf 3473785) (lf 108858631192646) (lf 84122371432583)) (node (lf 88255274378863047984037892) (lf 7896125281440327368728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113812943986823) (lf 8855365009061525962828) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960495) (lf 765686710423339016) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 109962102112296) (lf 11745222791) (lf 11745222791)) (node (lf 1351104630041640972) (lf 95660598984744) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132458688525) (lf 105012756545548) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712122552) (lf 909804095912099852) (lf 16712122552) (lf 16712122552))) (node (node (lf 1677910035) (lf 963880282359513160) (lf 1677910035) (lf 1677910035)) (node (lf 99517816152213) (lf 810743593928343596) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617969311018801217558) (lf 105014769614890) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3522845) (lf 7231952429390097743908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 882803391284674610) (lf 7158066364012550996100)) (node (lf 1319067) (lf 927825091356852248) (lf 1319067) (lf 1319067)) (node (lf 1581213) (lf 7527136373262611120182) (lf 1581213) (lf 1581213)) (node (lf 7852564549) (lf 14966227024) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033271307) (lf 89619861667856) (lf 5033271307) (lf 5033271307)) (node (lf 56628540137479) (lf 900805692213231644) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535120453641) (lf 860264503768612872) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792662138960) (lf 74773770665992) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520417976457) (lf 105564055535660) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040452239) (lf 1116988373152940072) (lf 16040452239) (lf 16040452239)) (node (lf 43435743043599) (lf 122605479329812) (lf 43435743043599) (lf 43435743043599)) (node (lf 135255903944894) (lf 738671709728833556) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1253401) (lf 6641512492847125954576) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 918834384642424876) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882073) (lf 1004418177570586674) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375401) (lf 909817291662245924) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 882806689014251576) (lf 10000375941)) (node (lf 2214830105) (lf 7527055291976643887128) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705568800) (lf 9150566947541339553850) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500754985) (lf 630578719991365640) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42333143965709) (lf 810737553325326360) (lf 42333143965709) (lf 42333143965709)) (node (lf 57728185999399) (lf 981870486713892892) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490503876) (lf 1004411577682149384) (lf 13490503876) (lf 13490503876)) (node (lf 1675405039932162148) (lf 6789140486433576091660) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013707411) (lf 963865988708352046) (lf 12013707411) (lf 12013707411)) (node (lf 30240126951443) (lf 1080963973643681832) (lf 30240126951443) (lf 30240126951443)) (node (lf 5436448841) (lf 105014366961700) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 828743703081713684) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 918813493921382416) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772715033) (lf 963882476215304236) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 1004418177973239864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506479) (lf 765703203097755686) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 101162855104568) (lf 13355835527)) (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 7896125307828606435400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 738665111585325064) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 819744752848519196) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 32438747488267) (lf 7600959364060951412764) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813212455051) (lf 860280996711710732) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577650871) (lf 801717705660317708) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 1080963977066709046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 981894675969933352) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1004413778718703654) (lf 14698569875) (lf 14698569875)) (node (lf 3490065) (lf 747687704271306788) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 7527136352371890192400) (lf 12550643867) (lf 12550643867)) (node (lf 106115288719513) (lf 7527172397661583638574) (lf 106115288719513) (lf 106115288719513)) (node (lf 8657805393) (lf 107764958036036) (lf 8657805393) (lf 8657805393)) (node (lf 3375425) (lf 91266445082662) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 93466273644586) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 7084252369413516525592) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550824091) (lf 9150485879449511854132) (lf 12550824091) (lf 12550824091)) (node (lf 1925351) (lf 122609103208522) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3219847) (lf 6174736464) (lf 110510650499205)) (node (lf 125356406513826) (lf 7896134288639582126104) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466157489772093634) (lf 9150548943038434689100) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 828737104132898824) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 119857706909736) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 105557411594280) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1004392886789505044) (lf 51132458639373) (lf 51132458639373)) (node (lf 1056891) (lf 76972793921548) (lf 1056891) (lf 1056891))) (node (node (lf 3691175955) (lf 927853684363739212) (lf 3691175955) (lf 3691175955)) (node (lf 12148056213) (lf 1116988373152940076) (lf 12148056213) (lf 12148056213)) (node (lf 118211661586583) (lf 122606955757610) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490079) (lf 828752497295687716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 97864320155698) (lf 2483101701)) (node (lf 1826977) (lf 1116976278524985368) (lf 1826977) (lf 1826977)) (node (lf 532543) (lf 8043681236124437119030) (lf 532543) (lf 532543)) (node (lf 1876133) (lf 12818546776) (lf 1876133) (lf 1876133))) (node (node (lf 10403029131) (lf 819744752043212816) (lf 10403029131) (lf 10403029131)) (node (lf 88859811120685952352403462) (lf 981870486713860124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 860277697908342792) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974511) (lf 74773770764296) (lf 1974511) (lf 1974511))) (node (node (lf 720655664502898824) (lf 113260637044780) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953444497) (lf 900818886352863272) (lf 12953444497) (lf 12953444497)) (node (lf 1071978770998051014) (lf 860280998322323492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1056881) (lf 765693307493105684) (lf 1056881) (lf 1056881))) (node (node (lf 48929945329673) (lf 7895891089861657165840) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 918836583665713196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 105015306682418) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 90167738761252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 891813888269008952) (lf 13221666949)) (node (lf 2214797329) (lf 6862999526919656341528) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 8855337980866691924032) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 6567707497755597504520) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 878307490654584856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112224777) (lf 7527055294175667142684) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490503816) (lf 122604673957896) (lf 13490503816) (lf 13490503816)) (node (lf 2023543) (lf 738667311682322444) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 819754099167117364) (lf 12013756563) (lf 12013756563)) (node (lf 63225878470707) (lf 1080966172666970152) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436416017) (lf 105014367027236) (lf 5436416017) (lf 5436416017)) (node (lf 3211529) (lf 81370035191828) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 1116971880478474256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 1080977167783411756) (lf 35737953542169) (lf 35737953542169)) (node (lf 122060489179290) (lf 122607895281720) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359031) (lf 7231952430489609371686) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 891820483728162884) (lf 7305658333200028598407)) (node (lf 1351843) (lf 7527136356769936703512) (lf 1351843) (lf 1351843)) (node (lf 15369576645) (lf 7896134315027861192776) (lf 15369576645) (lf 15369576645)) (node (lf 16175161549) (lf 6272640657369000624136) (lf 16175161549) (lf 16175161549))) (node (node (lf 1171471) (lf 918820090991108124) (lf 1171471) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 7600977378459460927516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509461643) (lf 882810539720867852) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528306077785) (lf 7305739392490930634764) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 927843788759089210) (lf 10537312403) (lf 10537312403)) (node (lf 29140480991253) (lf 963882476215304232) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 105014501244966) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3293461) (lf 7231889378995314442276) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 7896107262643771342864) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184565) (lf 8043744282121173909550) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585337443753263136) (lf 107764958167108) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3506497) (lf 6789203553321033809962) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 7231952437086679138354) (lf 1335429)) (node (lf 720662262378037388) (lf 83565836828696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953542837) (lf 8855355988668131672116) (lf 12953542837) (lf 12953542837)) (node (lf 1990891) (lf 122609640030288) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7785480272) (lf 7379382255801213173892)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8043744299713359953998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 882780299124572168) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 136352529055784) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11142328850567594852390) (lf 117653515894824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980237) (lf 882810540257738772) (lf 13758980237) (lf 13758980237)) (node (lf 974959) (lf 76973599326220) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 1117005968225271886) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 918833285130780716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1004403883919212594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227941) (lf 882795692287361060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 97863514947634) (lf 4630618117)) (node (lf 1826971) (lf 900803493190008856) (lf 1826971) (lf 1826971)) (node (lf 1581247) (lf 8855364996966898057270) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 12818743384) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 918823943845543952) (lf 13624270987) (lf 13624270987)) (node (lf 1035927981531652258) (lf 810733698323677212) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 1004396184519131144) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255332435) (lf 6272559594774731063308) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 136350381572140) (lf 3422724115) (lf 3422724115)) (node (lf 12886327440) (lf 981883680853491752) (lf 12886327440) (lf 12886327440)) (node (lf 8781650092016033906830) (lf 860288694903832612) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3187075) (lf 801722103438393364) (lf 3187075) (lf 3187075))) (node (node (lf 84626873552489231146975240) (lf 7379400270195359711248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 1080969471201902636) (lf 1515577) (lf 1515577)) (node (lf 67626206978131) (lf 882810542673657912) (lf 67626206978131) (lf 67626206978131)) (node (lf 3391789) (lf 90166933553188) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 909828286778523704) (lf 4764803079)) (node (lf 270353) (lf 7600869289869380583448) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 8855355995265201438784) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112709673787531) (lf 963877532842246168) (lf 112709673787531) (lf 112709673787531)) (node (lf 10920940896786378440712) (lf 9150395794262824747036) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 58829174317131) (lf 122604674056200) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130803) (lf 747674509326467084) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 981883685752750132) (lf 1220629) (lf 1220629)) (node (lf 133602945179827) (lf 927847081589604392) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 105014367158308) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 81371645837332) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635278472) (lf 927820693310373904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524279119897) (lf 1080983764853276716) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 891820491177246788) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 828753596807315494) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 909834883042984004) (lf 22541666230281)) (node (lf 1351717) (lf 9150449835259330035736) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 8043744296414825070664) (lf 15369543813) (lf 15369543813)) (node (lf 1974477) (lf 747672310303211528) (lf 1974477) (lf 1974477))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 5301723143) (lf 5301723143)) (node (lf 129204361715851) (lf 9150503880653881835548) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058123378647646346) (lf 909832137485139980) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 113643749955258445950943288) (lf 828739303424589836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537345173) (lf 918839888039215168) (lf 10537345173) (lf 10537345173)) (node (lf 64325255864357) (lf 963883575726948392) (lf 64325255864357) (lf 64325255864357)) (node (lf 14094467220) (lf 122606687518758) (lf 14094467220) (lf 14094467220)) (node (lf 3424537) (lf 765702103586127908) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 7600977371862391160848) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 7379517383576880857140) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 108864469598278) (lf 876647) (lf 876647)) (node (lf 3195205) (lf 7305739408983605051434) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 828760193877082162) (lf 1335431)) (node (lf 221207) (lf 837753097467265048) (lf 221207) (lf 221207)) (node (lf 1532085) (lf 9150548929844295155764) (lf 1532085) (lf 1532085)) (node (lf 1876069) (lf 14966030416) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 10939293740) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 30239321546759) (lf 783712100156768284) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259987013) (lf 9150666037728258162766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 891787498916200456) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512712200) (lf 98960543219756) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11745452175) (lf 819750793317302312) (lf 11745452175) (lf 11745452175)) (node (lf 44535523139655) (lf 105013293219860) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023647) (lf 6567779561946705330196) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 1117012567442522202) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 1080962874132037676) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 1004411580500721714) (lf 8120901719) (lf 8120901719)) (node (lf 3162407) (lf 891802892078989348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 7453367412465659838520) (lf 9463472261)) (node (lf 1564815) (lf 981868287690637336) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 7600959380553625829434) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 12818743400) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 107212584583192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31338833174565) (lf 900805692213264412) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1004403881100640264) (lf 57729796874249) (lf 57729796874249)) (node (lf 16309182643) (lf 666609717644263436) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 5570256915) (lf 5570256915)) (node (lf 131954281660560) (lf 864791188308672552) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843434569) (lf 891817740586237988) (lf 62127843434569) (lf 62127843434569)) (node (lf 3285391) (lf 828743700665794580) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107194376) (lf 79167790317584) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136309) (lf 963880277192015916) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694811) (lf 1004413779926663224) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359023) (lf 6789167522324991524902) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 101162855039032) (lf 10134560903)) (node (lf 10805780625) (lf 7084369463003828371480) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 7231862342004387381256) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479126669) (lf 89620666974236) (lf 112710479126669) (lf 112710479126669)) (node (lf 25841543503883) (lf 7527136358968959959068) (lf 25841543503883) (lf 25841543503883)) (node (lf 99740291179273090748661770) (lf 1004384090159480844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880279) (lf 6789167508031340363788) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 837769597188259894) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061901273753084066) (lf 1116998268757737512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 1004400584578973734) (lf 14698602707) (lf 14698602707)) (node (lf 3326221) (lf 6789149506826970382372) (lf 3326221) (lf 3326221))) (node (node (lf 6107144219) (lf 7600869285471334072336) (lf 6107144219) (lf 6107144219)) (node (lf 66524279021593) (lf 7600869301964008489006) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 107764957970500) (lf 1827023) (lf 1827023)) (node (lf 3473723) (lf 882796793409601574) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 107759119564868) (lf 79791760605864921497911300)) (node (lf 29139809902597) (lf 8043681219631762702360) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 7231889363602151653384) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 100066497314856) (lf 11745239183) (lf 11745239183)) (node (lf 1053937981793255562) (lf 9150548916650155622428) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132727140427) (lf 1004418175020449804) (lf 51132727140427) (lf 51132727140427)) (node (lf 113643749955257345633878072) (lf 882782498147827724) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12147990677) (lf 1080969474624847936) (lf 12147990677) (lf 12147990677)) (node (lf 101716973740197) (lf 1117010363385823272) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 882810541734133802) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375389) (lf 801730899531415588) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 9150503874056812068880) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1116998273120764056) (lf 7379562419573154644020) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 942187) (lf 122608834773062) (lf 942187) (lf 942187)) (node (lf 3342661) (lf 828755796099006506) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 93464394596394) (lf 155653)) (node (lf 86322065875085) (lf 9150666003643397701648) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751532957909018) (lf 7896107282434980642868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 122609103142986) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3506553) (lf 111056849076298) (lf 110510650499207)) (node (lf 88255274414891845003001860) (lf 8043699234030272217112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 9150512914241415659596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 801715508247674888) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 112161125400616) (lf 13892706439) (lf 13892706439)) (node (lf 164929764409380) (lf 98959536521256) (lf 164929764409380) (lf 164929764409380)) (node (lf 51132727140421) (lf 122604942589964) (lf 51132727140421) (lf 51132727140421)) (node (lf 2039992) (lf 909804096717406220) (lf 2039992) (lf 2039992))) (node (node (lf 1677910023) (lf 981894680869027912) (lf 1677910023) (lf 1677910023)) (node (lf 12416622757) (lf 819750793317302316) (lf 12416622757) (lf 12416622757)) (node (lf 12618104419557713788950) (lf 122606955659306) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3359007) (lf 7305739405685070168100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3244369) (lf 891810590539431986) (lf 1089541)) (node (lf 1319063) (lf 963853888912687128) (lf 1319063) (lf 1319063)) (node (lf 1482909) (lf 9150449851752004452406) (lf 1482909) (lf 1482909)) (node (lf 7852564517) (lf 122609640079442) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 89619861700624) (lf 2885804043) (lf 2885804043)) (node (lf 88859811120685952419553314) (lf 918820090991149084) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745223) (lf 1004379691844468744) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657395039200723024) (lf 74772965425160) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731940489) (lf 109962102112300) (lf 9731940489) (lf 9731940489)) (node (lf 96218744414351) (lf 819754091852234792) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551566) (lf 122605479362580) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8658034801) (lf 6272640663966070390804) (lf 8658034801) (lf 8658034801))) (node (node (lf 48929945346069) (lf 7379382255796850196496) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418967) (lf 927841584031383596) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 105015306551346) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 90165859713060) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 882806689819557944) (lf 11074117765)) (node (lf 2214830097) (lf 8043564126041450856472) (lf 2214830097) (lf 2214830097)) (node (lf 1581241) (lf 7527172407557188288576) (lf 1581241) (lf 1581241)) (node (lf 66528037642341) (lf 630578720528236552) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217707533) (lf 819744752580083736) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241161) (lf 1080949679992438812) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514207752328) (lf 909832137216704520) (lf 110514207752328) (lf 110514207752328)) (node (lf 13724918087124272316468) (lf 738667310071709708) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161191059) (lf 981880387217866798) (lf 14161191059) (lf 14161191059)) (node (lf 32439150206995) (lf 1116992771199516712) (lf 32439150206995) (lf 32439150206995)) (node (lf 7583965261) (lf 122606553006116) (lf 7583965261) (lf 7583965261)) (node (lf 3482023) (lf 81369766690836) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349909) (lf 927820693310341136) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136297) (lf 981896874993221676) (lf 66524279136297) (lf 66524279136297)) (node (lf 122060489244874) (lf 105015709204536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162419) (lf 765703203903062054) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 101162049830968) (lf 11208417415)) (node (lf 319523) (lf 7527109335172172431384) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 8043699260418551283784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 738665111853760520) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379338) (lf 837759151358033948) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 58827831894059) (lf 7896107269240841109532) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 1004400582834143244) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150697582724241866934) (lf 801717706465624076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931263069331460) (lf 1116992774085738550) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638579237) (lf 1080973869248479272) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 105014501179430) (lf 16309182611) (lf 16309182611)) (node (lf 3522833) (lf 747687705076613156) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 7600923328666862616592) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184567) (lf 7600959373956556062766) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241787937) (lf 122608700555332) (lf 6241787937) (lf 6241787937)) (node (lf 3408193) (lf 91265639841830) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 93465468403754) (lf 1106053)) (node (lf 10805813397) (lf 7379400274593406222360) (lf 10805813397) (lf 10805813397)) (node (lf 12550758555) (lf 7600977391653600460852) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 122609103241290) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3309947) (lf 6980042832) (lf 110511187370117)) (node (lf 125355399856260) (lf 8855364980474223640600) (lf 125355399856260) (lf 125355399856260)) (node (lf 7896134315035445444742) (lf 8855419052257054507084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 828737104401334280) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361898505) (lf 131952334995496) (lf 44531361898505) (lf 44531361898505)) (node (lf 25841409253391) (lf 109955994976296) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458444) (lf 1004393986301149204) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1056887) (lf 76973599227916) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 1080976071694614604) (lf 5838921751) (lf 5838921751)) (node (lf 828761849185206420) (lf 819754091852234796) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 105014769811498) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522847) (lf 828752497564123172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 97862709608498) (lf 4630585349)) (node (lf 1269911) (lf 810731499300421656) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 8855337975369133785142) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 14966030424) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 837759150552727568) (lf 11476770955) (lf 11476770955)) (node (lf 100617059360903) (lf 1080949679992406044) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990771) (lf 74774576168968) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 117658683621420) (lf 1204243) (lf 1204243)) (node (lf 16174817455) (lf 918833285130780712) (lf 16174817455) (lf 16174817455)) (node (lf 999912930287337614) (lf 1004396186398179364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969217) (lf 765693308298412052) (lf 8657969217) (lf 8657969217))) (node (node (lf 48932092846101) (lf 9150269686876188377104) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 1080966172666970156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495359512) (lf 97864320016434) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195179) (lf 90166128214052) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 891813889074315320) (lf 13221798021)) (node (lf 4362346521) (lf 7084360455804573614104) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 9150485886046581620800) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 666607517547266056) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81000834017446539126980612) (lf 900809545872900120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728185999369) (lf 7379508363183486566428) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490487432) (lf 1004418174752014344) (lf 13490487432) (lf 13490487432)) (node (lf 8121147479) (lf 738667312487628812) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 864790095440904244) (lf 14161240211) (lf 14161240211)) (node (lf 92487031301390908245950482) (lf 1116994970222805032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 122606553071652) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227913) (lf 81370840498196) (lf 3227913) (lf 3227913))) (node (node (lf 720660063086346376) (lf 810727101253910544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023605) (lf 1117005965339246636) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869901) (lf 105015709335608) (lf 6241869901) (lf 6241869901)) (node (lf 3424567) (lf 7305739406784581795878) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3482023) (lf 891820484265033796) (lf 1122313)) (node (lf 1368227) (lf 7600923333064909127704) (lf 1368227) (lf 1368227)) (node (lf 13490495621) (lf 8043708267617806041160) (lf 13490495621) (lf 13490495621)) (node (lf 1925325) (lf 6789149491433807593480) (lf 1925325) (lf 1925325))) (node (node (lf 3154255887) (lf 918823944650850332) (lf 3154255887) (lf 3154255887)) (node (lf 90068884532267569981440010) (lf 7896125283639350624284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456770) (lf 1004410478438940684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528306077753) (lf 7453313345080875483148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147925139) (lf 963872585778118714) (lf 12147925139) (lf 12147925139)) (node (lf 64324987412517) (lf 981896874993221672) (lf 64324987412517) (lf 64324987412517)) (node (lf 14161584277) (lf 122606687289382) (lf 14161584277) (lf 14161584277)) (node (lf 3326229) (lf 765702101975515172) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 8043681215233716191248) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280857) (lf 9150566940944269787182) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585337443484827680) (lf 107764958265412) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3522881) (lf 801734198334734378) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 7305739413381651562546) (lf 1597573)) (node (lf 270363) (lf 783709901133512728) (lf 270363) (lf 270363)) (node (lf 12953542813) (lf 9150503893848021368884) (lf 12953542813) (lf 12953542813)) (node (lf 1925283) (lf 12818514000) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3408255) (lf 6980075608) (lf 900799099506311300)) (node (lf 30239724216359) (lf 9150566928849641881624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 8855401038958056620110) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 882780299661443080) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389073414974177288) (lf 95668450738220) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11142328850567594852366) (lf 131948911886376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 1004410478975811604) (lf 13758931085) (lf 13758931085)) (node (lf 909375) (lf 76973599424524) (lf 909375) (lf 909375))) (node (node (lf 14429659287) (lf 1080981569252753494) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 927840484519739436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 882810542271004722) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260709) (lf 882795692824231972) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 97864320254002) (lf 2483200005)) (node (lf 1237135) (lf 918817891967926296) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 9150566945342316298294) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 14966227032) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 11476885643) (lf 11476885643)) (node (lf 1035923583015338118) (lf 819740897712635932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 860285394489851912) (lf 57729259970569) (lf 57729259970569)) (node (lf 7718199347) (lf 6789068428839538032652) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 136352529055788) (lf 5570207763) (lf 5570207763)) (node (lf 16107700398) (lf 1080962874132037672) (lf 16107700398) (lf 16107700398)) (node (lf 5436465229) (lf 1004403882979688484) (lf 5436465229) (lf 5436465229)) (node (lf 3219847) (lf 801722104512135188) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210772) (lf 7526974222785304559632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558581) (lf 1116998268757737516) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398278171) (lf 1004410481391730744) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440941) (lf 90167738859556) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617368583) (lf 3260771) (lf 101160975990840) (lf 2617368583)) (node (lf 532513) (lf 7896017195049270280216) (lf 532513) (lf 532513)) (node (lf 1630403) (lf 9150503900445091135552) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 6272631650169745866760) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479093899) (lf 1080953530968047640) (lf 112710479093899) (lf 112710479093899)) (node (lf 10920940896786378424328) (lf 7527091322972686172188) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 58829979623499) (lf 105012488110088) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 747674509863337996) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496403) (lf 1080962877555081268) (lf 15944596496403) (lf 15944596496403)) (node (lf 133603213615283) (lf 963875879145439272) (lf 133603213615283) (lf 133603213615283)) (node (lf 63228026216531) (lf 105014367256612) (lf 63228026216531) (lf 63228026216531)) (node (lf 3178765) (lf 81371645935636) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635262088) (lf 1080943082922672144) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35737953443865) (lf 1117012562409111596) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567303803656044572) (lf 1004411581708681284) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3359035) (lf 828753597075750950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 107758045757508) (lf 40133852274697)) (node (lf 29140078370853) (lf 7527172385566955733016) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 8855401035659521736776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876173) (lf 747672310840082440) (lf 1876173) (lf 1876173))) (node (node (lf 5301985295) (lf 10939105320) (lf 5301985295) (lf 5301985295)) (node (lf 129205167022219) (lf 8855364982673246896156) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058124478159274122) (lf 1004413776973873164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 113643749955258445950812216) (lf 828739304229896204) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876933) (lf 927847087293972544) (lf 10268876933) (lf 10268876933)) (node (lf 64325255864341) (lf 1080977167783411752) (lf 64325255864341) (lf 64325255864341)) (node (lf 14094467220) (lf 860285396771553322) (lf 14094467220) (lf 14094467220)) (node (lf 3473689) (lf 765702104391434276) (lf 3473689) (lf 3473689))) (node (node (lf 51129237069845) (lf 7896125277042280857616) (lf 51129237069845) (lf 51129237069845)) (node (lf 9150449853405433594008) (lf 9150404814656219037748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 942183) (lf 122608834707526) (lf 942183) (lf 942183)) (node (lf 3227973) (lf 7453313361573549899818) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 828760194145517618) (lf 1204363)) (node (lf 221199) (lf 864774695634141208) (lf 221199) (lf 221199)) (node (lf 1532061) (lf 9150566944242804670516) (lf 1532061) (lf 1532061)) (node (lf 7852597349) (lf 12818645072) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 95668450910254) (lf 1138699) (lf 1138699)) (node (lf 56628540153895) (lf 810733698323644444) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 9150566962934502342742) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856913489) (lf 891787499989942280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724190736521) (lf 100066497314860) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040452267) (lf 837765192095219752) (lf 16040452267) (lf 16040452267)) (node (lf 61028331806795) (lf 122605479264276) (lf 61028331806795) (lf 61028331806795)) (node (lf 2023615) (lf 6789140490831622602772) (lf 2023615) (lf 2023615))) (node (node (lf 14429642887) (lf 1117024659922944112) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669479) (lf 1116991671687872556) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 1004413779524010034) (lf 5973401625) (lf 5973401625)) (node (lf 3211559) (lf 891802893152731172) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 882806687403638840) (lf 10000343173)) (node (lf 1826959) (lf 1080947480969183256) (lf 1826959) (lf 1826959)) (node (lf 1441187619047669792) (lf 8043699252721969889338) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577781927) (lf 6051162634893771505672) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 89620398571544) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 918820090991181852) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 882810539452432392) (lf 57730333745161) (lf 57730333745161)) (node (lf 135256239390898) (lf 6125057699778824273932) (lf 135256239390898) (lf 135256239390898))) (node (node (lf 5570453523) (lf 864786796906020910) (lf 5570453523) (lf 5570453523)) (node (lf 16107700368) (lf 900819985864507432) (lf 16107700368) (lf 16107700368)) (node (lf 7583965263) (lf 1004411579561197604) (lf 7583965263) (lf 7583965263)) (node (lf 3293443) (lf 828743701202665492) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 810727101253877776) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 1080973869248479276) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696388745191374874) (lf 105015709139000) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3408175) (lf 765703201487142950) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 945857082723811384) (lf 11208302727)) (node (lf 12953329817) (lf 7379517368183718068248) (lf 12953329817) (lf 12953329817)) (node (lf 11953940561512800755778) (lf 9150566950839874437184) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1958123) (lf 7305649318299359805448) (lf 1958123) (lf 1958123))) (node (node (lf 112710479093893) (lf 89620667007004) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827026571307) (lf 7896071240443822080028) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233316286277107722) (lf 860277698176778252) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880247) (lf 765688909446594572) (lf 16577880247) (lf 16577880247))) (node (node (lf 29138736029701) (lf 900819991971561526) (lf 29138736029701) (lf 29138736029701)) (node (lf 8929043885775664726162) (lf 918844280247222312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1004403883113906214) (lf 16309215443) (lf 16309215443)) (node (lf 3375377) (lf 7231871364596804927524) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 8855247882485865283600) (lf 6107389979) (lf 6107389979)) (node (lf 106115288719541) (lf 8043591159733843034158) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241853521) (lf 122608700489796) (lf 6241853521) (lf 6241853521)) (node (lf 3506491) (lf 909818389563260966) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869319544422404) (lf 3375481) (lf 107759924871236) (lf 79791760605869319544422404)) (node (lf 55528894308389) (lf 8855337958876459368472) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 9150666034429723279432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 765686708812726280) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 102265520603176) (lf 13892722831) (lf 13892722831)) (node (lf 1053944578863022218) (lf 8855419025868775440412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388921869) (lf 105012756414476) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040054) (lf 882782498684698636) (lf 2040054) (lf 2040054))) (node (node (lf 12147925125) (lf 1116999922857476160) (lf 12147925125) (lf 12147925125)) (node (lf 101716973740181) (lf 1080983764853276712) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 1004410480452206634) (lf 65426915254343) (lf 65426915254343)) (node (lf 3391773) (lf 801730899799851044) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 7896134284241535614992) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1531963) (lf 7527136372163099492404) (lf 1531963) (lf 1531963)) (node (lf 942147) (lf 122608834805830) (lf 942147) (lf 942147)) (node (lf 3162439) (lf 828755796904312874) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 93464663031850) (lf 155655)) (node (lf 10537361557) (lf 702645107438092312) (lf 10537361557) (lf 10537361557)) (node (lf 11585104751532957843482) (lf 8043681235024925491252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370119) (lf 3539321) (lf 111057654382666) (lf 110511187370119)) (node (lf 88255274414894044026257412) (lf 8855355973274968883224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 8043744298613848326220) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 7231952413996934955016) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 113260637044776) (lf 13892968591) (lf 13892968591)) (node (lf 164929764409356) (lf 100059182366760) (lf 164929764409356) (lf 164929764409356)) (node (lf 44535388872717) (lf 122604942688268) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255135803) (lf 76971720179724) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 1080973872671359048) (lf 3691192343) (lf 3691192343)) (node (lf 12416622741) (lf 837765192095219756) (lf 12416622741) (lf 12416622741)) (node (lf 12618104419557713690646) (lf 105014769680426) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3440927) (lf 7453313358275015016484) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3162451) (lf 909824989048946738) (lf 872488965)) (node (lf 1319055) (lf 981868287690604568) (lf 1319055) (lf 1319055)) (node (lf 105565599989916) (lf 7527172402059630149686) (lf 105565599989916) (lf 105565599989916)) (node (lf 6778560549) (lf 122609640112210) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 783715955024183312) (lf 5033517067) (lf 5033517067)) (node (lf 88859811084653856798556166) (lf 927827290380107804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 860268901815189512) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132323209296) (lf 74773770731528) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10805715085) (lf 112161125400620) (lf 10805715085) (lf 10805715085)) (node (lf 131403384971407) (lf 837768490630152232) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920481182758518798) (lf 122605479559188) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1056889) (lf 747678907372978196) (lf 1056889) (lf 1056889))) (node (node (lf 48929945346057) (lf 7526956208386795044880) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 1080963973643681836) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973286937) (lf 122607492595762) (lf 5973286937) (lf 5973286937)) (node (lf 3457321) (lf 90166128148516) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 891813886658396216) (lf 13221601413)) (node (lf 4362346525) (lf 9150368770466037219352) (lf 4362346525) (lf 4362346525)) (node (lf 1581217) (lf 7600959383852160712768) (lf 1581217) (lf 1581217)) (node (lf 66527500738601) (lf 630578721601978376) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42334217805837) (lf 837759151089598488) (lf 42334217805837) (lf 42334217805837)) (node (lf 31338833158153) (lf 1116978477548273692) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514207752328) (lf 1004413776705437704) (lf 110514207752328) (lf 110514207752328)) (node (lf 1675403390463279156) (lf 738667310608580620) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 12013723795) (lf 12013723795)) (node (lf 63225878454323) (lf 864793387331960872) (lf 63225878454323) (lf 63225878454323)) (node (lf 5436448785) (lf 945860936114782244) (lf 5436448785) (lf 5436448785)) (node (lf 3383707) (lf 81370840432660) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 963849490866176016) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136281) (lf 1080976068271767596) (lf 66524279136281) (lf 66524279136281)) (node (lf 999919527894007962) (lf 122607895248952) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277107) (lf 6789203551122010554406) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 101162855137336) (lf 13355901063)) (node (lf 352291) (lf 9150422813661565763608) (lf 352291) (lf 352291)) (node (lf 13758963909) (lf 8855355999663247949896) (lf 13758963909) (lf 13758963909)) (node (lf 15772246187) (lf 738665112659066888) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 864780749122306076) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90067113590792198824411146) (lf 8855337961075482624028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221707) (lf 860288693293219852) (lf 120410282221707) (lf 120410282221707)) (node (lf 2039929) (lf 801717707270930444) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 864793393975787578) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579221) (lf 1117002666804314152) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 122606687223846) (lf 133605361377491) (lf 133605361377491)) (node (lf 3178773) (lf 747687705881919524) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 7527172381168909221904) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 8855337970971087274030) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585317652275527712) (lf 107764958068804) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3440961) (lf 91266445148198) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 93465468436522) (lf 1138821)) (node (lf 10805813389) (lf 7526974227183351070744) (lf 10805813389) (lf 10805813389)) (node (lf 102816351084699) (lf 7896125296833490157620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 111063493050442) (lf 1892547) (lf 1892547))) (node (node (lf 110511187435657) (lf 3416479) (lf 7785349200) (lf 110511187435657)) (node (lf 1026919682161262724) (lf 9150512885654113337368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 9150566957436944203852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 828737105206640648) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 136350381572136) (lf 18143082815497) (lf 18143082815497)) (node (lf 61026049810471) (lf 112155286667304) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980293) (lf 1004396185324437524) (lf 13758980293) (lf 13758980293)) (node (lf 1056879) (lf 76971988680716) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 981897979403911246) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 837768490630152236) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 122606955954218) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178789) (lf 828752498369429540) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 97863514914866) (lf 1409392645)) (node (lf 1269903) (lf 819738698689380376) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 9150485880549023481910) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 12818645080) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 864780748316999696) (lf 13624254603) (lf 13624254603)) (node (lf 127005875364007) (lf 1116978477548240924) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1004393985495842824) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679251) (lf 6051198665889813790732) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 119857706909740) (lf 1543675923) (lf 1543675923)) (node (lf 16174669969) (lf 927840484519739432) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998050958) (lf 860285396368900132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1056833) (lf 6789203541226405904404) (lf 1056833) (lf 1056833))) (node (node (lf 31338296188937) (lf 702640709391581200) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651826838) (lf 900825483422728236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 105015306780722) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 90166933520420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3539297) (lf 909828285704781880) (lf 1105927)) (node (lf 270361) (lf 7379508360984463310872) (lf 270361) (lf 270361)) (node (lf 614467) (lf 7600977398250670227520) (lf 614467) (lf 614467)) (node (lf 66527500509225) (lf 666607518621007880) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017453136196747268) (lf 918823944382414872) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10920724715757726105608) (lf 7527082315773431414812) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663051) (lf 105012487979016) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 6567788564747913576460) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 918833290969448500) (lf 14161436819) (lf 14161436819)) (node (lf 92487031319405306755432466) (lf 900825483422728232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583965201) (lf 105014367060004) (lf 7583965201) (lf 7583965201)) (node (lf 3260681) (lf 81371645804564) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635278484) (lf 900799095143497744) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339638497305) (lf 1080981565829988396) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869853) (lf 105015709433912) (lf 6241869853) (lf 6241869853)) (node (lf 3473719) (lf 7453313359374526644262) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 891820485338775620) (lf 22541129293831)) (node (lf 1400995) (lf 7896071238244798824472) (lf 1400995) (lf 1400995)) (node (lf 15369609413) (lf 8855365006862502707272) (lf 15369609413) (lf 15369609413)) (node (lf 1974501) (lf 7231871349203642138632) (lf 1974501) (lf 1974501))) (node (node (lf 5301739535) (lf 918820090991370268) (lf 5301739535) (lf 5301739535)) (node (lf 102816082649227) (lf 8043699236229295472668) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 891817738975625228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528305946681) (lf 828739302619283468) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86321931657349) (lf 1080966176089964602) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987412501) (lf 1080976068271767592) (lf 64324987412501) (lf 64324987412501)) (node (lf 1720516) (lf 105014501277734) (lf 1720516) (lf 1720516)) (node (lf 3375385) (lf 765702102512386084) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 8855337954478412857360) (lf 14698373275) (lf 14698373275)) (node (lf 136902151184537) (lf 6863008549512073887796) (lf 136902151184537) (lf 136902151184537)) (node (lf 843877) (lf 122608700784708) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 801734199945347114) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 7453313365971596410930) (lf 1138823)) (node (lf 270359) (lf 810731499300388888) (lf 270359) (lf 270359)) (node (lf 1581243) (lf 8855364995867386429492) (lf 1581243) (lf 1581243)) (node (lf 1990819) (lf 14965997648) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 3506559) (lf 7785381976) (lf 900803497552822404)) (node (lf 25841275035655) (lf 9150666008041444212760) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453701) (lf 9150548944137946316878) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040714415) (lf 882780300735184904) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728588) (lf 98959536521251) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11142328850567594819598) (lf 136347495268392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713499443340) (lf 1004411578487455764) (lf 112713499443340) (lf 112713499443340)) (node (lf 14093889000144529899582) (lf 6125057704176870785044) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 1117010366271782998) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 963869282075574316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 1004410480989077554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 882795693897973796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 97864320352306) (lf 4630683653)) (node (lf 1564823) (lf 927825091356885016) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 9150449853951027707962) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 14966128732) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 13624369291) (lf 13624369291)) (node (lf 1035927981061849222) (lf 837755296490553372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 1004400582565707784) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577880275) (lf 666609716033650700) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 810743601377476654) (lf 3422740499) (lf 3422740499)) (node (lf 16107552912) (lf 1116991671687872552) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434573) (lf 882810541331480612) (lf 62127843434573) (lf 62127843434573)) (node (lf 3252619) (lf 801722105317441556) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252196339615170568) (lf 7600761199080276983824) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 918844280247222316) (lf 31339772813353) (lf 31339772813353)) (node (lf 67626206978123) (lf 1004411580903374904) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457325) (lf 90167738957860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 101161244426296) (lf 4765048839)) (node (lf 10805813401) (lf 8855247886883911794712) (lf 10805813401) (lf 10805813401)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 6567779555349635563528) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 1116982327987077144) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 105012488208392) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 747674510937079820) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465171) (lf 1116991674574110772) (lf 29139004465171) (lf 29139004465171)) (node (lf 133603213631667) (lf 981890277923356712) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 122606553301028) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3244301) (lf 6272640672762163413028) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1116971880478507024) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 1117024657037197356) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 909834889686761540) (lf 1827035) (lf 1827035)) (node (lf 3391803) (lf 828753597881057318) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 107758314192964) (lf 40134926016521)) (node (lf 24741763391493) (lf 7600959361861928157208) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 131957100675276) (lf 747672311108517896) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 9731956875) (lf 95668450738216) (lf 9731956875) (lf 9731956875)) (node (lf 837765199679471754) (lf 9150512887853136592924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 105012756348940) (lf 1679437) (lf 1679437)) (node (lf 113643491687329514818043960) (lf 828739305035202572) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12147957909) (lf 963875884313002048) (lf 12147957909) (lf 12147957909)) (node (lf 64324987297813) (lf 1117005965339246632) (lf 64324987297813) (lf 64324987297813)) (node (lf 1605780) (lf 860288695306485802) (lf 1605780) (lf 1605780)) (node (lf 3490073) (lf 6789203550022498926628) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521677) (lf 8043699229632225706000) (lf 51129505521677) (lf 51129505521677)) (node (lf 1116994424628740248) (lf 7527109350565335220276) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 843843) (lf 1004418178912763974) (lf 843843) (lf 843843)) (node (lf 3260741) (lf 828755795293700138) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 828760194950823986) (lf 1335435)) (node (lf 188431) (lf 900803493189976088) (lf 188431) (lf 188431)) (node (lf 12953493661) (lf 9150666023434607001652) (lf 12953493661) (lf 12953493661)) (node (lf 7047258181) (lf 14966128720) (lf 7047258181) (lf 7047258181))) (node (node (lf 1812045835) (lf 117658683621443) (lf 1812045835) (lf 1812045835)) (node (lf 30239724199943) (lf 819740897712603164) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852103) (lf 9150666042126304673878) (lf 48933703852103) (lf 48933703852103)) (node (lf 70926084153425) (lf 909801898499457032) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9731956877) (lf 100060054863916) (lf 9731956877) (lf 9731956877)) (node (lf 11745419407) (lf 900815587817930792) (lf 11745419407) (lf 11745419407)) (node (lf 44535523106831) (lf 1004418175557320724) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958111) (lf 738671708118220820) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 684626310882066448) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669463) (lf 837769590141796396) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 105015306485810) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 909817290051633188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3244381) (lf 882806687940509752) (lf 11074084997)) (node (lf 8191210140627507527822) (lf 1116976278525018136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 9150512904345811009594) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 6124949611188743929864) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 107212584615960) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727112241189) (lf 927827290380140572) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1004410478170505224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528306159669) (lf 6272631652368769122316) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10134659219) (lf 918829992434565166) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 918834384642424872) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 909832139095752740) (lf 5436465169) (lf 5436465169)) (node (lf 3318163) (lf 828743701471100948) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 864770297587630096) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558553) (lf 1117002666804314156) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765696388745191309338) (lf 122607895183416) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3440943) (lf 765703202024013862) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 101161244491832) (lf 13355786375)) (node (lf 12953329809) (lf 7527091320773662916632) (lf 12953329809) (lf 12953329809)) (node (lf 11953832472922519257092) (lf 9150666030031676768320) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925323) (lf 7453223270889304653832) (lf 1925323) (lf 1925323))) (node (node (lf 702640716170477700) (lf 783715955829489692) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32438613270539) (lf 9150449837458353291292) (lf 32438613270539) (lf 32438613270539)) (node (lf 120410416455883) (lf 1004392886252634124) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781975) (lf 6789203536828359393292) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331474) (lf 927841589735833654) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8929061900174174208146) (lf 927851479636181032) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134419) (lf 1004410480183771174) (lf 14430134419) (lf 14430134419)) (node (lf 3408145) (lf 747687703466000420) (lf 3408145) (lf 3408145))) (node (node (lf 10537361555) (lf 9150395787665754980368) (lf 10537361555) (lf 10537361555)) (node (lf 101717107974297) (lf 9150395804158429397038) (lf 101717107974297) (lf 101717107974297)) (node (lf 8657805401) (lf 945863686705791044) (lf 8657805401) (lf 8657805401)) (node (lf 3522875) (lf 91265371340838) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 108857557385286) (lf 79791760605869320014209030)) (node (lf 88253503491431971867082756) (lf 9150485864056349065240) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393167559) (lf 7896134317226884448332) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 765686709349597192) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 105564055535656) (lf 11745222795) (lf 11745222795)) (node (lf 8633913991695749628042) (lf 9150566931048665137180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688581) (lf 122604942458892) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712122552) (lf 882782498953134092) (lf 16712122552) (lf 16712122552))) (node (node (lf 6641530511650192507012) (lf 918844286085726280) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170917) (lf 1117012562409111592) (lf 12148170917) (lf 12148170917)) (node (lf 48934106488855) (lf 891817740988891178) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 801730900605157412) (lf 3473693) (lf 3473693))) (node (node (lf 10478164982626875817996) (lf 8855364976076177129488) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 32439015923739) (lf 9150449850652492824628) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 108864469794886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 828755797709619242) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3424585) (lf 93465468338218) (lf 155659)) (node (lf 10537361549) (lf 702645107706527768) (lf 10537361549) (lf 10537361549)) (node (lf 12550824107) (lf 8855337974269622157364) (lf 12550824107) (lf 12550824107)) (node (lf 1876131) (lf 111063492919370) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432581) (lf 3187075) (lf 111057654448202) (lf 84122371432581)) (node (lf 98967120789636) (lf 9150503878454858579992) (lf 98967120789636) (lf 98967120789636)) (node (lf 118211393151111) (lf 8855401037858544992332) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 828737103596027912) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 117658683621416) (lf 1187857) (lf 1187857)) (node (lf 164929764360204) (lf 102258474057768) (lf 164929764360204) (lf 164929764360204)) (node (lf 51132727140365) (lf 860277698713649172) (lf 51132727140365) (lf 51132727140365)) (node (lf 13946292525157864652858) (lf 76971988615180) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 5838675991) (lf 1117002669690388552) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 918829986595848236) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 122606955724842) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3473695) (lf 828752496758816804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 97862441107506) (lf 1409359877)) (node (lf 1564833) (lf 1080947480969150488) (lf 1564833) (lf 1564833)) (node (lf 1564735) (lf 7600959378354602573878) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 122609640308818) (lf 1876165) (lf 1876165))) (node (node (lf 9597722763) (lf 810737552788455440) (lf 9597722763) (lf 9597722763)) (node (lf 88859811120682653817520134) (lf 963856087935942684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 1004384089891045384) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200673872) (lf 74774576037896) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10805715081) (lf 112155286855724) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959233624260750) (lf 864790088797028392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 1004393987374891044) (lf 113813078204559) (lf 113813078204559)) (node (lf 8658034753) (lf 6789167512429386874900) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 7600743184681767469072) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 1116992771199516716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 122607492628530) (lf 8120901657) (lf 8120901657)) (node (lf 3522857) (lf 90166933454884) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 891813887195267128) (lf 11074183301)) (node (lf 270365) (lf 6715425574329711493144) (lf 270365) (lf 270365)) (node (lf 12953526433) (lf 7896107289032050409536) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642313) (lf 6051198663690790535176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 80999653353768227677749252) (lf 864780748853870616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57728185999397) (lf 6715398554930970476572) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514207752328) (lf 105012487913480) (lf 110514207752328) (lf 110514207752328)) (node (lf 1675405039932047412) (lf 738667310877016076) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 14161207443) (lf 1116988376039227438) (lf 14161207443) (lf 14161207443)) (node (lf 32439284424723) (lf 900822184887795752) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583965257) (lf 1004418176631062564) (lf 7583965257) (lf 7583965257)) (node (lf 3178761) (lf 81371645739028) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 1080943082922639376) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953542185) (lf 1117004865827602476) (lf 35737953542185) (lf 35737953542185)) (node (lf 122060489244826) (lf 105015709237304) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326259) (lf 801732000922091558) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 101162855235640) (lf 13356032135)) (node (lf 417827) (lf 7379562404179991855128) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 9150503904843137646664) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974507) (lf 738665113464373256) (lf 1974507) (lf 1974507))) (node (node (lf 918820095555379332) (lf 900809546141335580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 9150485866255372320796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439435) (lf 1004403881369075724) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926621122665) (lf 7231952416195958210572) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876947) (lf 918836589504331834) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864371) (lf 927853678659469352) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361344659) (lf 1004418176765280294) (lf 133605361344659) (lf 133605361344659)) (node (lf 3277077) (lf 6789167521225479897124) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 7600959357463881646096) (lf 14698111123) (lf 14698111123)) (node (lf 106115288703129) (lf 8043699246124900122670) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585337443753328672) (lf 122608700588100) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3473729) (lf 91266445180966) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 93466273742890) (lf 1204357)) (node (lf 10537312397) (lf 9150287705672744402968) (lf 10537312397) (lf 10537312397)) (node (lf 855786745484361882) (lf 8043699249423435006004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 122609103437898) (lf 1892515) (lf 1892515))) (node (node (lf 684626317392527492) (lf 3359103) (lf 6980075600) (lf 684626317392527492)) (node (lf 1026919682161262724) (lf 8855401009271242670104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 9150666036628746534988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 7305793433487435923464) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 136347495456808) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142112669538808283150) (lf 113254932512808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 1004400583371014164) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007727) (lf 76972793987084) (lf 1007727) (lf 1007727))) (node (node (lf 10268893319) (lf 1080977171206242382) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 864790088797028396) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 860288695843356722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195173) (lf 828752499174735908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 97864320221234) (lf 2483134469)) (node (lf 1564827) (lf 864774695634173976) (lf 1564827) (lf 1564827)) (node (lf 516143) (lf 8855355989767643299894) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 14966128728) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 900799095143424016) (lf 11476787339) (lf 11476787339)) (node (lf 819750800901554310) (lf 783712100156801052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 860280996443275272) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679219) (lf 6124985642184786214924) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 131952334995500) (lf 1812111379) (lf 1812111379)) (node (lf 16174817425) (lf 963869282075574312) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998018190) (lf 1004400584444756004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 3162371) (lf 801722102901522452) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 702640709660016656) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 918839882200645676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 122607492825138) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375405) (lf 90167738826788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 909828285973217336) (lf 2617319431)) (node (lf 4362346513) (lf 7527082313574408159256) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 8043699256020504772672) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 666607519426314248) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 86321394720907) (lf 963859940656201752) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940888539839889416) (lf 8043591149838238384156) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 50033081294923) (lf 122604674023432) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986667575) (lf 6789149493632830849036) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 927840490224205876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617462112403) (lf 918839882200645672) (lf 100617462112403) (lf 100617462112403)) (node (lf 101553901283135817486237712) (lf 122606553104420) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 81370840530964) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 918813493921415184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279119913) (lf 1117010363385823276) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398229021) (lf 122607895478328) (lf 51133398229021) (lf 51133398229021)) (node (lf 3506487) (lf 828753596270444582) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666164743) (lf 3539313) (lf 909834882237677636) (lf 22541666164743)) (node (lf 1466531) (lf 8855301930079440338968) (lf 1466531) (lf 1466531)) (node (lf 13758931077) (lf 9150512912042392404040) (lf 13758931077) (lf 13758931077)) (node (lf 16175112397) (lf 7453232278088559411208) (lf 16175112397) (lf 16175112397))) (node (node (lf 5301723147) (lf 927831143905607708) (lf 5301723147) (lf 5301723147)) (node (lf 129205167055019) (lf 8855355975473992138780) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 1004411577950584844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500640313) (lf 828739303156154380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339658901) (lf 1116994973108994106) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 1117004865827602472) (lf 31339638464533) (lf 31339638464533)) (node (lf 1720468) (lf 122606687322150) (lf 1720468) (lf 1720468)) (node (lf 3408153) (lf 765702102780821540) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 9150485859658302554128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864792845495992472) (lf 7084369478396991160372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 876645) (lf 1004413780866187334) (lf 876645) (lf 876645)) (node (lf 3178821) (lf 7231952432688632627242) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 828760193340211250) (lf 1204359)) (node (lf 270351) (lf 819738698689347608) (lf 270351) (lf 270351)) (node (lf 12550840477) (lf 9150512901047276126260) (lf 12550840477) (lf 12550840477)) (node (lf 8929278100447367282850) (lf 12818546768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 3539327) (lf 7785480280) (lf 900803498022609030)) (node (lf 56628003282983) (lf 85764860084252) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964805) (lf 9150566958536455831630) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 891787498379329544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728584) (lf 98966985670700) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11745452199) (lf 810743593928343592) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 1004413777510744084) (lf 1695823) (lf 1695823)) (node (lf 2023663) (lf 6272631656766815633428) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 1080983768276009050) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 981883680853491756) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 891817741525762098) (lf 5973401673) (lf 5973401673)) (node (lf 3326245) (lf 891802891542118436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 7305793459875714990136) (lf 4630814725)) (node (lf 1826967) (lf 963853888912719896) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 7527172404258653405242) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 14966227036) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 89620398538776) (lf 13624500363) (lf 13624500363)) (node (lf 8486322024707295297670) (lf 864776894657429532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 860288693024784392) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577880243) (lf 666609716570521612) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 819750800632234030) (lf 3422773267) (lf 3422773267)) (node (lf 131954281660560) (lf 837769590141796392) (lf 131954281660560) (lf 131954281660560)) (node (lf 5436465225) (lf 1004410480049553444) (lf 5436465225) (lf 5436465225)) (node (lf 3260675) (lf 7453313349478921994260) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210760) (lf 9150287701274697891856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772813337) (lf 927851479636181036) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398212635) (lf 909832140437930040) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506477) (lf 6567806593440074252326) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 101162049732664) (lf 9597689991)) (node (lf 10805813393) (lf 9150395792063801491480) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 6789140484234552836104) (lf 8255266891) (lf 8255266891))) (node (node (lf 112709673787525) (lf 1116999920173121560) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438747504683) (lf 7379562406379015110684) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 122604674252808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 747674511742386188) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496389) (lf 1116999922052169780) (lf 15944596496389) (lf 15944596496389)) (node (lf 6863008549520194945170) (lf 1080969471201902632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668770955282) (lf 1004396186532397094) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 3293453) (lf 6567788577942053109796) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 7527082309176361648144) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 7527082325669036064814) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 3440955) (lf 828753598686363686) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 107759119499332) (lf 40134926082057)) (node (lf 55528357437477) (lf 7896107267041817853976) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834058006599) (lf 8855419050058031251528) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 747672311913824264) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 98966985670696) (lf 9731956871) (lf 9731956871)) (node (lf 1053944579064422562) (lf 8043744272225569259548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535388921925) (lf 122604942393356) (lf 44535388921925) (lf 44535388921925)) (node (lf 113643749955258445145505848) (lf 7453367388276404027404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 981890282822516800) (lf 10537312389) (lf 10537312389)) (node (lf 12416622771) (lf 1080981565829988392) (lf 12416622771) (lf 12416622771)) (node (lf 1761367) (lf 1004403883382341674) (lf 1761367) (lf 1761367)) (node (lf 3522841) (lf 801730898994544676) (lf 3522841) (lf 3522841))) (node (node (lf 51129237020685) (lf 8855355968876922372112) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116998273120780440) (lf 9150422829054728552500) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843811) (lf 108864469663814) (lf 843811) (lf 843811)) (node (lf 3293509) (lf 828755795830571050) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335443) (lf 3539279) (lf 828760195756130354) (lf 1335443)) (node (lf 10551816850932691550222) (lf 918817891967893528) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1581237) (lf 7379562420672666271798) (lf 1581237) (lf 1581237)) (node (lf 7047258149) (lf 12818743376) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 734172510832263184) (lf 2885787659) (lf 2885787659)) (node (lf 56628540203047) (lf 864776894657396764) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 122608700391487) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657395039200723048) (lf 74772696924168) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 102265520603180) (lf 9731956873) (lf 9731956873)) (node (lf 16040452263) (lf 918829986595848232) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 105013293285396) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958079) (lf 738671708655091732) (lf 1958079) (lf 1958079))) (node (node (lf 7896026202252887867526) (lf 684626311150501904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 864791188308672556) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 122607492530226) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326247) (lf 909817290856939556) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 882806688208945208) (lf 13221568645)) (node (lf 1318945) (lf 6641611576436974796824) (lf 1318945) (lf 1318945)) (node (lf 1441222253865320480) (lf 8043744288718243676218) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1108016365720617126) (lf 6789032397843495747592) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 783715955561054232) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833174537) (lf 963856087935975452) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 891817738707189768) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528306044981) (lf 6567779557548658819084) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10403094675) (lf 927837191689322542) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 963870381587218472) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434513) (lf 1004413778584485924) (lf 62127843434513) (lf 62127843434513)) (node (lf 3326211) (lf 828743702276407316) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 900799095143464976) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023607) (lf 927853678659469356) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388194831515674) (lf 945860937456959544) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457327) (lf 765703202292449318) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 101162049798200) (lf 11208351879)) (node (lf 864779649611399312) (lf 9150404799263056248856) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 97926681079912863791333380) (lf 7600977402648716738632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925291) (lf 738665111048454152) (lf 1925291) (lf 1925291))) (node (node (lf 7526974222789667537028) (lf 810737553593761820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 7527172387765978988572) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 1004393985764278284) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781943) (lf 801717704855011340) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 963870386754863158) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8929061901273685835922) (lf 963880277192015912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309248211) (lf 1004411579695415334) (lf 16309248211) (lf 16309248211)) (node (lf 3457297) (lf 747687704002871332) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 7527091316375616405520) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297269) (lf 8043600166933097791534) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241853473) (lf 1004418178778546244) (lf 6241853473) (lf 6241853473)) (node (lf 3350935) (lf 91265639776294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014209028) (lf 3449251) (lf 108858631127110) (lf 79791760605869320014209028)) (node (lf 88255274414894044227608610) (lf 7600977376260437671960) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127007486189767) (lf 8043708269816829296716) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 765686709618032648) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 107215269134376) (lf 13892706443) (lf 13892706443)) (node (lf 24741897609229) (lf 9150666010240467468316) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 122604942491660) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712122552) (lf 891789697402585100) (lf 16712122552) (lf 16712122552))) (node (node (lf 1237015) (lf 927851485340483656) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 1117024657037197352) (lf 12148170901) (lf 12148170901)) (node (lf 12618104419557713788998) (lf 1004411579963850794) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3490077) (lf 801730901410463780) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 9150512881256066826256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 7527172400960118521908) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892581) (lf 122608835002438) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 882798992432857130) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p39001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40f425985fb047e413422687fb21ba1464829480b8aa215b23a2c0670996123a39ac2630c620b0c02782a500f244f432845fb805600a489c903c847f08fc2249136847f44dc2fd811b1d12181430084b30e6a1fdc39e8795047e13c4314811b1d12418430c86070c063e2413082c9050614441b0837506d63bbc79d9019050205041ae84071fed08fe11f84dd02363a2425987350fe21ccc3a484591016046c74485111dde414c265810f0e8a01e2405c11b1d120b248944767905a22443b647458c0a17fc0268051223908fe82e85fb02363a2425984590c0a18042ff84ef20a6132c281856d0aea15442e0855902a2318411f804d00a2450a11fc45902363a2425987350fde1cc43fd84cb0a2e1fc439987490c0a17fc86e9047047e123c0c3806700f60b0c7e8423f82363a2430285ff1b8637148238581091e149c416806500ce1d1411e8fd10eda08fc16181b300f51cd630c84608bf7046c7448619015a3bbc0128627207a1124259846102363a240568eef004a02dc7fb912b0c321fdc39e87950c523e2422dc2c9213d046e89b90610ece1abc80c86ad20b617ec2fc811b0136006c00686190c0a180c6e18dc508b2417488f912708b61fbc398880b0e6a3bbc05680a9014e413426d85ad0ad215d4107837f027e064c89a4735a0a6141439a5133a1ce1fba88fc50909fa44ca3b3c7670c4e40f408d911f225b3bbc2829052a23f02b43d4d04d09fa41723b3c627207a11243148f8904c2046c04d8015001a186430285ff1b86371489391210fde1cc4405884f0e6a3bbc05680a9014e02ac8268ff70cb217f426c85170c5e411c24886270246023c0c9823d038215d239ac61920c2046c313903d224e44843fb873d0f2a1fcc39a87550c523e24130913b003600543038603228a41343b38ff7223e0a0c1b0836b225a40623b3c7f70e7a1e543f787310f5218a47c482610c4e40f404d80150c0e17fc14082ff0cb20af417387671fa14516130809b003600346e18dc5016e02d40588ff705fe033488a828503e23cec1b0911b02f944d60e0823ca243112422d476786120aca08dd061226a18a47c48767023644da3b3c6070c0a0dd41b58f3b203200ec0a080208237046c3ca873d0fee18a47c480370892186489084608237046c27a86291f1200dc13091350c320a0c142911f1fee0bfc77787398072048c070411b8c523e2401b844904c244d48308619023600e401d8eef1e760dd488c87f70e7a1e5488a828305fe447c7fb411b8c523e2401b8261226a418430c86070c0a008423187f50fee1ce439e87670f2a046c7fb911f05060dd48a2411b806e451c0958dc31b8a0bfc777811b02463cec06e8375229307c40b0514784c20a1488a914586d63cec0a0901888c711242315143891e411a8a0c1a102bd44fe12a81cc82370484107813d0236037289ad135227718a43138f89006e40f289ad1350c4e40f489d9128a27b0c24083869906690486106812101b944ee02d8fd104c6016402b80170016418430c86070c06370c6e282bd05060d841ba836b1e7640641ae840708123fdc11e82810382082c09f8eeea27318ac7c4513580ba411c89a91378c4e40f289ac7950e7a1fdc22586190932118288fc6070bfe0af488f5133a09a02b477751318e7221cc362512f8dc206741d5512d880e0d72895c2ff225318a47c45127a242417a892c4ab20bd448e40588870fdd44862559052a23f3f4418b82b2a23b123482342818062099417f86250501446e0e081bb04794466310803508c5445e0998160a22b188c1ba8284a2271b840ce8590a223091c10f85e70f062244420510f82c244363c9910b90c61d9a884c80b110e1d4a883c04508e544160c386cb036e1bdc881c7751096220a880c6f721ff1f24448887a813302ac06e40978132002c04b50fb88aa43ea87ed0fd038605f287ec13d047a06f40be50fb8cca02dc27750f981560c5c17c413f82fa006c09e812501b904f609f813d047943de3e1888710e1438e8718798851709a40118629051543d634a852ca1e7176434a8530a1e3019401050efa17e08f23cfc5d90a591d063a0879e900720fc40150ed8e2a1a9444790eb91222192874c8871015439e39887faa1cb1fec871c88710b1438644387a88ffb1ff440650df832608f2648c5af0af23242414c739105143763178478a1b7194c86cc73310b5435e32985f30d811f1639c87c48ffb1ccc3fe50d584d20e1c14347ad901e21e441347ab89b21eac3d6481184d20a1a3d5c73d10211e6e3cd88890f55434e2218424a1a31ed4435877ca19f09a414550cd910e1e62147c269051d432e126854500e243262f490c782324316423875f90d61d7a861c25701aa0842860c1970336008285fc199032a008285ec18f031a008285dc1e30b8d42e603382b4a16f175426e852c887f10a421f47438bd2211c3a188690d4542d61bd90b382820d6a858c0bf022142be85783cb07660f1c5a150afa15e308c1da8b58a15f0ee41e78b38a15b42b485783d107722962857d0ad18460edc53850ad87960ecc1e48a5e864709ac19182f4a15742ac81f84ff209d42ae2808509207142a6543859b1911429e0ef81e309e1429630d86eb0d81428e24c84b3095e3a62850c39707e5427e1308280a13b15344f2509b8a8a27b284cc05f00c608f222ec44908b9) (ReplayFast.packedGroup 6 0x10ac20244d7889a135a26dc44d09b5155e2278556a38f09b48e351c18baa47028ddc25323754676135919c8f57175c3d5404384d2010a8bac25122e947be396844089db115427651638d72458a89cc4552271446622491188ff710ac3fd514788aa451a30cc44b0c311d262288748a20f114488351378baa44da8f6c04721a90c9e21b8326851309a414445318bb214c217ac26d05e90be613682f885ef09b417b447388a211ca2e1c5d50b8513ce22a84f289d7115427550b584de42d2295c5d90a5514a62ec85288a5f176429743a9886a0ea21d6c43507590ebe21a83ae881f10cc20742b584d60ad2158c26b05610ade13582b685f709b417d4323815e0c8a1abc26f06ad0d6e137835a8ad3115c2b442af84d60aba247c453091d16562eb85948b27175c2c945918bae16421d3c435074d0eae21a83aa86bf09bc1af435984de0d621aec26f06b90bf613682fc8923114c248448d88a61232244c4530911122e229848a89df115427744f188aa13c22c6c5d70b19163e2eb858ea3d71a2485b45c78baa171a2e2c5d50b8917262ea85c8a14f115485351bd88a646f28f4c629223d46261369188809709a402551138bae444a39ec26f0e7944be21a912ea3cf06cc8f1c8450ee321fc3b84bf382fe06440c991e317e547962ed8f86a3c730643678394a3c305c40e542b38c7a0aca8efc1d9183547762cd8c18a3b700d423047a390fe1e8a8ecc0711cad475e0c991ab039520c642588308f9721fc3e551d580be08f28e9d0f7069547468e586c2a39f00d48e6c6c308c2472e3b48874a39304c48be51c7863202bc17c51c5850e21d28e1c6670cda185a8e0c1eb0b8d46fe02d8067098d46f6033863d0921040608080fd004111862248460a3771cb42f3515b8a86456a8ccd1bb233228741de8b3aa3330f4c8cc51bb94ce307c1e08b4ca373064c8d651b784d200f48ce91b58bfe433a8d9c1eb01ea08f23c0c247109a07ec3f68780a353094c8d446858d0e1a1430b51b1886a06441d348ff908a21f643f887c9193232447f8a1b077e285a47fc3d7078a2ce2464c3d907860f5452c48b9919222e41eb88fe91930f641ea88c8a347016c01d808ea2f70c5c17b462b8c5645ea8bec449006a057c8be84609847308c8d151af88ae11442b851ad8bae1b742418592a357175c85c919d0dba164a4bdc7992336185a488c91112f60f4c46b51a98e5a179c894843ea34f00f402d808e9847308c1e983bd1685308e5ac83c11845469611482370391468e52f8a29077629c28d0d19b2339467e00b808ea33b016c15a519b8c7618dc390434b84ce0d2a8ccca5b0776299a8cbc629219d465631780512327194c03d919190be1d3e41f874ea31f09640e8518d875a06440cc8094a1d703ac216867f0e52153489d86a50f7343ac3dc518b81d60c528c4c665016e0bea8c3c61d0ca50b96132809f05c94616349868f0c2d460e4f28adf017e2ed28c0d18120f2129c83551818966126c8404eb79d6e06bc0d48eb29d6f3bbc0d38eb6a2ff12cc30e8460a0e3141c28284fb20e142b6856917f23022fbc1eb8bf2a3030ef41e28bfca2ff42b452b8a47077e292a3d5c1930b210ba622686590f560ba23fbc2210456072a174c265014a0ba23b4c83f0fed0a36110822b03a1012e315804b05190a1e41f87688087010c1434735889214240fb91190e6a45f63fc876b8fbe1daa8bdc04b219d42e631e90b8a2f319fc21780eb062545de33f86a2a2eb1ca42a685e8a2e743843c651718f861d928b7c4530bb2175c248516d8352057a8b5c327016204142775169814a0b9a3e1c8870f85459e1348387008e0a328b2c2590a5b03ec09441d3a1ea14b407d8338839f073c11181d2a2c705342b44393885a0e4a11fc23f0fe111062148440a2c300ac22f515f88a601840828490856709ac033831f056513b605684eca2bb175c860802103ba08f28adc54d0a7627c28acc7e122af22443dc5155844e08e4094515390861dee446877aa2a3096c8a7c19303a142ce36690b2a29b1ca433e85250d4a039e875881481c7038c00680e6a29709ac1595147815a13ba85cc26b2171451610d8114a28707642de513d8cfe1a9289dc67f05260c5287ac5d9020a43d289cc0ad09e144de2af85c6a26b094c220912b8bd244a63f488499096212288fc043219d447621683bb0883094c22050b3885a0a4c33f8315043a0e52610c2590252072c0568041027a008242dc19104b60f840e847fb8e0a076c20147998d0a1c823a4c04908e51d1602580470ae91cf635c814d06b51cd61b6813102c11cce1e983c118411cc630f82828c3318cc02a847a8c0b0aec84f85fb80f20a063c7823f91121d2208dd05f0c32181c301906102363a242fd823f209a11343148f8904c20b241408fd10c62013c313903d096644743988799054e0e34302828306c20dd41b58f3b21664062302c4b30f1e1ccc3a4885b0e690a06313811b1d1218a47c482c904c217ec83086190c0e180c81e86050e7a0a0c1b0837506d63cec80c814106ba0d6c203819d1fee0a047778041041e05f40e882590ce6039a39ec11b1d1240f425985fb047e413422686190e79181608d86050bfe1d143fd473d8f2a1cf43fb84608ff7046c744903d096617ec11f904d089a186488e87310ff544763f784608ff7046c744904700a2)) (q (ReplayFast.packedGroup 6 0x1cb421f478793ba091c60e854d0f0d201e39484dd0b92170c11685591832165c2f58845108e201c43484bd0d4a11d433b85308f0f1e1c918cc1709ba43d419a478793ba03b45cd833b017e105412d8443022a2fdc3ae875f0856075c3bd878703f205fc0a881cca45f00f4147522da1a22b442e88c130ce2434456885d11826173460d86731ed22cd460e920b181248b4917522585123e9a905c08d22ff119426550d195a2091c90589dd22fe46ac5fe841521a22e6c5fb8c1d017e075c8f5d17523bf454c0fe517f95a2482c4ee917f1826091c29e854d182e30748688bfd0e5a10fc3f4877f17360cc405f810503fa47ac8ef521d8e5e1d940af50d1882a0cac5cd8bf717ba02fc0eb82d703fa4344180517f848e151406091ab17fa10545fb81d703fa1df43bd875f108645fc08a520b95a2091c59a9233243a302491291ab17fa0cbc1948c1d17ba192c394920b227948966048547246148765688f6904b2091c0468b9b244a46ac90e8bfd01761054197832902522fdc60e8bdd01d20b5c394867f062617a442487c0a44b2b441238f692466023412c922517fa1cb421f87e90efe19c41238c1d066614ec07c8c17025243d405d84dd23be07f2919cc1315a2091c5cd80c5243a150c60e832f060e2ff43d8872d0fc610fa90ec247243a2ff48d5c72d225610fa865c1cf03220fc2863c0ed0a453da656890c70ba2304c59a8f6913ba295c1238b9b017e19c41838c1d0f6e15343b091aaa18f2cd45688a571ed227748658c1300e2091c5cd80bf218e48c63388c1ca3971d7c08b50cb80e2091c2a280c121960464396875d17fa1dec20a81fd03ae2fda7b4ca5715a22cd47b491cb0ba217346098c1b245a19c43398c1d245f0a243258fa6a45b151c29b8c1d182e48ae07d91eaa453485435251cb8b4a2cd456891cb182646a49128bfca44f21a435251cb8b4a091c2a085e5108621343bd87eb23962ff4910c41517362fdc062920f83ae07f28e5c72d241d3da652b8ad1166a302491085d10b9a304c60d86710cd619cc60e82891ed22ff41fc842507a607b47c385c90a76137460b4f69973630246098465082a0ca45fb82f717ba0b5c7b48f730c4244848e586c6a443295c5688b35244247ce52b8b35244a2ff41fc83d323e63e2a912cb9b082a0ca45fb8bdd05ae19ac33982f705123dba911c0ad01c94886609921f973603148ee921d17fa1cb41e98894a43b091c20a832f17ee30740eb8729243707f48a985e8a3bb14cc2a18c17183a03ec344832f0a5e2ff423e91dd235148663f5886ea42f1cbc3f7476f8ef61dba90ad2090bd5484e3ba87e8a4234654049520f87a61102906c67d0d49482e2f49209909221b23b1c763022d481e40a875aa40b1a0c18a5203822e48063b186a4a3ff04648fec75f0ef947ee41487f4a3f308cc0e851f7a2ea47d68628116a3cb0f4c8f28f88a3e7012c408803d099547c60c381b2a3af18a414451b390a621028d5c071017e04628d0c0af016e1e7a864c2510a8a030c864519580ae016411e518d8e761e22863c54d218e45d28c5c21f10a945fe8ba80eb183a0cac5ee517b822a1a8c3b1c76310dd45b6344852ea2d7005404751698c4247328b0c25523c145360698020a26b11f42c9511d81da045a88ac03d102144160a686b906b9308622a8c2092f709ac4bd413f808204fa86bc61b21ad43e613591d6a1bb10d48c650b3894e4652858c26b2341074e2ec81d2984711548b54911878642ca302c0290c0923262d09104917309ac8d54897804e45b244ac4292269224e29d914c9123090c858488f8baa46ca446c02b22fd0ba605282e8911722e4488488984d645ea443c42f231521fe4648c2290f311248b04735806a1cd2439c65922d121ae22590dc909700cc88a473184c21cc241fc72d2239048601c812090771b4c37d47ed84da43e213ec26104f90c4e217831285d7099417542e784ca0b9a23dc44b08f50e562168394854f098c15342a384c60a8a152c26305490aa613182a8862b10bc18a430f885e0c3a26cc44d09b10e462168390880310ac2004311885e0c42141c261050509fe130827e850b0984142434d84ce0d3221ec429087910ee214843a88bf112422f4555889e155223cc44b08f11e163f687848fd71fb43f547dd8fda1f723e8c7ed0fa11e9e3f687a68eef1fb43bb47638fda1d8a10fc84b043d1dfe425877e903b212c40e47df909620ea3b0c84b0ec11dd6425877480131f7c00447978fbe1e5a3acc7df0eb11d463ef87508f8f1f7c3e3473b907e1cea3abc83f0ead21a64358868903721ac40d480990d620223dfc86b0f7d1ed643587b48f4b21ac3d2482f90fe20ba403c87f100d20e644688389027223440947d5911a1f523d8c88d0f61214e44888528e7f224439f4837912220da416c8911059205644888148fa722443e947c991221f22431c86310e520f643c883c904721e4411480f90f2203a3aac8790ea920864448820909f221c427472f910e1cba412c88710491c5644b871490af224c38a4855912a1c52429c88f0e291c1e44587068bfb214c2fe485190a217f2427c84f0bf91e2e42b85fc8f1321542fe421f8f12087a3c3c787043d1e163c5821e8f071e1410f473f8f06087a004c73f00111cee39d80088e6f1cdc004472f8e5e00221ffc42b07fd100e2158402880b) (q (ReplayFast.packedGroup 6 0x498e023828ea4c3194c92fd0d90f1d4976357884ea4b71fa492cc8490bd5495e075867f22f549560758114a48b1c5c193522d808e072290fc84710d21d7c420915701d619fc89e88870586045a8fec65f05ed437e2eb90dea3bb093c06189569013202442351ab82da0594010517985ae1012863c82f0b09430e0398116a177078c9184e7f84a646aa610d2150d45306e2f591e3036d036e06d81770421302605f8c088b571cac2d54c198f2e1fe260bc0730b4a0464609d0c50bd5302607582d7022a45e45fed1570eb52fde38284cf0b792fce21e9213036d2f7685f83ac8ebb091c2a680bf22ea1d745cdc84704361d7c08a4b358d9e062c2c24ad18a9a46aa52bc1910755277633e90c692af10fc91c81148b57488490c86a283a716ac33881d292ab076c382840483a716ac0e98b3512ae25546098ad10842106c5fe84290e5a094c916923318121f943f487cb10921d845cd91ab0bd6172c60d85d52176078c2ac85c91832166c52b825502e2084405d80ad17ba27741988119022a10dc16282bb01d22fca5eec255011a430c9224b9b84a648cc3f187b1245a30245cd8bf7166a151429989dd182e0cb434480fb0a5e1e7c5ee847f0902462416b914b1842141c1824c218a8a27749168c0923ba295c0468e7f05763efa568cc130b562b4412385d1184246ac5fe8415065e0cac5cd8bf713ba2f7406281d701d607f48fe81149843304c56885d10b562cd44ab89550a8215142998c0913ba305c90f832f0bb21a2407d852f0f3e295c212847f0902096404684331842199c8e1852d045644dc89c525388ca130a925c1db0b79491685e81caa47f089411981caa47706441d6520b88fe185a8f9c05b229545168a281fca3d7061c0db515d83c61722877c63d091d307611681288b57074c60e91f30b56108420d8bfd0e56094c21f87e90fc221248ab833b17fa094c60e872b17362fdc4ab895501b2095c91d8129066610dc87785eb23d630242d2859714ae30640b88087010245740ef8210a3d7095c06c812917fa2cd44ab8955011a020c0448a5707f20f4c2cd8eed18320bfc232915d1fea02dc28a50ef886e095c06c812912ae25542a3853b1812305c04180890bb21a5487a852f2312138419380212172077487745ab966a30748f981d315a216ac5fe82450e5648843f487e70ec221a48f591ab0b9a306c90589dd248a48fc60b524581da19f408b82c90d49482e56885ab17fa2cd460e824523e647ac8d585cd183648843f388690e56482c604864b0d4a44f433e924b17b9482e60e91f30b562ff43958ad1244209148f591ab0b9a306c3f488490bd6482c52b84250b3607b460c85590b8d47ae5688bfd24421fa43bf85470a76302460b91eb0b9a306c91fc4dd0b9207b421251eb95a22ff412291eb03aa076460d923189ba17228f5c1fb22cb05444034835811a4592403c4650ae91a9e32586a08b572b4459a8c1d23e6074c20a8b9b17ee09d40eb8729048e48fc35389dd017e1d742e68c1b0b56302432580750232201c92245ab983a2fdc0eb89dd173602fc3ae85cd183610ac24985ab24611d7612391ea8b57091c39480ed0cfa04543ad875d0ebe205439f877b108e14940fc85eb034604b42be85ab02be1dac41a46a7983a2cd40e98b9b082a2fdc39486a71812192c221832920ae2f7415c867f05ae44f43dc83108d4f2cd40e98c1d23e62e6c20a8bf7048e1ca40eb92530b9a306c232920b14ae1a9c42485eb0b363064928c5590ad91a9e3539250a4a7091c39481d70bd2210c424877b03fa0bfc928523f983a47cc568895712aa153429d89dd182e03ec91f85cd18361374339879f0b861a44346855f0c2d48fe5cd841517ee2cd40e98c1d23e62b442a689dd0a76305c35385471812091c39481d712ae255492888490efe179c0fd923f0652295c22181ab1ff219ac17b52518f821f6c43684050e1e0ca434f8bdd057a0c42927c25502e20842926c4e10171492e60b924989ba43d2923c06b08ea130a922cc170ec219f443686a4a4871374920c1ed0b9148fe04691650886035c06890bd231d48f623e852aa3cb11f429787170b251a9e16b91e48d431a9c38686a0a44b091c2f45221848a1e1a8f9cc13183a074c59a87290a8647cc568842117fa10a4129923323561f943f487e70b961f2c4248869183617ac35186a70baa42ec0f185590cfa19fc16382bd1832305c5ee859b086e041452b825517e72fcc11e51f3848e17442f491ab10862ff43bd9220a3cb0ca45ee47878e5610fa0e9c1d3182619c43c3842106761e1c21081d31826106c5fb825701b219c45fe8253166a2e6c396843f0fc2455c60e923b0252479460485470c9619cc91251e5966a2ff4046808914ae0fe48f9881123c948ee07480f917ba19fc16b8312a4731d843f441d38f0e10845fe8b9b08362fdc3968253087e1f8c3d8923705ae2f740e989dd01860c1a0e9c32d03a548de129872d087e1f8c91ac7b10605074e12b8bfd173648b460482530e5a10fc3f388690fc61ec44ab8955183a0ccc2a1843723560c1c35185cb017619dc33e8c1b182e175485d81e30a5a074c2b091950112139c010522d84a61cb421f87e9109215042f591ab0b2e172c60c8c1b21a3175c2ac90ba9ed310fc18387b50fcd1e1e5688f6921a217442e68c13183648b43388786a467) (ReplayFast.packedGroup 6 0x1e543c7874f21b201ec32981a10dca42b41f98db0a77f0d849d993bf1a5a4f0c9de8d30a7870d9c6a953bf86c24efc9e18363277a37329e2c2c919a94f0e9d98daca7834c9c65953bf86c24ecc1b583711b1e4ef621a8431266d4eee3c790d9268d365e9db8d96a77300dc3e253b7886610d421b93b7055d1f163e28282a76f005c1af860b05614ed602881a700f54ece2198435086e0d641ab860b002e0ada9d7d3af1ba24ec625393a8a75f4de49d1c49909664e8a9d6c0ab05f94eae04f80caa7534c9c65d53a7a6f210d421b82af05624c9c02680150c1232fc66184ef0932145c43553a5a6f210d421b862d0c5e0adc02d8cbea7474c9c65f53a1a64e32ba9cfc7c5213d4cce03c93330ca14e7621984372737199405b82fca73300a41b58730a6eb358c9ba8437086a17fc158529fa53e194a9cbd25f0ca14e5692c92ed15014e4e0058472a723196426c538f8052009c68352598aee16648544e17a4b21f3a68cce1703ee34629bfc4c90e914dd66b1937f26e94df630d836d26f9155623d8555105320a4400538d8c3e4984398538b8b962a4a9c4c61b0ca621749c3c8630d812806500859b13550a06140909ea70b10d438d8431270142ce30d86e921654e0e079821ea7031bec1fb510d82620da4886537f886a10dc00582aea6fb1abc9b6537b8e761e529bad37508e54de621a84370c7a019c15b5377a6ee4de471886eb1c594de637786ed1c714dde6e18dcb0dd237329bac43521724c9c2644d6d8c12005415b4d698cba44e26b1cd631ada176c6b4537380ba123a9b8c0a50cb2136a9b7d1310f254db637486c2a6d7108c55b536983420fda9b3c433086a4d960a686b906bd4d8e01f8472a6c309f49afc75501954d762898472a6b7048c198534b886610dc9a5535997660ef45d35357886610dc8fe5355a38a057a9a9c20f08494d46021934f8866089c1178431269d1e4604f80cc8eab1d543c8534f842210929a6c6e903a54d2e05582f4a21b057c8868730a693129c317805108f54d1e24c862f230d4c0601b9300a68b1acc09d8554a68706ac0af533da67a0a0a9a0c8630d854cfe142933d8d864cee4318792a67310cc21a835906ae180c007828ea66f4cb41f853358d5e1b0a999c1070d320ce2998d0c526114cbe99783bb0782292a997ca15077a2c9a996c71b0df54cae37d83f0a65305d40e65327886a10dc992c05b055d4c162d09304a6471f243f049ed8e56255e127895693cf27b42a6853b13cd27b64f6853d18d94c8601b91211832427a1c8c6cd067e0ee41c8531f9e7241641ba8f86a63b064c0e5531b895e461a98cc029058a188c1b8931780f60a041415315809e00ac03d823f08b943c611e814721e14c4e0f685c6a62303d407b802083bb077c0ee930f810e02040104891912248e691c843ca61b172c267853321054c2e3969308a4f7094429e927aa61309442a485eaa60f1b3c0c58394a60b061c981c6cb0b05215e3ea8856a603189423052ffa17e00841a783aaa5cf4b9c2a3853b18dd4bf62a3853715e54bee29d8ae4a5f3091c0ec85cd23bf477c2f352ef878a4bba979c3c5030a1b341ca4a77a5e629da906c64924194bce2d292f28b2b06742ca4c1b849a306a97bc24d036d29de97a8c750b4e29da97ac5990b3629f2979c5a30b2e2a42978c6cb0de54bbe0c292e8a5db169c85441478296051c11e52eb94ae06441bf81cca5d31c9412685a7183527fe2a2853313fd078621981e104794a1e0818689250d478612a914d23c1036e06d92bd00414b9e63d85371931431e0c586cf218e1f92947c2f90d1a4a3a501d2e7140614f464c52e78a9a14ec4ff52e58d2a041429752e383be493607f924ca55f062c95752e185ae255296fc25324670b5c38281db2466101496ec7d50fc54b6e05592d8a52f4a5c22f52d98cbe0be296bd15906254b561299232a4971c1492552d385ae0c143d787b522ae1f9c189870d087d4b4629985450a82279a967d2cf1406150c4fc52cf8a8a1534647520b89ba48c433985c3045a157c335920b0a5549be429926ea28b090c3b0877f22891cde39482510e6d4b360b381730041068e12881170eb61d7c39f8847034617aa965c03901b94b262ac8590a3ff47fc0fc52c5a58a079c1ab52c7809e0a9a962c73d0b8d4b0e0ac824103f54b063ba87cea57f06541d3481b9036211a95ec1dd02d2084295dc33f0ff54ae619f8402a56f05041ab52b5833a164a959c1930b254536115818f031a493c06d914ca563087408b52af8d9e0e4a956c4e503d61722955c01702f91dbe3b781f8a2f7090c05f917aa553431c40c52a783ce08f2952c5c9045a1e7a951c04101b94a860c99134a53f4364428529d8ab2444a94dc0cb25331d643fc52978ca64a5686c87f0a52700ec8ca8020a5231dc43f2843ca51f19943cf528da1721322945c56b09954a264178844a50f120429752858ce20cea941cea11cbe0af473852818ce2038a92ad0c524a920e641c8842a4ff10fc0fe927d8efe1fa293dc0ed02291f1660c84608e6f19f4076917a830720b442085ea8303060c0c0834b0f8a1cda93cc1dd03be008293bc185036d49d611e839f064d039e0738522902f20e440b52738bd6478c0dc527188ea1492937c8650d4549b640a8522a4d71b643905269899e1a0c29152678d6e1c82932c6830625)))) (q (q (ReplayFast.packedGroup 6 0x32fe65f8d6299c3358c09b93c1276e358a661d3751af932fe9ba8d80826f498409b85131ac64c9c8aa9368995f1e140358d6326ea2f8c93084f526f233b467093df27ba143467a8cf10a3202949dd4ca180f246443284785a4c232fc2898d2c826f358c65781370f0a328465fcd6326ea193c17f93a08f0b193c65781371ac64dd423d8be30c3e36a4654447b99d20bfc6bc4137995e34043278be30c3e09846b19379084e32fc03582c9213e1e343ca878f21ce1d3c3b490d9195237446748d39236a112c31793cd279611ec03c86530492061c3978109026e04ec3c28833260932fe6808cbf1a02193c5f1861f24c213d46b193790f2a1da466193a91ac5330e9d1845e997f193c5f1861f04e2358c9df8284995f358c9938d011b16358c9ba864f17c6187c93084f526f24e9c22f87ef21d236a465f8caf0a22330c66380a50cb2146426c4da98ff21e5c6b18d010c9e2f8c13882c9277e1cc26c5cd6326ea193c5f1827124c213d49bc8dd11af24c9c65d8511277e0b246ea8dd90e62029432c851927c21e32680c64f1ac600dc01780291a5a34049d44d2d9942358a680c51324c130e66b18be30c9e00a49d2802f006e000493093791a02374467485111baa30e46ec4d019ac62f8c3278029274a00bc000926126f2144c2868ced19ea30e46784ca1a64e328261cc49f0a3211e25f1cd63264e358c9bc8dfd0c9e09c493084330e3e08e411784370862334c0148d011a5a144c28893bf1bd217242988e0d27a6386c2628ca90a322f8c6358c4518721fe4129879724660a12696c64f04e2498428993409a03334c6808d2d0bde36a2696cd01279e193c669802904e249846b18d2d27c6362c32c8e0d0a1a4efc6f48285183232a29e7c64f1ac60bfc9ba8d8a9b53358c9bc8dfd00a2193c138926109ea17b49a0850d1c363834250851901421ff423c4d2d9a02193c66980291ac634b414293b71b520dac71c4d2d9ac64de46fe926109ea1e343ca90e90ed232a46f4850d1c36383428c80a109b132a6327802924c213d49ed845e8c9f358c99393cf0c9e34b4654802519b54f3e69693cf0c9e49849e885131a694f963178650a7c74dd46b153e1a1d213629efcca1094e33b29eecca100a233b269cccbb00a23742327c64f24c213d46b19379086610d421b82af05624c9c02680150c120bf46968d511a7232a46948d35094e144c66d809f0a1a350469e85192777196443587fd8ffa13628daccbb094e3742696d1b51ac5193e6b1864f236a3542327cd63236a10dc6b1843505620abc316804d0c3a498427a9379264e4e9c22f87f121b210c465493bb1a624f7434c864f0dca0fc41b08d2ca7bb10dc2188332a7771fc486c87f90ea210d421882cb277601ec8c383d716714f6e6b1937927a54e3e37283f6994b00cc9c78ca4a7b30a0c9ebcc1908bd4f4e24d84ad1be14f4601b802b19514f2e04f80a11af24e746ea53c58056118411f8078a4c3358c8da92609007200c3c453bd8dca4732400d13110014eee165802b0ff21fc43a890d900f60f148c353b18ea201ea9d7c3c507ae2e7a8dac435086e0abc0058435086e46d415853a7893212cc65f5375886610d421b8d6d85ee35b417a5261a6ea49849a0d3410c3e187469a53419bd218946a85261a6ea358c930932726814da621b843106614d069bc8dfd1bd2334c24d8239086a10dc21882af05620054304833322da13bc70d84c51c1a146427b8c5ea4c3358c9ba9341277a4efc9b48d6326ea49843729379086a10dc99382b10c5a4f4c9e28037275d49863729379086a10dc99382b1276e18b49d38dd11976364c16484a724c24e629d3d379006e4e9c9d7c28327761e3c65f90d90966461a9b4cd6326ea4d049de93bf275e4da42248037274e0a0c3ca8769111a4efc9a093bd274e4c9c01b82830f2a1da49bc8cbf093211829d3c037089209842198435086e0b2415782b1264e4edc9d2800b002a182465982fd0d5e32bc9d8878d21ce213c32c93a6a76310cc21b82fd195e0a1417f8ca1084603929b4d3751ac64f446b1937526d24f2c14153699ac64de49ba8dd10c5e1e3c86c9369276219429b4c78f21b2358c9bc93751ba218bc21a84370d324da432984a71976016c15b93d58bfe182433a53698f2a1d3c6b193791ba210d421886eb0c8e36c49938cbb00524da49e653af9ac64dd49bc93af1ac64dd49a093bf27a600dc23087f90f2e0a0c164932719a94f4e9ba8deaa7a30b249d453cfa64e358a9e5c02927514f0e219843502820d7a881d103036545de8bb87b9110d4d069de93bf1a6a35449a093c2a79319748a353c3a6f234e424c8d2da76e4f2469681a102ea4f0a9e4c435086221fc1fb8d30a6834de469c8d5109321b949938ca9276e00ac69684611aa61fd43579340a77b4efc9de93c8a65f4cbc59153c99aa2354c99681d30dd235229e1d1c91a0d4ef69df9379277a37f46e88449006e4c9c9e48cbea77b10d421b843127864f2c71c93bd279e0684157932707e201346698dcb09364c629e7c435086242b41f98dcaa77b1c6c9de86fca7971c6c9e586fb279d4eee01b93bb05054f3e21a843107e14f36028807aa79700dc225871b0dfa074c99393c919aa1bac65b53c985920a0c3ca876911194f1e01981a7058a4c5a9e1cde9275218bc21a8431059200a425380510506) (q (ReplayFast.packedGroup 6 0x15348ba92090d49215e382885725754ce610a85eaa5fb1cac2205227a44e1f9a850c5a31c5e333c25c8e149a07016c8de803b038a130404a4381a75a33f468193390c3a1c6468286fb0dd242841b08cf9239a00dc1c08cdc99f3175c2ea86ab0d5a33e41c3c1430ad10e061b093390c3a0e1c1c08ce719c64e8c35792fd0d86218c42e50a1a672187422481d321424bf442f876908c2223401b8ca3222a3372850d3a319ce4e9466e82bd05920dac66f8ca319c6110c0e290a0a75b33f468193390c3a1c6466c803508c21fd43f8886321b2341437d86e925fa4e8c67393ad03a60dd49d28cdca75b1ba41b086c6870f0d841c3837919b2341467180350d5e374423053a988ae458a9d3c38d06954e96314838305114e8e16382cb19ba328c9d0c03d232d4dd622183f2a6df33bc8de8cdea4c718a493153698c524d6e1c49262a6a317542ec93478cba13aa99cc5d70bb2124c2598499194633bc999c05d09154bf630e85d70bb24d1c67791bd19be18c432984930966122c02e8ca2a5f7023419d52618d96061c39383d7087a1f943b8882f10fa06dc2c284a70ded43be03390ee95c34bf497d8ae0a2e304c4357836d02be45c41a65233a52a19428fdc4af0c3a46d637782c10ca530761108c1c9403169c50051778c364db2898c3fb05f5446602a82a49cab1ba4360464f814214043274e499c920dac1b68e469c9339241ba8e549c1b1ac435984029c03197c6ec4dfd8c220bea6f8d31309e5376620382fa9bab197c33a4da98cba13ba09cc66509e102762278139013a1cba6cbc62f094e014423c48298aae20a44354d69872e0ad26b1c631258d354e31784a70ca5165637085949a9b1224248805d0995351601b82849a7b47ec2314d2d9a5238b42558e129a5312bc2548e1a99c3189401b8ce085370af46f4429984c60a6414d918c9a0f091493f4cf182761acc2ab4ce1826e10dc2188283057a33c41984cdb8fd622123d6c34d0f8e1e2a3c2c7270879028e0f8842480a7098c051805300111dae3a087f889b71e146b18d530f0a358c66d84db269634a226dc7851ac634d46968cdb1b2e1eb4219843506be04ac9b38d450d5a136c3c293671ac635143568d2d19b6365c1b08d350f5a4f0c6838433086a0d7c007812b003600d469e8c390b5a155c415876b19c134f669e8d4d0fea446427b8d409a9b00d48858ce182c207c407247ada6ce35143568361089218446708d291ad2136c3628871104a155c2d691391a7a19646d444db89ea14446a68d3d014a19642d785570f5a136a6b4d3671a8a1ab41b080031ad2374689887f49ad318446a286ad06c2112423184f50d8a21c46708d29045e36a432c8d3d0b8e35a26d4c13704c6213c3188d509b2f4d9c21984351b174adc2b94d639ae6358a6c0c379267135f686682a49ae710cc21a8381256d358e1be93509a731b0c8e281609a5b34b430d86211bd134b66f5861d1c711e163c286250c4637aa68cc00f00360382680c01501c133d63ca876908c532a6007801b01c91e163c28ca89987330c1414cf1826e0aec0918cd299871ab49b747858f0a37a421a8433256e0dec1b08137086e10c401b8cf110ee1e5c14182b919864d6c6724cf1886a10cc95b93c31c721aac1b086c499c310cc21b93ac998704dc15c82bb196d1e1609b8433086a0af43c2803719524f0c95b86ab06c20dec39887950f261da443184610956387c6dd8cbf8dd61b0a657c6ad0d8932a69b385728f0b10cc21a878506c24adc6f583751a211e169b38ddd089e33a409b8631057a098c2198435086e1e141ab92b706b204ac00d8d110d56184401982fd0e6235e43c68825109e155c32c85ad1baa30e62888d688f0b04dc15e87850e6200cc5f1c37f1a211e166748785197610dc218935a8f0b1e3c86c87950e9e04dc31882bd086e10c402780291bb212e49994137826e1e12327c5af09b504de09b8be30c9e358c1649327276e32ca3c2c64f1ac630e4654803700521e149d44ca99ac630e49ba81370c9e2f8c30f926109ea4de465f8ca91afa35cc24f93b306c21cc43c687950f1e439c3a7876921b2117c67687851af132a665f8c390c9e0bfc9308ca90a2632ba654c64f17c6187c138926109ea358c9df87310f1a1e543c790e70e9e1da486c8ca9275212ac22f4ca98c9e2f8c30f8d6326f233b46548dd0997f358c61c9375026e193c5f1861f24c213d46ce8d8127660bfc1b08cf50e62144c99387951bb2331c3b484b308bd30e609b864f17c6187c93084f51ac64de421a8437197e330c6f88d9d27660d8413f878d0f2a439c3ab876918723384663805b056e182c9e18cf11bb2126422f4cf189ea144c67a8d190f213386661864f17c6187c6b181371b3a4ecc1b0827f0f1a439c61c878f21b21e543b4874f21c24de46f8862f197e098493084a700a232a4328865308f201e46ec87230cfa14348bb88731c01330e3278be30c3e330c6708029213e1e343ca878f21ce1d3c86c8cec99c3193c5f1861f04e2358c6708c39100a1e5c9df827e99c32f8c661849f0c5e193c30f926109ea358c84f87950f1e1da486c845f0ca21a649d492611ac610dc2188513264e455419b4cc3826e358c9bc8d96997f193c5f1861f1ac64de46708029213e1e343ca878f21ce1d3c86c8cbf198633b625c862f00a2194403c853f08f1) (ReplayFast.packedGroup 6 0x17540fa85d90cba13cc04d93510a1a00bc70e861f0bae344c6f380cd0eae1e5484f845b058e0af465e8db31a063572066c4f5005e0334065854d0ce217542e68bd0a82f05040be54158a324ffaa09d29508c150462598878a78b18c402782c30549116e30f845aa70f187c84f52f58c3a42a294fc389102147c636086e91a9546ee0e2808ea1ab197c17d50a988be428625784ab1c29377e32c884e9a9b18c43178ca79a4e46f469d4c9f895e473263ac2530e5a10f489491ba9827110c19d49998bae17649c9848a8dcf1ba494f45f98bae176424984b30916017465341f5817608a411881f51a46345c10885f90ae9193e2eb85d90c6218bc68591bd1a2917e62808d251c3a1c6469086fb0dd2147c2fc855508ca30ca2fcc4bb0946329c9f68d148aab1734573451f8bae175464d8c8d0b2e119463c41f58aaa147c2fc81f50a0215ac70e87190df61b9c2b585d7133216bc609864f08ca42a40b88c338b9a2bc2609c4bb0946332c9f68df49333175c2ea8c8d193611942cb864e8dcf14042ea85d91c4616bc6468c9708ca31e429b8e1483eb155428f85f90a0215ac70e85d70baa21444cc86e90dce388c2d78c1303ea30cc6428c750bd530ce2ea85d918fe14646198df898eb17540fa83b1108a1dc463a91f1150531d62ea81c5199e4da45b582c91a9507d60fa824d15da05c45414c33817608ec11485d527da333c70a8129021e27d2609c5af017608ec11485d50bb211946098c6b270e37e49f68ccf1c2a04a408789ea9827387485093ed1bf2127c70a49999c66389c2d785d70baa16642d18c7108ca3212428c8510dd61ba46e248519c661bbc6e745f98bf23822327c5d70baa31e463a92f50b9a05c457345f98bb6380a2eec5d70bb218c43178d61237a37ba2bec53d01da094460981168af7175c2ec86310c5e14866ae91bd1ba5147e2aa8e1d0bae1c642ec86fb0bf2375c6f68de30dd2147c2908d5d0afa16bc2bd8ddf0926128c1c38dd30c1612222becd5d1bc608dc2eb87190baa326c4cc856d0b36458c5498d95075e0714619838f1b6515ee31882630dd2186c22685af1bbe0e1c32786ab0c06214442790d910e2194c36182bd06c215ea290cded1bc61ba430d844d0bae17542ec91bd1ba618bc29085af1bbe115c8b183871b2a193c355860304ce213c43886c306c20dac2bdd22f1a6d148611b85d70e32175464d89990ada166c8b183871526182c0e283ab2339147e70e8ded1bc61ba4050844d193e1c6437d85d70baa176465e8025097635346ae91bd1ba6131c6378c7918ea148428f85df0bba16dc2da857d0af6462a6a6cde3097637b4374861b0bae175413186310586013c329885910ba433439788631ac615b422b9163070e365435583410d8517e638c86fb0aaa387430e8031279e1fbc3fc90e70f2e35342fc86eb0dd23714a0890d5199e0b0c02790a1278a043c70a50d5a1aa352c15e873106d64fbc6d250d580764352a08ce1d0bae17646b591bd09824f746b58e09281e333c6cb93878a3238522fcd3870bf14f762eb85d91ad646f46fc4d4d9c3a3534318862f15e9353670e8e33095e00c430e93cf0fde1fe43a890e70e321bec2fc86ef1b9e15b41c3860b0c06353423a93dd1ae2459c6aa84c10b4e503c66b82c92799503e01d81c52813016c04a53dd8b3218626a6c5d70bb235346ff53878c3a17cc318862f15ea00c49c393ce992b35649b4836b1a4d2bd62eb85d91ae246f46ff45f98a1200c430e84490176175c2ea94091c1e38cc9e787ef21d217e42b6845722c636bc133884f0c9e1454646464f8bae176426a8c950b9a166c57a817127b90e1e2eb85d5070d17e62eb85d50bf21aac32783871c4d5026018861d279e1fd443194090ad950360a0835ca81318742eb85d5028615a4405c6ab0d81155670e85d70baa382c71b861b0aaa50246f3880b1c4a115c8b181431b4e38ac2b486af095e1ba430191cd06c20dac1448d4e9017382c70e8e370aaa202ca04ce1d1c6e186c38c856b1c4a1bec71586e9281212ec251940b99a24fb46fd5409a80e175c2ec94090af237ec8de93ed1ade334402782c30ca6217c3a7859b00f550262eb85d50bb2326c63a8c9508ca133c6444555a80e00040018031004a379c668856b27da38947158dfb0d5a15e42518554a80f175c2ec86310c5e50166b791bd1bf5500e30f802f050933c62d78cf0a80307148d14d458c4a35128cfc00f233d38be32e84f29c3b38747174e358a7631ca2a9c553109d387670e8e34a7ff01543198478a7fb169c64a53fb849a1c942f393f991fe1bda9c3d3870fe94fde4178782a7eb180417d53f380ba45ba9d8d3b10f154fb62eb85d927d94fc656685cd181d4fbe9e9856ca7db017425f848aa7d713fc23153e98d5e1b129f3c463183235129f1c5d50bb202dc33284f2a7c3005406e53dd8bb24f729efc5330a762a12078ca7f0a862a2a077c0ef01e21cba9eec599151938762ed8e1ca7b708a41189263008608429e9c5d70baa4ea29e8c5cd15054f3e2848462a7870aec98a53c182621abc3118033277f057c8e2d1c50d894eee2ea8a930b9a108c50753b79526173450753b382e20732932c0f324c94eb69d48572a5af03cc34192d6a74702340e549fb8bae17649d189f30a6627ea9d1c5d70bb214f42a28c7ca44f489c21e51758e52))) (q (ReplayFast.packedGroup 6 0x18c457a86e9121e1c6437d85dd08aa05d466f45dd993e18bc3188af50dd2243c38c86fb0bba18b40a88cad19bf4eeca034cad846e08a40e583dd27da46746af4c9f8bba18bc318862d193e337c0a881a9195a15c464a93ed19f3357c677c05b1ad1337e318862f15ea243c2ee838508a92a4637485ed0be62a4264fc62f0c622bd437485ed0be6175c2ea845722c632b468a84551a9a15ac64f4cad8c5e18c457a86e90bda17cc36188710f8618b40d48c9511ae15ec9f68d5f1b32467409893a691af1ba42f685f3095e473a2eec6310c5e337c65885f711ae34546a682c7019a154c9ee85ed0be61f142bd92950bba2bd4656887110ee20943cb82830006155c2d794068f8b00dc25787c499bf235c68a8d4d08aa18c431785f727ba1bbc2f685f30ad62bd464fc57b152300dc64f48d78c6218bc2fb93dd0dde1c6438082370bae08a42ea85d902a206ac0e688d7152204cc0988cb122c6332e6cc91bd1ab12a4611b822902a20734317863127ba17dc0d587190e021bbc2eb8a910b2e29f42ea8a930bda45f42bd846524b2172ca034cc1a6aa4db2658c5d70bb2359c8de8df4995b17b42f98cbe992b175c2ec8cc1237a32b2487c62f0c621c6437d934d27b91e2e22a80cd0aa61c641b083710bee1e2c6af839708864caa3c5c0410bae1764244916f002a0174107890e8bef175c2ec8db5237a356a2fac5d518721154020804d06f6345470e82370bae1c642ec8af50c3617d432f80ab070a083c07285130bee46f469383af1ab232546ae86af088600dc9de83f08bef1fb46af45f59c3a2bd430d84551a2a175c2ec85f7237a17d469d8def1b3235fc130844d0d5e19643c587970132048c66045f79c3a345457a84550e32349c6ac836b0df64f741c2934c8beb186c2eb85d9237a34ec6f78d991afe098422686af0cb21e2c3cb80992802330204cc2c9273101361bd84551a2a033470e85d50c5a17dc2fa85ed0c6218bc6a68af50aa630e42ee8cb11abe35648b7804d00ba1b9c656802927321e343ca874f0ed201e408380991aae0294397813b1ace15ac230857a81330104107809899634a14118840f070a083c86945538bae17649b7437b819a38742eb85d90aa618c4317936f1c3a154c318862f15ea18b4695845506f605042eb87190bb20104107817d038a1bec6588d5f091245bc00a890fa2fe03922a9ce1d1a5611541bd8141019a154c6828041121e35c48f882bd0baa30e470793d31c4e113c30f82610342071466b8029009e01ec3a390cd054a358c184838d216a4b6c3558ddf1b19243e2ea8c391c1e4f4c713844f0082387430f826106f605041488397121e2bd485a8d8d0c161aac32c820f233a213c0be8cd70e8e068416480292799154e69584550e32154c1cb90b50c16467437d8cb188aa0e5c85a86030bb2175c8de93d3196215b4289937e996311540668e1d194633bc1648029199606846584ccb86f64dd2658d0b319f9243e1cb90b50c221fb22a9cd2b08aa033470e871919f206840e286fb19be1b9c6ec8552901743343a346e7857a0b2465645538baa30e470e861f04c24f4c2a98d671ac2355c6b5844f0d5a196437345538baa30e40e281a11c3a187c13093d30aa61ba46c38e091c46333c22686590d5a00a402793b08aa707149e98e1d0bae1754329885910ba4334431880b071a358c1518b1516f22df44878cb119960b6c2a9480b901642d266fc61f19be33f465182bd0dd2464a67ccd2b08aa0dec22a935d08aa033470e8cf919be0af467e86e927114d760a09317808247c6107817c9a5734540668e1d19ba35546a68d2b1bb3197c0558dd89a9b175c2ec8d4c9a57175461c8d3f1a561964132861b27a6351c356844f109e21c48f852858cbe1fb28c9c029009e464a68bc5d70bb24cca689c123011d34363a888049a17013c98b4a538b32169c5294cd98af2326a1c0c38119d517f60e28123234511560668e1d19b217f424984551a26193e313804526b917f669292850baa033466c8c391a2e113470e8d151a12187c130864f1a36342c6898627008a144c68685fd10c639546904d0d8baa033466c8c391a2e195432c8d0d01560be433a931b865a0382685d2850baa30e468b844d0c3e0984327803709ee117c3f787f9109e1e5c32a86591a1a02ac17d8d0b05060dac2038d0e9a170af43f68d0a89e717542ec80ad09e54a562ea85d90a1e13b2942c5d70baa1ab43578d1d2752343a854d0e70c3135ee1e48d77a52206ca68ac0cd26d247a466c41f582761acc3d640cd8baa17640fa80cd0cba13cc0068d151aee4da46a14d778baa176432e84f3001a465c6a785db1a9534568cb8d089a074a548c34605895e4c6c94a845e8bf3013c30244558bf2126468a40cd805e387430f81f527c617542ec93510cba13d428684f3001a026c00a80cd05fe34346bd8d8321521fe43ac879708aa07c40648107021e32c48dd861f1a05115670e935109ea187c28693e31af642a43fc879708aa340e6bb82c705060dc46c644558baa4d4428693e308aa175c1188385088610942b69163081d03360fa93510a1a13d40178e1d0c3e340c3fc90a9019a376a681c5d503ea176432e84f3002a026c00693510a1a13d40178e1d0c3e1d643cb80cb213e116c08382c7057a340c22192849a07175c2ec8d5b197246f42608092819b) (q (ReplayFast.packedGroup 6 0x117a8c9c4b5093e3e628bac61d282145ce022850f244535963128d64a2df14f45b3516389c203fc29551418dc24ad2859c6cd0725206e2f4881b0a49279e85989e6a263078c2e3510f80ee0f0497b50d380ca122a85ac22b04460842859c5490a8e14dc4fe4f538c6a1232747c71f0e2e175c0cd859300c3018411e49f18a82152429b89f09c4715242a3854113ed37d612b80f70479377e7478ddf1c46129c6fa4ddf9d1e377c748849f1d293a3e7478e231ea637d2747cddf1d1d3d4e71184b920d137d66fa90769c4712b47114f338c620a9274dce9b06d20dd48144e9b9e8e0dac7974e979d2e40d41ba8f329d2f0dac1b48f529c4712cc24d907e9beb12e4250906c9bbf377c75084991d2d377e25584951d35376609b82bd0572372a6e9d19b056a063c8ea4d99a4ce0d726c6c5d901f608f26c3c24b036523462e685e6919f233c46886169aff1b9492c85a7150135362cc8d4c904f13f42d78cf10ba620f44134d718b3626526b5c68d0c2d35a6123872d24fd225639688949acf03b429f867d0a49359601b93e69ac302ac17d4d5f84b2223c9878d5d8baa4a9a6adc25701b214b26acc67d22e907f60ec81fc9aaf091c0fd41fd848e07f26a6c72525e134ee357834a83071c941268183260934ae1ba836d1a5d349e23280949a272bdc642c5d70baa17442e68c8495ef175c2ea8aeb0b962bda67cc5cd18e133be22f8879006e32aa66fc53b176d33061f081cc996300cc8878282994f0dbc5814c9f905a21ea64ac36f0505243e01c890e93331c9497c490f80b6344a3c5c78b1ad521de22c85748f1735bc2ed8d648beb04c435791d326f90a3e130884b22e621ca095c0272769026604c861b15e902669ee85f508a22bd448780990aa63454095828f192a009c0d4804b06c23302306c1510ae117d62908449051e325444687f510c602642a98d1502a22bd42b880990aa634542eb85d508ae458c64f937d27b9154e2eb85d9194d02661478c950592187c2eb85d50c1a115404c8cb108ae458c2b58c9f15ea4f74290836b0f89026630680cd0aa611541478c950052187c130804d089e2bd435685f51abe21dc427878d11ae026467c8c9f0c161e2a43bc65509e621dc6f745f595ea1ab4227860d08aa03342a980410c3e09841478c95009a175c2ea85d9237a30e46b085f5109e195432c8d5701560bec4cc87950ed222342908513083603924ccc28f192a02642038c9e8beb03342a9828f192a00a430f878d0fde235c44683710a4217dc31385130bea124c4cc45218bae1764290460d8c1a4f72095c133026204ac65886b9193d18361478c9503520b240a88229046e072c2eb87191446166437d8a288257175c2ea812b026615a465845dd841e4a8a147c28f0c1e1834304804d0bae176457a861b121e17748de93ed00ba345c9ee8d5d09261ba467781511a2a337c6938c9f006e0dac8e64cef95ea243c2eb85d508aa15c401a9163239a0db464f4cdf8892033468a84550aa6349c01d814109e6098401b80211ac2118405587ef1bbe355a487c5d70baa1ab43578cb122c6327a2eeccdf1a7609846af8af50c360a3c3058609009a243c2ee80cd08aa154c1c384f3196237bc227884f10ef19643f68d7e8bbb337c69d8af50c3600cc1ba85dd0bee1bac163933c8bbb357c02d8af519be34ec48787c306ea1774157861b051e18240268719062e35fc6778dd327ba1bec374936d03a621dc3cb8d2b05fe154c09185130846038a677c03304c217542ec8449109e19646f784f309d6154c27a82ff08c63064425490f8c3621c46778375121d33be43888591abe186c147860b08aa33bc67c8d4d197e17da6a6c61b009a503c9ee84930dd2194a695c2611abe186c147860b10961154677827f19f30dac1b88c9f0bee0e5c85a4cef819a154c22a8d5f058e17f42fb4cdf851e17fc656c03d219d0a3e9f98d5f00b60a3c64f93d3195a32c42fb8cdf1a76345401e8af506e61bac677862b1ba533be35681330c3a00d48e686c3092621d404a82872281337e1478c9f195a17dc66f837115e9337e1478c9f195a17dc38c8cdf08aa2bd437e86eb06fe074a66fc28f193e4f4c6588cad0bee00cc163861f05061e5414393dd02664d0a147d3f31abe016c11b8719067a0a3c1d582b499971f0c133884f069a1954898428fa7e6357c8ce828f15ea0db457a861b1abe1abc2ee87c310e2243e9b693dc8c5b14dc5b9457b8072048c049428f9abe033422a85fd0aa5013631686310c5e15ec0268c9527e60a3c68a8d4d121e327c1b58af4921f18b4318862f009a32544878cada7e633e2147c6310c5e013464a857b06c218b46af828f1a9a48bc3018af506e60db42fb8cdf193d0a3e1b4836f193e33bc2fb404d8af60d8431786310c5a013416482cb1a9a17dc68a828f22de32b46658d98851f34540a8804b0bae17540058017051e180c2b4857099970db457a404d8c5e18c4026890f8bee243c57a404d999601ac3178631046e08a438c804d02a206a40e58af50df61ba45144cdf9abe0e5c1ad80171ad1013666584bb0099332e317863127b932b68b78d691abd327e2eb85d91995243e2bd837106e6243a2bdc62f0c6215ec9ee4a91807e502246bc2c9050517761c683971b3204c41a5457b8c5e18c457a85dd0af6235c548890f9a2a35322eecc9f0c5e) (ReplayFast.packedGroup 6 0x169c2e88c74a36746cc2f554af8b9a076488852ef8cc60bda8c0c8310fd1440e365818722061bda53ac53b14e9202e12694af108a21f42d38725030a460440592eea85f0614366942ea9e7144c26254f185264c1aa77c549297553b600c848ca9d7091421e54e984a214f42f554e78c16184434b54e38792074a4bdc71f0e3a1c5c342897b04da09bca7154e587560ea40cc914aa8b351643c154e3a9ba0ebaa70c55b0b21537e11585c683eb099c0fa51e3a3c6179aa6ec22b081d536e2af94d989ba170aa6bc04102f95356135826f0751534e32d8674a9a300a42fd845aa99f11f4a5f4d6b8d2235aaa66d3af0c2d35de1e4824b02b235daa65c5910b1a066c24653af88ae114c2c65359a75e4d62405c80b26e9532613784570d72185a45ec8bb117a185a499c9311266185aa63c351075553161df93748d771b3c0c58717105e1f2c35d54c386da3de25e7c5a30b2e2f3aa60c6470c9a2c4a385d0c10b251aee2c192af0aa20cf435d46f98ab61eaa37ac6f90e161bd2a5fc55b0b1944ae129912aa97b064c96454bb93a214dc4e652c1815e0be28ead2c107252fde8459073093241f240bcbf7102e4752887c185221d4aa6079818b255152e60c38bf2a96f14cc2a08c44a78f0f5c9e341b9818a06e2954c4770d9e4aa2a59d4b30a8214dc5df54b5a0ae411424c903aa9672edc2998bb4936b14cc4da54b1880e0bdaa57c5a7295b1c942f554ab81822ae2a54c19d075d529e2a2916ea94b454c90754a38316160aa50c1c50995527e38b86fa9017202c8f34857885a215a3c0c7810bd13df62a68f7ca93b0f8c37e4f7d8a762742790c72516fd3a5e74b8f211efa3ed274dce9b1f523c741b68f76a86f166c5bc4d0d80a24d24686807884030804a1b549b9e121bac78554999c823c242598ef8a92f05640d9549580ba14aa7bec36d06ea3df2a3ac54728e9524e20a841f06b952362a3948ca5534aa4292549184ae3632a47c767036d52361269228a917061460d5489830a42ca907c247241d44ae2e8912b23dd326664c8533191d521639294848edf05643b754878d961612a42c24d2301520e39485eaa90306140d94f219d2e3c823b7c2410ede06caa3ac64728e951fea19876ca8fb1f2c1ca547b843a1492a3cc53b2831460697985a71c2d428e8c090a2837305640dc54778a6e5062a3ac5a3245151ce317938ca8e300dc231519180a246449f2546f827a067aa36c5a50b4e312aa35c6cd078a1bda914c729245151a61258159252206d2a33c1490479519639485470f35518e014845b094e01442fd5461833a0eb2a2fc037050535f66be878ca8bb169498451198c664462880d101260d516e2d3941ca8671f241ca4e4f829250ca724c02f27561d5484f42138a662db2100c2711c92393c1b48e8283ff101c1c541b983fe084c10041b5837208540da54598f9642caa2bd43f00ce1a547a95455952a166c64e5453982a14f44ed545194e6310c1eb8c66a89f271c29d89c2a89b0f64537544b80c60ad2a24ca2716ae0ef45a04bf384962fca8c9cfa323263eb2a0dc0a92835511e5948a1d02b22a82a22c3832229510e39293889f273e4ca2184b709523962a21cf910962397a7c9ce611f4612b47c94c5598a214cc62a544183da103aa1fc067229550f629b8c548c5b18b45b1543b9cc212e47d65439809e08fa871c631278a438c32854379c92399a991c72704964c8a4fec9fd0a6627daa1ac24b19b710f466d86f6a1473a948518e92a86710241ae54318b4a169c63d53b5a76a2d5aa17c7710f9621f4a17480b804e202aa17d0b303660db437949998b4e2662a16c00d002a0252a15c05b00b20ebaa14c725049a169c2f553e180164f82a13c533278d50967d483671eed4fae9f58ba707662ecaa11c3c9161128de2cc8a36a8430f44581541f9e2a0db47ab541d947a166c5e7541b840e03729d3c041274d1e6e2d28c1a854b1e6c152541984a64ed2a08c0a9040e0392991d2f3264610f2a03c3bf1459202640485eaa80321ec44287c90fd60e5410a843ca7f3102c17d53c784964f1a9f9c3c507b22c129f5c3b907962e7a9f3c5a31461479e8f385eaa7bb11dc2c253cf836608640fc53c78b4e4ed29decb05162a0f1450853bb827a05f29dac72d2763496c8f75191a32201e29d3c20f02fa006c06e418383062e529ccc1470ad14e262d19383a7f217aa9bfca110b362c429bac6cd0ded08fe015823e90f314f45e4423f80f208fc43c48ff91fe17aa9b7c87d10cd4db63b49174a6d702ac0705355805612cc405c04f278a202c03c534d830e306a9a1c05d091948ce919845ea67b1dac22f532b826234ea975c01505f107d622781f48c0b18743024891849e2242939c24d24e5305e1248c16997f186c65f510f8b4a443a3e2c61d0f8949862ce9260a21b00cc88652b586de4f1a39bc53f0e6d4a9e1ee92eaa29b088c8a650b1a64e42c2611c4371845234612388d083fb17340fe48d78c3e235a942c1232595060e2cc8182992b00cc64a527f80624faa2fac36d0be949a62198720a3f718c48fd522f80624f3a911c41f26d547c62179382a3ab03cc9344bf783b62fda568c25115a144ee217913aa39b18948e6445b8052116a6b1c2c31ac532961388ca4911b1124446487384ca21ca425c2611095474e0a88d14a39f03ec8b651cd806e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ed4ad19560a76b3f44744905f05864ed2747c65b0cee1c5caa98e8f2b4729dc728845129c209a43148616ab3b1c5c37d841f2b395686acf8b63143a558c610559f96ba14ec5b1559d9cb21c5c1118e9d066603e4094825907ee0ddc1d75219a43254ba747d5631d1d566e1118333075a03e443f825902511e1eaca8786ab2f4ed4a0c8247153d55ce03b81b6a76b4ed4316c5470c594ed6a9b93b495af0ec4ab995972832091c56b559994ea29ea930c24b24c154fea9f8c64ab2f19dca9b5595a43254f2ac9c65b0996564631384650ce94e4605293909d53188c8914e75a38236a2731ce751cc60af4754558f9586563629d8abcab173b2415d8ed4ab133b3c17f8fb8ab0f189ca69518d80aa4632ac2ce3d057a3912ac1cec905863aeaac0cfb105863d82abbc6211f6939de45b859b120d399650f8b6f07ae2d3a72cc6a91cb135166a28c1923993946abf8e771cca39441608e569cef55dc16382b91ced55deabb8e8caaff55fc16582bf058a3d8aabfd57f1eb20b0c7c6557f85920aec7ea557d8c6e452aabdc69506653a0631b831f229539667408e5929a6144c2655579870a15d2abbc2bd1cd5556e31882bd27194d561619354a2470aecaad4e818c4e132c72c4e699d020af473444d9a2461362abac53316b955cea0c8c48988f311c62545f98c3e17e2ab8ce891f120aec7e8556f9d3e0b247d155698a82151c4c54b5f96ca16645af54fd8b4653f2aafd55f2ad155b68d48b08aad755ac16582bf1fc155ae82b82c31f9d557eab5955f1cbd55ae15f82c51eb955a67e78f8705763a1aab3d0571f9e0b0c743556587ee0ddca545283aaba4a0aaafc2b91ce139be81d8e870966415a72cc6770e2e196c3548e590ce6034406b8513083e0ccc3498695063e39bc6ef86fb0ada15d4a648175070a0ea443f95530e16261c2d388caaaa73a3ca9ccfd120be0b0c7445479969a2d8ca3c8b5c9d1f2d945a68b6316ba1c9c12995389cdf1aa472c841f066603443398423024a3a3a72cc7170df61aa432d86750c4e108ca7d8e6f0d2a3d4c6ef914706523a748f486771cb22d6c5a68b631542150c2e882532aa5396672c8adf18ca319c62182450c92549a72cce592abe5574636c53318d939be3548e6eaa135424633556396ca169c50e55618b461694514555f9cb2150caae554d96b62d945b1954d14394ce62a38b6c9d1f1a54349845309123d4c99c8019002e3a3c8c28565083207ba74ec31f1cdf107c1994e6d8c9a192c6474e5d9cba0b0c1648f549cbb3dc415d8fc09cb34a0c74e8e6d057a397427b8e589cdb39bc27b8e6caabb557416182c91eb955767d382bb1fc13a7674a84f71d393ffe25c8ffeaab7013c2fd55599e3e069c7c445fb805217ec1415361813e0bfc9b055578c4a39229acd359145d314662885430a8e310aaaac1d71a0d554e3958742a80f4d64a038a3ca06f52d4255849f206d552e394954aaaa32f1c2d38a3298431ca41268c20aa9f004400e80e4aa9b1c94126954b8a863082aa4c2d724c9532e32386a4a6731c5c31a94cb2671551e0ec85cd1aad50f6a1e8c45988a3122a1ec5472879551630f8e48930717344c1554391e217344cb55418e5610f2a9fc53b18bd54f639586a2aa7730ac29d8c2686230b5c1884fff895a3ffa622c53b188954e629d8c20aa6f1ca46104c5198a21504624536fa6de1a7aa9ac2532a671cb42f5912925a954c63bf81f8aa5f1cac34f552d8e2e1bfaa95ca3d0b4a2ef2a94c4dd0a55549e395869f2a4b48643c34e4985fe3922a91c4b91c85088e1118233025154861bf8574aa13169c539457f8d9615fa9f3c5a727cd40c6818835ea99b542464c51b38df2533247fc5990d9646ca404c7250b3223fc6a647dd845608cc05c90bc85fb1c7c38e866305fa2024057823c8e2b10ac36683b9067e1c543e887dd21660864201521b84a203042e8921a8b2b44142ca551f80aa0a9a385c70b14ed547682b86e920b1546e829908d0dd6422aa13c3d7284d546612985eaa2571cb489553838e4a1b2c2cc938284bf083412f5517a5a227c44f2551584a21c942a49388a79f09040ac93ce85030a0403d54cf8e2e533c6b54f999cc212847cc4a0183422802a89c1430ad901a624080689e873a7c7a19052a94f497c13f5467a08e417c24c903c94eb151c53a50318e3e1c740a294669e9f3d3c7d883692061202605994a6897b202425e5511930e169446a54558b9a313a547d4550b4e1664547550f8c6a1242a86c0fb0a55542e2e68c5aaa13150c29d8c82aa0f1c9c66d54358e4e50d283ec55d0b213a6683e95070972127c74c55079d4a1284840507d9d3e41f4253908a95f717442e58afaaa0b094c123824d1411529e33182fca7bb3a7c83984b321153d0e0d38f42a75f450453b53398c6a1222385d3af0e152be62cb8af8988f168c2cc8c4698ab315429d8543189949f612294eb24fa07e2330c66109dd206623b852510322054417884126724f72054c0a9014e08f24e1d4a7138614cc4e055038a6e270aa3dc6cb08ee51ec2c255018cc60be2a7fc33f255d53f62cb8b78993b02cc11e4c7ba56631ce6398c9d0b2e31ea639c5a30b3231caa57c599031652ba228c45708a215b2a7dc00b002a0392a7cd4c90ae152dea5b8c4d0a6e310aa7bc4b31c855106136826f12ee51044b254f587ae) (ReplayFast.packedGroup 6 0xe744459379a03241841b58f888f670cb4197812901761b240bf855104d239441d8839d26f21ecc3f292d5288153f61398306a88324eca20892105ae0c129bcc82f0f96160c4af894105260e522c3c8fd120e4b548c08586a15b4a0c6b8c5db1cc5233e0cf88cf0dae35c21f9d1cf08fa4a1c8ae84e72262115c0f184310e3610d411a93790cda0fcc091911f0abe458437d91c3270a21fc7288e771b850fce21a871b086211f407d845704ae04a410888352742022421181430df60fcc85680211b8634c46ec8e76a9db083c2ba47f38b120194247407f8daa164a03ec07f000201f22e9c7f30ba551a61e49468a9c318e439054cba15e34c46e6836b1b1d519e2ce946683bf05b40b28437020208f40ef91aaa98f191c59954bf84d60c9aa5ad189064d491692283aea9131c8ca6554678cfa1c8c32386a510ce21b44179466a8f706440e45467903a51eaa30c6470ded516e30794eca8af19f43c352d78126015c02e852e93db14fc4f6525b80ba024a0b1c72704a647bc2d1925a82bb4b5c96a400382c6000c0ae543f84c20aec027937ba6f609f29b0d03b095e415a81bd4b5206e410424a9048a4eb1b64a7050f18db6531a86ec3c5291140c636c94be91af00a446b46f98db21be274ec6e128c1396631e943e983f114c87847ad84ce1eb2405c43724e906060c281808d271a5434483328c6f56bca2d83c307aa307a147c63728ad004e147880b1cb24e8420f81070246047c09386a90666568c74e8693002640c45af50918dda1bbc84850318cb6189c0ba856f29920e2a5afc1750ae92b5ea7e8b5e9117414c81e8eef0a0a4d82009c6950d264d0ca9693a10cee1c5c009887f11165184339862714ee2b5c843954c802718b4a1686950d264d0ca9693a106c21c5c0098627007e4d8c38584f526c1004ea9680130c5a50b434a869326864e8433b871721ba40c43859185a0be3e2415e8fd0a0631a4c32d803b071640c4a7c50ddaac2519cad040138c5a1c5c86e94610752004c53b835102364612a2dcc2d0776312aa0ec6490c9a31dc2e68ae4a063180c1c584192061421e84382c705823d7a843cfad05723f9251bd41d28b628da732ce652b6a421c62955b587aa0f645345597a0ae3f3c15e8f86a1531fbc7f890a91f7150ae39285e690171aa4147952d2b6a3964041841f0832108c40583330d2a50ac23284c12a1e16242b6488b8e2e21fc44594d507520d448c2542b9cb2119434a80830e2e145426095b70b22543a9b0cf891fa23bbc82f8ff7232700bc15e936090170a3c20f8e59011a108ca8284192b6a4e8404181070cee1c5ca6986271d3a565c19995a309820c2434a950f28c221fca15856d0ab21624adb880b1fa6464c8d786490b4e2a12405c80b0426566e7768ff505fe3e1aacbce59011a0a3c20f8717023621fca9083a8aaf7180ca6955659fc20ae47d34f6185820b1c7b0542ba0ae3bcc7fd8f8d05fe566a9c0c5090a063bb28d7cc331919464e8558eeb09f23bb27e9cfd320c60af47c5508787a62a1a83fc00f002e0252834c8cf1ae335c446a48cf8b4e1664467428f8d520a3a7a9c617117a166c4954c7b977e14ec5e24c7185a21e8c3f24c47857a3c22622cb630a862d6a614cc2920d2128c83b4c29895e125c83f4ad797ee1aee2a385410a6e3202147c41f051d18b6008801901290a3eabd87171cb24e047a9942b2566107c37d83b1051e1aeca7e86770e2e31ec2cb85a30c5a316235dc6770e2e2d7c63d8c470c5b094cae19594851f396438e942b07ba42c40439197038a107c9c08f532b82108c27a87170df60ec433b85750a26143435d91930c5a0ccc08383092b4656f4973864d212e3c3c843900b051e3d2a316c62d2b2d1aeeae08e59285607148d7871d07ba42c404391970e2e4e047a992b3037e107c2118673076251e456b9565188a2b848f785cd0fca5714199871f01f2357c8c28c710d7630a2ae2c97f0a762612a15c41f28553d4e02e8f52a8571c5c9c086fb07ee39641bb83852856025401f8574ab874b9c32492189fbb3e8c7ee82bd21155706a6986272af156fe24b84af095241fa9c0c41f270156f67d18fdd1e0a400c845861f057a3922addc47d22815596add9092a703396404687172aca4e02ac8d1890a29559672c808d1d3a020c32d871707be559419986952a1e564426055bb9fc60af47d555b9a6761b1a41ec05b2af91fce41e87f29e0313f478055b781f21c7c38e8127028e08f42e0c0b50b8207ba9ecc625006e4f62ac9d5931625554e3109120800f07dc0b0800701913c4e76b8ecb057a3c4a109c2130a86554a147c2ff051d56d60918e58aac702b428880e4aac35584ab155b3942256062d38b149cb31aa472c4e639cc6560416482bb1fcd56c631b82b0a4334864aa047438e521d0aad7cb4d16ca0efc59d55ad969a2d941eb8a1cab5750dc5148599144550de2d39436ab2b5654aa04e4598ea2d5a66fccdf177538f672282c11c7956a650f8b4f077a2cf2ad3c175039d56965848a1107ae2c52405c4932a5a2c4c5828b151422564c40555a386360ccaacecea51ce60af4730559b98aa549c5e485331789084e1098b72ab2714ec58755538a762d9a9dac1870b013a3e8298e890972417a72cc4232b3a107c38b95930df6196c72c867704463a74199918f2b361a4c34a95051d1e)) (q (ReplayFast.packedGroup 6 0x13646f385130fd9136627b84d923991d9670c85d51872382c28c862304e2334425087651bce13dc26c8cee8ecb386425080510baa30e4705844d0c46144c3b282c91c391d960148261050617ec3c681070e5e038c2f7820f1a4519566c485d51872382c32c844d1c3238dcb05862304c21d9432a8de70c9e144c3f68cd100520a0c3c69613109d1fb671b87190bb2048c25f8dfb1c3a38ac37d85190dd227fc64146558bae176427b93d9092612542568dfb266633421a6ce372c16188c9f18e0b2c1e0dd432a8cff01420d346f38dd124fd0d3632f8375006617bcb058261069a21c470e91771c551d9615e8e1c869b4f8c705844d0f861cbc1a688891ade0154027940a869b0fec203834d1b4d195671b960f06ea17bc9f18e0b089a582c31180ab0caa369c3b2961319951d9605583750066188c3b2878d0506225c71287ed1add225e311837500661e341418765015617bc3048e251ade0c5c8f98cd1112e38aa712c0330bde0aec668914925091956055837500664f8c705844d2c16188c13093d3080e389417d82f50caa0c5c6b79613109e1d943c69117050607c415d9610ac27013470e560f9c6e583c70e4cc38c46330ab07cd23019a33fc0558041041e039427a80ab21aa144c2038de72c1e369c1b593d9059258469428cd0ac1f124c850960d8c9e379a2f7c133026217ba99fce1d058e0b2415e8dc919a21e2c71b960b0bfa0dd499f86e91c5517f669180cd0bfa33fab05c6af0d5a17be6d393d31c4917b62a191a0854b582c2f785ed054a0b9ab05d09f1afa1e342f890e105cd497e30f82c908b6497c6a94d7d9afa427ab04ca271556056459956079cb20414ae551298b7244a4aa0560188863e228efc24723bd07ae0f59600ac0b1a44242852eac0711f48b6560183ce0082affc3eb039d57f61f586fe89c7138c2e155fb84ae14b2467c8cf0c2d57e632e84f0abef1a243cf55f5a9f63072af9c0fb0a5d57c602e95d8abdf0c5c72c55ed8cba170aaf5c8230ffd57a625f9362aac71aa43905147aac602b48a3816f01c1579e1b98cbe901b208440655e5815a1ce2af1c05d097e0252af0c03f097e496aa8bc0412a2d577e28895dd815a0382aedc3090669576601e8094abaf029c056879e992b0b1c64a55d58a26038aae9c1430041574636a87aaaa2f083cab154598c6212e46b183c50ca51ace359834aa5a3009403c5289a9064a242c251a18e5217a2097c68923424b62096c12f025a04c4a2c4c5faa2e4b4429e8c5ea7374bbc9cd879eab9f10d436b8720ab9b16a4a354139816e04e2ae5c0672b9552ae36a86fca133004400e80e0856f426415b4ee1818652aa763cec706d63b82ae5c63d0919572603b80751341571e36e859288af115c2ae8100ab87499c1ac533f8c464cfa35ac6b50e4157063138472ab6f090412189a4a40b29cc4f2807116b537160b481770201370e0799204905337146e1823c8d631a0c14988868d371cb4129843d0fca21f436586f70fd221242f581872b6a191c1eb86cb0e5a094c214853b0d3631d421e87e50fc21dc441788531b0e429c98286b10b6204cc0288828ab6b0f5c85650e58fca1fa44178849214e53a49f290e510d54ec639582530a8e4ec2ad7c6d30da2185a89cc3d32271568e23a92e49ac3197c6b055a18cfa14fc3515213849e484aaa6c6cb0b421bdaa65c3e52475521e36a86faa8cb20ec37d86d12385510636a847d226a08cc2975213a472045a89ec341072544ee3f291eea27301c4856d2f7242647ba853c1870b42521a716d2152279378603b94648b731ca42dc488b89ce14c23dcc47d25c91ece324872301d644f43dc913a8b7309442a685ea8b0f0f5c8f743f38d0610bc3f287e90fc220bc8f888530b72160a0b7c67101f61ecc19791cf0b0e01741f984530d121e7c2ec86672742429c60f803b1116025438d8435086607140b2816f0e020d5c9bb94cb03a5307e12b8210919f0074278488b8076025488d81dd0c26429a3d9c1230b0f0fcc07d82570252193ca7643f3a39e11fc23e928708a61a2407d879f0bb2095c33886670cda0cbc3d98587024612fc04683f30c2e222c39084350df60fdc43f93951b7633942828db0906b10d41fb887f1bb234c21f9c587011a1ecc338868901f61e7c33390a70cda473c23f847d250e176412b801d003e185427883f3047a233c39045878f661a2412b832d239e3964197867101f61e7c33390a70cda11fc23e84750bb204a406780d5223e30e489883f30aa208f43908c1f215a05fc36485868f671a2412b866d0cce19c48e7847f08fa4a1c22980fb0f3e17643d98617106a378409480cf01aa30e401085672261378612b810702464e8425f808d11161c849ce8d49268237847098d8519f61414724488ba14e1c6c35a86db047a44c40cf801b09e120d68e7845308fe19b43d986670c2e1a2412b867101f61e7c853847d250e1764445913109e244e4006801b106a465c716823d0e421b6c0cf4e2d826e352415e8e2c9117473c229847f0cda1ecc33386170d120cb472c867101f61e7c2ec86b50e420fcc2789139001a20d48cb9385210e370a3d9c68904ae0cb48e78e59065e19c407d879f0cce429c23f847d250e11d42ec810704da0074134801f04de13c42d6913107e6154411e872102fe1b242c387b3024612fc0469087033e) (q (ReplayFast.packedGroup 6 0x33bc6d18131070620a42fe8cfe99df341c6774d2399ea02ec9a78d07a6d2338267fd3a1199933d667091e919f533866a48e3119c238c46838da306d64d5c6c282ff19fd33866a48d071b460dac01b862508b233ec2ba95171c52381c67084fd19e93446219843126a5341e9b38459086610d46c5837f19dd33fe6b285051c2533be9b384590ae10a863e182630d5e04c4427872f054234ea676c37506d6347c95b8da299d31f9c43495a099a3175c9354ccb818a341a65dc1d707fd17161fc912e83cf079c2b085c4993b0c748a54c098b1612425f1c625245d046601d95d28227044c10b811881e34f7c0784bdf844e08d40e549ed81da27b21a8c6db075a0ebc1a883f88b7b17a441c85bc973b1ec43dd489381da224a5c2c725295d2e0e2a2921a91130bd417b801b111121be15882af0c124baa3e8c7d110dd2cde17a80af19392c6e1ea91ee96330f6c74e4ac78dae1c0248ec5a50bd522be1218c0891131824308835d29c91fb63f681d307b22caa3f6c3cd07a22dba3bcc64905a11d963b294e3150d1d961e583d7149d1d560da86b384964a4209dc13b0d651b1638b883d07591956a37823c8c0342ac7738eed09ee3baa2f7c5050062117c26dd29901911366717851488f713649ac444f8c4a187c82042858c3a55da063c02f050a1d54063442787aa51321feca9507a631721a7c26d297d0c2e88990b8853b450472c8e9c85371b5c1d54295869e0e9a13ec2bd221904d63008d35086a1b1414a813505364f2c01783fd1a220a746c98deb06ea09f45c5429d826e10d41b4830b053a2e2a1fec6011a6a0a6c01793cb052a04d43628137086610d495b8d9306160a7432a8b8a853b098c1a3833f05260a7448c937a861710d421b8b81067e2e0a14dc295026a10cc2188ce926a615d214ac6c5045e10d421b847b19d215d4107934b0eca35e416b8ac70bde37942e485cd17bd04d61b086c50c0234d409b8427086a10dc218829b1b26113c5c18b9f052a33a42ba934b02a235e41fe830b070a083c6d88deb15660ae431186af048a09fc0fc878d0ef21f0c39f813506950a561b086011a6a00bc14a934105090a5614d8d93052a04c46888435089e180469a8137070a36c415c8b04852b1e343008d35005e4f2c21a844f123a10dc5c1813704c61cbc14a8b04889f0a6c6c98137071e55e46d8429b97c610d41b0827d160a180469a829b026d09f63008d35026e0a6c21a843326ca377422786011a6a04dc26d802f279604cc131843704fa1e34397829d16011b162ba86c5026e10cc21b8765170a0a4c5834765826e10cc218847b19d2136c1078d93084a0e3c1c28db08d8b10cc21a8b9d08f6136c2ba86c51b2511ee3008d3501764d5c23d46c5886a10cc3008d35026e1b141c28db105722cda362c4350866180469a8bed0cab0dac6f546018caa364c09b87651b620e3c3008433086a1b1459b8b0505ae1fb23b2c3830ec91fb69ab8d788ecb10dc2188331222a010c8aa46558caa36046d846018eca18046c08d928c03180409b8433086e22243f68b1a911322243b28137086e0cfc6f482c307062c5a444c137086a10dc58c87ed858637a23b2c137086a10dc6d886551b260e3c58c86c5826e0b046f44655826e10cc21a936509b635cc6ee93cb1bd634442278133005a0dcc2fe8601a74232ea2fec263009e069c90e45ef99d213cea8b857489b310e4a0344998b4e1fa4424930b0fca21f4417877107ae094c8948725214e061caa68d4d22724bdc30d805121c908fe34192a8842b168c392864d07860a4c9ba938910f60854a1940bd8c620e3c160865310b243343e182a7000a0d2a000c0011a9e02f49d08cd0817b08fc24c8de7017a00046a78d15004e1fb470e84d91c320b0c88f80990c021d942798e0a847f387424c8de70bfa45d43f890d90ff21d443f790cd21ce18740008d4f1a2a009c3f6804d09b2386411f8ced00f61944083809928b21a646098dc8817b00046a7862b1c3233fc087822900d608ec09482310002353c8e982111a2a009c3f685ef1c3a13642eb85d91bce11242fe861d22ea08fc3f787f905861d646b78ccb237a131445789b1017a1cba2fece190a0a33bc67f44d989b2379c24cc0010c56353a1a6c2632319000670e861f0bfa195436284991bce0d342ec88890926000470c85130a8631ea444c6c50932583232ac8890d3217f432a8e1d00031b1424c8de7252a382c1a6804d0ca2216443090e70f2e427c22d800119a24fb46fd886b0a32386232ac6c50932379c249864e8bfb0d3470e933f05920af4163803319a235bc2fe8dc889331b1424c8cef1c31126624c8cd10caa189401b834d267e4c82677c5d50bb213d427b84ed1c15126631280370d8a0d342ea85d91c3a4cfc84f87950ed2126422f84f509da386427b8e0a8933124c24c8d171bf51b161a68cff005e4cfc3624ccb81964eac0508d8927c6382a44bc3870ad91b1636288898c3e3872362ccff019a38dcb05834d005e427c3c9886306ea1b123f6c5d70bb2013c02894048ecb13dc28c92f5226621aa32ac4b31c3913668508e1c869b38dc1a68d8905fe33fc70c84d906c20dd41b583711a46369c6e4820f0282535c0e28cd11c5612dc1bd44d99b12175461c8e0b0cb2029470c8e370bae176432a8d6f237a37ec28c87650072048c02d80930926) (ReplayFast.packedGroup 6 0x108446e439387264ffe20f893487274ffc45f8393128e07c400f801106c20f440ac817d088609bc1348f2d06d63c6a9ffc393128e105449c826f04d209ac20f8935088646c449b891307720cfc7ba827311e90e4e1378269083e24d41c9837506da05641b98f7507da22fa1c9c41f082a24e40f8801f00220e4c45f817d08864ffa1c9c913048e107c49a84151272075c137826904d609b41f685fd0dfe24dc36486d5067e25040c594071fd20e4c7ba87cf05fe54c2a03c3b511e950161b88f10a7ff09bc134826b24d60e2c49b8935076e0cfc0ac8f2ca69f09bc1348175071507b60f6934ea7c7137495253df927a237449c85d12aa94f2e393921282db114412c816d23564c440678128a77319249dc53758df61c0c36b83ee8fb31c949ba46618d2a1982182c1db0e0a101418287b50fb14f26641853b19314ee6129853b0cfa489a9cfc2c305923d7a64fd54d193e429a94dc59b25354e2618b833290d7187402a93890ca214ec2a1886b273744cc22f538990b2217c873876927fe14cc22f537b8c62187c15e8652a6cf15342a189cea6b300fc04953538e5a484a4a8c8df0b9a25429a7c26f269709b420752278e56489a230c62108c1495e128854d24ad4d061f6833aa67f10e419d4fa18a323e82990c6d70759332e36683bf0de5173e0ec85cf19954c363249506a617092caa052558a8a094467080c324a9205e2998816a5eb10541ae51e78c9a0f0ca8a5117849a479a87fc53b222d42ce39288d09003186c400886aa01f4bc487f90b29fd73fac1b5900ea5d73fdc954c2ff1ddd4a6e0c38d86a5330f341ec81d2a52b0ed4a78529187ca2b1a942c22b039941b625a906c99f71ca429d867d10aa212467d527f9f1e3ff417f8ef483f709140ec81fa9a7b08c43904cf1806e189427e8d3d19e149de312945ea4d71b5c1d4525da19a480a6e8cdd1224142065fb849509564202917c6eb20f1487680c921b86d6418275bc10f1d6d480e319951ea3bf19fcaa548178b96205a8c6c251022945263919148a2ef1d7c42385e8a29303b429f867d0c92480a8a3c39b0569447eac182c92b153dee7d9836920653c467d98f7b06ce3e2a763cec71e21445e33e9536a1e7064c2c750e58d1214a2855c10521e53b861f186d7086a0eac1d4823703323a043904e37942a16945944e318b46169c52642a183ae0a82717c5a307965062716c3e12361085636682149c57075c2e880c523bd38a688d82109c4b0f8474e44bd8e52191c2d184bc9c3314ec5ae4e13848e17343c04b318b962cc2705c6390daa4dca59cc3c9076e2ce232dc65b0e41381e2d38185078a4bda6fdd30d121137de1e88b269b9318946e44deb9e9a3c7c1b58f309bd3369c5134de7a1ea0c2a43cc87913a5379629e8b72829b05348894ddd86de348a274c0ff09d1372601b939e93b715144ed4db19f5a1bac7d74da796fe0f445994da38b4e28ea0efc25503be07323b3c1870b3606dc3b385809b272ab42d38a049b17287c2d38b6e9b131b5437083f49b0b1414018845e9b0300c494d4d798dae0eba6b9c511279135be05080ca88a7114c24186f90c2d359601a845e9a9f169c5134d4981f603d42774d3ba0ae14147794d359f1a1ba47c744e989d21e7a691c6252771347e2d08187291e429a683c6892a1d340e07d95f699ff46f42614cfb848e17342f44cf58a8617443a142a18e0a0a82677c3c317dd33b632587290a8e16947164ce184a252b2666c191289502f6357836701792fb65f68ccd137201dc4cf4ccd80ea01cc5084bed961627340388a3097b71b84a544bd98966340c8ba4b8d88fa57ca5c0c25b28f5249e31891b486170c2c8de484b9dc22732332c0b70cca0be241cc287000517f636b94ca8b2b1b2c2ce946088f7165489742a1848e17348d088390b750a7e17a80ff273509fe1de927684730b24a3140a3854217f409a80a300963522051d3571b0a028c15085fd026a1c7c11c84371c62188c23d827f053e2f5c289850d19f61e7c70982ff013e031c29e8bd8853f38c423d827f0c464d5c6c282a10bfa04d409b8435086e10c44258b91171619c42898293066e33ec0838e4884ff38a4718847b0c464d5c6c282a1026e098c2198435124e212c5c689191716172c171829f05262e5c13f92c50f1a49746d1484b9c6211ec31193571b0a028c1508137086610d442582d71a3e2fb4149856f19624d9c0988da2924f0a8427a93571b0a17f409a8627045e10dc5c082ff0b9633ec5ed80450b9219748a3867481470a842198431014511ee1508433086a33b2150c2a11b464d9c1bf856e854333846a48227045e08d411c82a1070a20a4718862306c211ec425d3571b0a17f409a813705fe33ec107864f2baa124c08381232246333223dc71b0dfe10d4218817508f50a866708d490bfa04d46778cfb26ae361417f82a1089a381c28689271c26141c71442a199de33ec6708d4926ae361417f809f0bfa04d43138d1f026200cc1b0813704c650fc666803f1c62212c311878d0e5e0a8402a86591bee381c25f850d08e533be670833d0bfa04d43278cf50e360e2c37d8cee99eb10dc2188bdf011a0cc2677c43508620fda670c2350472089c11784350e3610c41c483831052073437f887e8bfb04dc11a8239044e08bc2248ce126ae361467a8031013e341c68f8d2306c2)))) (q (q (ReplayFast.packedGroup 6 0x114418481fb0201001e0168006903314dc40c4781848e1e024aec60b29f1254e1dc942e8303099c0c0495187ae50d24a7c49329dd252e16494d0928f129c68649458b4a5232499c1a125d923c62a48c1680d3040c0344345877a4c8a1a1c72729890c562868d0282bb07ec210815d068605bc1a282d7124224a412992d50e5a1a0c07987e9062a2124149891b069a17ac2998932869b1144137826b17b624ac30a86070c26183c7a9859911e10d161a1816f04de106c21081fb04d625944b482530d0603cc18a829312b22f6c4b583452a66166c2cc88c50bfa25ba1a2c41b02de19c44a24343884223ba0aec42103f60c24198842103f605bc1a1892102ba24a21a1c42102de108c1a1827302de10840fd923712e6499491a87ba868707ec4a5815d129d09ee2a18e7e84f309ec13c834506860d324a2c9690a66259a4a1c26904da3dbc2ed8f6c928303ec3cf493f84de09ac0c2818711f22f6c483493d8ce2426249dc72924ad24e64b185a711850c5696a9159062924de2e69142926719c449248f586120cda478c5fd1265231e129824d118d23be0fd83090661238e0f1924e91a709bc1358e2c91670b5c47d48ab91c602fc455489fa10e461241fc8b7236223e2352c6490d4916de30a826f0c0e184c135860f17b60d3c1ee83df20d10d3e137826b17b6185430386130c1e46c493590688643064c03f42dd8e5219f4900927a83f70b740fd8321069e20fc29e88a0869f0e4c19689050a76242a190c1fb05ba0c842db88a1065a03e41a788fd121619dc1a345b786522282190c32103f60b741c9890511fa03b4195890b0e5219f421088f322f62362190c2dd03f60c8434c8439020e0cea190c83f01da227c076872d0852094421b826f04d239fc96a953312ae24bc3f480bb017e212440e88f10846254c74d820b040a0c841a786770e3a148c11e84cd02fe457410f85b7132d0c8621b823b06421c8492788d32852166c4cd86d51325227e39688f323ba19c4481483f872624120fdc2dd03f609ac196826d06561a2c19380e9107e227c134826b2aba229c1d893530ce22484134826b12e24264458c0c3115b3b446238ec2913f20fc135826d05ba07ec3458327045a0cac196801904d200444568e7f0ce222c484c92830ba2023c927889e907f0b740fd883f065a0e4c45985330ce222c245ac40f084920fe16e839303f609ac196868b04da0cac19380e9045a006413580110a8a1524128853d131224a44b9897f0e5a45fc035808f11de26442fe895d107e0eec45a48ef80d61cb412883d5163622d644887e911de1d8408880bb249d229e453826904d6565c134826b2ac9229e134826b2b2e0b041638f5c914b231c2cd89748b5703b490941fb914a07ec45a85ab11ea110c45345ab85ba0e4c2a685aa914f0b741c9801904d209ac008955f00d6024c45388a3125203b412881170eb620546b3847511bf119426048a784de09a4210841f114e09cc7bb8fa906ce3e1a453c2dd0726237c453894f126b02fc39b49139eee3e1c1b28f1c916b0b7447a81fb072609bc00c826904d6004445a898f125e14f4221955f011e46c44b0841f082a254ca03896c91eb07ec19d45ab8a7622ca0fdc1fb03da0b7407c834f0652004c2d5842505ba03e41a7871d072610dc00c860f0022036412b81e3025238a404a90d1092213022d5c1fb05ba03e41a7801303da0ca4286915d084907ee16e80f9069e0ca40fd80d904ae04a400e83930e3a1c5c21b8019002213642d5822b08ca516c04a81710c2a007c2c988e58ad215ba46ecfd1057a417a2d5c019002238a469341fb85ba03e41a786770726239446e88f50b56263c4cb92d51cfe14dc3f489850efe45940fd45ab848a0b7407c834f0cee549c32486770b560b741c9853b293e264247ac2dd072623bc47888e78a7639fa46ec8dd0176007416e839301f20d3c33b954309b211940098951078e4bf43f388692a5e192c4c188e691bb0b7407c834f0cee0e4c46e95430e56094c3c3853b0bb623bc97c898c91cb0b741c9897312f223944bb853b0b9a091c3a148dd91ba23c44cb81d91ad1237616e839325aa39fc3f4853b0efe23bc0fe898c919f093caa048bfa23e561471d48a58c0e184c33a4393820a1a541a742dd85ba0ccc1c9893d05ba24ec467891311ea229412795331cfe17442e588dd128643440f18941249e166c45f48f5919e0e4c49e82dd127600743098e7f0ba2172c47a88dc9227233c16e893b1cfe0e4caa79099127a007430985cb11eb250c0b784ef22b9233e2288393127a244c16e893b0c2a181c309860f0e5a151429988a5127e340c0b788cf11ba07b406293de913719f429d953c8edf15240b1439385ba19c419943498cfa0d1e129878685bf150c2e88e7e85bb244c47a82dd126e105449c8443280e4ffa16ec44305ba22fc137826b17b625040c384151272007c134826d002249ac4a385a10842107c46e817d126a244c0eb815907a23c6c3b782ff1e4d0b76137826b05ba38b449b42dda7fe0b741f68415281624e216ec44311ea251c1c983c305ba2514324906685bb105449c889b04de09a400e826b04da00441978913114a501c49a841d11ba037405f8ecf1db23b7476082df05ba0d241a3827704ea0a62a03c33f280d502e19f891311ea501e1378269076a09cc7ba43938726) (q (ReplayFast.packedGroup 6 0x22ae0fd827911530c2420f8330914b185430386130c1e246c0d288bc913309e40fd8293005a0c24137826904d6246c0f7892f06662f6c0d28767083a24ac45d893111b609041ec87230c9255fc464476784de09ac1ef926a869b11246c28031242d0b8e17189870b322602171c5a30b2e265213cc1f503f60a4c016826f003209a413580111236245c5ed892b062a46c493585f5117624c494c85a104f20a5c0479570852f05741a6427983f60a4c48d85f5123e09ac137926b126246c445d8bdb1256226414b826904da24bc32487231ff640747798f8d193e0b8c04f8278869b00b445d92991262245c00f801102fa109446d832f02b224bc3248f3e862b00b40fd83090762110c4bd83e506662484498815d0e4e109446d844103da09143f4892d10920d342e6942a83eb07ec184801d002207d4221833302ba19c407241f583f60c2400e801103ea0cd40ae80dc83eb09a413581231ca107be016826b04de07ec149891b17b624ac0d288bb030e0ec422183df124224c42db824b2b6a1b2c1619506834b09bc13583dd236100b60fd830903de110c199815d003a004401680e503ea0c52016c1fb03de069418a83dd07d62294136802d05261d9c4b18c17011a256c32685a3201500b60fd81ef062a22941c281a5034200b413a88a905ae250a454c02d04de09ac13688a905fe3edc79191711f8522a6137826b1d5e3b348b88ed6805b07ec137826904d609b47aa8f571e2a3aec7b282d7005a45c20f7c1ef11491d9e0fd82d70ecd229618a81a503f60c24134801d04da004419884110886107446980dd114a0a4c454895911c20b5c05f8ebd05723b62452c01d00220c540fd83090662107406e8443082209a4135826d132e3d5475d82d711550c560d281fb061209bc303826d062a110c199833102ba109420786712a9e307404681c526c615d218ac1a503f60c240f78335127a09ac13791b1132e09a438183151292258c1e78d351f110c560fd826904d60a4c7b18f591ebe1bbc1da81d283df0694452808d023e048c12c81fb0612185400f82690c0e184c3078703132e0c541998675082a23044cd898d08421c8434b81ef039a08ac0c9923111c907be00f801d0c1e06ec88d81ef259213749b9852a91831854137826b2362007c00e860f0e361b8c0c990df039a08140f78559114f170c286856c862b069404688a7024609bc13591b1065e0c52452c26904d6394244ec2d71ecd1eb62e68d688ecf10644ac45f584de09ac1368c08869f07b42b441a583f609a413585f512720b5c1a788c10762110c0d282ff118a1d9c88f841912d6166c4b2476783f60c24221833302ba007400880e503eb144cabc41a59182110c1a789390bea231c1c283b103f60b5c16d81f50b6e22941fb895f08761bec14987e50d921e8c3e582cd072a069446241f5918e0d840fd826f04d209ac7d68f5f1ef23c7c7d7939f052e04c430d86af118a1eb40fa844b0ece2272460c34f03f624e416b85f5003209a413580111ca2023c0918997083e09ac13488c1210e25bc45283bb12bd23060fd826904d63e247ac85b70526257a1a7c01904d209ac008897b1ca20d3c0478123132d0d3e0fd893905ae0d3c4b788c111860f344a448c187820ed4460495f9186166c4af434f84d207ec1848f8918be0ccc381834f13e1317e0fd826904d63d641498f89003e00440ae817d069e3c6c461894902b2238249cc01904d209b40088c17011e048c62f897b132e24e47b3497b83f60c24221897b02ba0cca62fc0110032305c0478943982e048c0fd830904d609b462f8943132e110c1c2833302ba32547de85db1f7532560fd826d05260af48058f291db616dc0fb88e0928709a413689431ed5317e134826b04da40347df82bd1edd305e135826d04d239747348e5292f711440fd830908860ccc30a826f0c0e09ac62383f9084a1b5c4bd83af046e49a2462c419118925964b588c512ca061c856496f84de09ac136926b074e08ac207896f07b2231249cc26904d609b460b45f584de09ac5ed89390bea311e22183ee8beb24e4135826f17b6006413480111ca2023c09189970bea52ac4f8c1fb04d209ac4f882931eb24a6462349f184d2230c4b192990b4e58022fac011003209ac1348e51011e048c4cb893904de2f6c0fd8309003e09b4199815d295605f443f8f1b1f123dd47ac8f8d052617d493f493984d609bc5ed81fb003209a400889f11ca2023c0918997083e52ac43f8f891eb20a4c49c4c478786235260bcf5505823dc24f8c26b04de2f6c22189f0981353741d34b81811a4d8a4f8d48707ed1176018845c933704dc6a882c11a612636134826b1a661e2c1608e1c862b0c544c6499784d609b44cb82c713e10c56134826b024609b44cd9087093a12a425a831513e30ae476a82ff1f810c5613486070c1e3e6c7ca9343062a4d8a4cdc269132e3e3425a8f88932f09ac136899113270bfc7dc82bd1ff5264676782bd1de526360fd826904d609b431b895b052656247ac4989845e34f24c1c22322c125fe137826b1af12576301895c92f30f549dc49778d9a479a48ec24d12391656391859492eb0934676497384a644a24b8c9f118bd06260c4913c92db1cb4a8c49698c723022142c6250509259e1f08b8092c3187c64a4295832a0a52346c6d10df513a634684e88203) (ReplayFast.packedGroup 6 0x177c4d98ad9083e10545f48ad50e0a20645788c9787da1bfa40cc6cb0e2a20645698adf011a259a63fc3cf154530fe12683d110112fae11882290af208442ea826709a613f422a81f719ed2fa613385d527e115e62ea82670bae15e4210842300860d2438e93a90add290e71383751a8d1c7644b8d251a120dac68743498bb23044605871d06922fea44bcd2b1b5e0da46aa471d982214ec605457989d6175c2ea8ca911c913f629d8aef0b9a322a275c6110c0619d2269c2670baa176463f85cd15d1134644b8574899f1084aea4267a6a215e427c84fd1bb64d442bc850109f23874275871d047608dc2eb87190baa1764313826701320a4467b8df327da38546ea8d83064e19d437d86090c22124400b94fb0ad2106c8b08e11146e16bc26882d7187e166426744d18bae17545f58a430b422fa2133d3510af213e42268e1d009a1c642ea85d91c2a388437d861b0dd23254708856b27a611546cf82670d5e4df4438884f09a2134c64b4c958bae17542d78cd88af315e46eb85031c0515e62bc8e030c9e141c6794579992a1844701850719e6331425f8def024615e2662c4eb198a380c70e85d9099211d404c82c30425325627589fb8c4e19d2275ce1d009a32542ec85d513f613ac34c8e030a0e140c6798dd7008a193c2498d0d020e048c8cb8cc51a7e0b24014861f19d934362ec85d509d6387438c8e090df627fc3748e0e99db194442f874f00f2013c0288098992b325427e850109f233b46ed4cf582623652676c64f19ed325627e850109f2113434c8ddb19ee189c02289251b06196462f8c9123d2350a648c0450c4e24946c182651c3a013424985d70baa187c3288859109e388435786ad1b3e4ea47084c5f808a387438c91971a860b2415e82c719921e2c6de8123121e388437d81c52baa3854374842308aa0dd40e949fb8c12184430987668af3175c2ea89fb1a3215a470285791c1131060058d00987b186c30f8d54982f4f4c6ca499b8b9617b2367cdd9133519be36794a28cd319a433785b6951317540098721124719ac3398916899f31042678c3c91e72df42e58b6e91df0cbc43f48b39cb24502450c8a1151a166454448a18b364ff241fc0ff02062292209c923032e163a134c6e9095e44843fa87f110c6436486b40dd803203720aec3130e1e45e206ec0dd02ba23da06ec0dd07620064137826b04d20f441db890d24d623e2134c0dd00320ec441f83b90e06243206ec0dd003207ec4778443082623cc459899481bb007400880dd003207ec184826f04d2228447988d9066202fc2218c099d823bd41b58edc97bb0dd47964a53803220fe137826b107d27c6137826904da3fb41b18f72932f061c6bd499584de09a41368fe91ece0dac7fe498d8b4252e24c3c255249e05c494249818032240a4bdc5590b1d23d634c88f492df0064479496b81e64b4a4b2c61503950186032806092c71ca4912495f8182451241dc465107615b4339866b0abe16da4adc0bf12ad2566400821092a3095c06c89499236084208ac1150e1a49b43ad4943a196458249ec103004124e62a1912a9263033c06a8614925b1564a6f92c89257396487a95ca9253153412891f6924b02ac96d931b1ba9248e2c691410db20d6a056c0ad008a143c07091730c4e19740b786749007200c23c45578266155a490c01911f91d8e3938343077e1b34a00416d848e33d20b2c16502d918d612480730ec65222228c63529c1077e22881de8233114408c41eb88a207aa48fc4511b89246e2289278922f1144ad748e188a22f72469c45128c91f7622887dc918f1144a6748c588a235aa461c4511abd2306228930e83bb11440ee48bd88a24c4245dc45125fd22ae22891e0915311448d548a588a24b3206dc45101b5228e228914c91331144905480188a24a4a3b3c45123851a1622886848c2f114485f461588a242f22fac4512181008622880208b6f114430b44dd946e09cc18aca5303a50a5e2ea85531a9634fc6a18d470a323242063c09f05fe031a13cc6150c0e184c307906883eb061c0f6c5a12159006600c81ed02bb22a40fd401983da0064016815d0776107c49041ef89ba25020aec1ed083e00b40f781ed0832247c00c813703f60c2413583331242057446d8013048a10ec3f287e90fc21f2c3ef9157260e370c49589290bae2e34681892303ea48ac49287210daa24c432685411fc107d6266892d0e0a24da0f6c01903de04dc01681fb061209bc1368917076a07d419983311242057421288db03da103c122892d046210ec3f287e90fc21f2c4249157252a370c4958929239e1a4c23e87210e5a234449186d50b4624c20fac019005a245c1da81ef04de09ac2218fc5067e105448f401983de00b4137801904d6004448d8279122e0c542fa91b124d622ec1e681f5052e228c04785b684f300b4135826f12362f6c49581ef03f60c2400c8011114a06943b3893107b207d413c83311146023c22185b780e239aa13cc02d07b2106448f85a10d96061c1b081ef03f609bc134826b02ba0cbc46d89210482075c930872712a256d422082c900de1f943f48f571eca20bc8f886af1002429a0fac02d126207bc0fd830904d624bc199864908863f520f7c89904f207d40fd8293005a09bc13588a511560cbc48d81ef12421d9c2db83a7126205fc111806b2b69))) (q (ReplayFast.packedGroup 6 0x306493b43818dce1e2c0028e1d025a0e0422a820f0dce38743c58005025a0e0422a8d371aaa30f413384f508ee07146a584ed04d111de2218385008208dc38c9417075e0fba1c0cd371aaa30f413384f502a215cc4a693d30fea34bc38e886327d104b613384650c9d001670e8c3d04ce08a4118838108ca001466e80cd03ee054410882670bb2350c3388ae0800b38742eb82290462176415e80051a0a03340fb815104221b1c0968cd727da37fc5528477154d1b1e1338465154104b625c8e20800b387415e826708ca0ec427a82370bae1c64002800708aa1bec67e8a770dd207148b0851f0aaa12ec651400782a20dd401982830f26218c2b793d319c64df467e40059c3a0af4026826709ea03340fb802f06ea32c414180050f1a1e543c990cd050e1d5c4318f33054e000c003842f01d6092409686c68703387461e8735057a0e046f68ceb019a07dc0a883750ae632c49e98cf487031cd470e8c3d04ce13d42eb85d528e21fe43cb9277070234140668151275a225a1c0c375019a0e0239acd551a6e337406681510e6a15cc4cbd3d31a5d25fe323864b1559253630e803508c523ce65a91751b291b9e8e985d38c5615d22d7cd171bf1069e4148ccf034e3482276c2910dce0b0c65544d38c424744a3844999c66352c6d28623006604c43578d3887e7092c4cb4349984238ca133c2670692126468985d509da25344798be909a60fcc4bf8af70b5e12642ea826709da25344798be915ee2bb45e181591a36498c2e98d4295ef175413384990692134c68984ed129a23cc5f483f312fe173455d832f13662a8c29e827300e2350c88a8cc887e709340c3859b0baa1cb41e48d7715da23aca0c853d23de26cc4698af1065a1b2c1f98ac891e7126468985d504ce13b44a681870b36134c1a4841f2a0a25fc47991ef28321f943f4853d0ee206cc57b8aed13ea07cc8f8832d17cd2bde24c84d30baa099c20f897f1a2613b44a6859b069223cca0c853d0832173455d8ad513664b7c1968ac892ff515456c494da7a22832479c2670baa0f4c27ecb6b0b9a2a8a24cc49909da099c210842309fa1d963b28c5314d20f445fd44fd89320ec42bc4499884612641a4826709fa253446981d28ba709cc5b545af8a7a0cbc4fa44fd884213b41a484fd046e15e41f7897f11a515e638c86fc89fb126427682670baa2f1c9ed83f911e609cc69944998932175c13384ed1afe1c941a485d50bb22dac5b38b69143e1b2c0c3824d08422d3ca0c91ef13860fcc1968b1e89331084133834909da1b9427e842304a6175c6bf87250dca17542ec93db07f234cc24c8bc1177e2f0c51986cb030e44e44e7832d170e0fcc8f7449984a6175c6bf87250baa176413991ef181a303c6058a4f0d96061c24c83f317ad13f62768267175e108c5fd83f904e64f6c69944ed846e08c427e84ed249d13f627e870d0af20d2413385d509a62bdc5768aa30b5e1a0c6198ac90b32174c5fa832b15b12fd68f787e9109253a419689b28ba7099c2e983d515b12fae027809889fb13f4118924f046e13b62769161104f048c01c8d01012513b64138231249e05c421180430baa176427683490d3208dc8b0808b011a2f8c9b585751c06360c62f844d0cb23242413c23102e2209c92784210836108c13382370bb22fac62694b70a7a458404689e097d717842ed80430692099c8f787e90fc221243e98be31a422fac1ba8e3297d717542ec8b91181e302c5fa92e129d22f5e5eb832d13ad2f8e6a585db1a85226e00a8092904f0ec411b8229276513f62bc82670b5e2bc427e85d315b220661ea8aa28ba7099c20f8c7f17d113f62bc8af704ce16bc57886cb0e4a16642ea8aed1576174c56c841f17d22a8c13984fd082a2b5442b8ad312ce0f8488a8d328ba710a457b82670b5e2bc436587250b32175457685d923de1f8442993470b6a38222d7c7190df515e61a482670e3217540f885cd190a134c2bc8c4f103217542cc85af181e05d42e983d516d5174e11b82290baa51dca0c8c630a7a4e8c4fa45af8baa2f0c1b0866d0512226c5b545798baa099c2e68bc303e2321411b82290e32107c64b8be9191a2dac2cc827309fa072c6a59445039913f60b988111a950d2613385d50af205441a481f109a616bc27e8d130b9a322c4138c4f019a174a413c7190baa54d42cc88198df632322e9c2470e32175464b8c8d0b32520c421877b03f2075c20a8c3a8b5f0d240f884d304ce175427e8d130b9a091c6458a83070f19f42cd9536869320642bc817104ce15e440c842102f22fac66281690baa17649a384eb26d2083c20d8349070e0d742d78d471a5e34dc4138d3e8b5f16bc1b58e271bda33c470745af99c636846cd8d9517c616bc2e94cc582d2012c7198d4b09d6106c1a4835d18430dac6d24beb84ce175c38c86fb272923fe0c39116903315e40a882670e3217542698af715de13f433e8819141a0d1c56c8c9715e2166470a489b84e6352a40cc2670e522bdc269859b030e09342f59117108e21a440c889b15b1206613383b10e32107c5f483d10bbf1bfc578457984ce08a411885d50af2084426984fd1a262fac577867d0bbe28342cd8c208bbf134c33e87290baa099c5768d130e32177c3c38ad9082a2b542158705192e23fc57845df8baa099c5768d1309a61c6410b825104a6) (q (ReplayFast.packedGroup 6 0x147a04cc4cb14ed01ee014804f057601ea026c9a90b3226aa01ac00b2555001e005914a800b14f488e40038132057c8e980030342099c2eb804d000a001c2b6846514ee38cc1b88d4a800f02648e9804d000a09f41b08151019a000c0d093d302864c5c6714005809a02648e98005006a34cc6e7856d06d6001a026c0051c3a214404c91d304ce13d402680351a66373c6d984d10d56134a026c09902be001470e885103a605e48e98c3d0006068402682370bae04ac26886e70c161aac8788a77092604b48da878b237e0ad2096c09923a6387461e826709ea217c42e876910c6448465f8dec8257057c00181a11c3a099c2eb85d508ca29dc2d7871c8133000c0d08e1d000a099c22a812b035615bc9e985751c6602644038da508de0dcc09886af2bce21c43e1834b071e50243c5412b8aea00d6133846500060684002823b046e175c11482310e321c0453b88288007387401a861f04ce13d4001812b058e04b40a8836f221a15cc2768c16825b04ac00180350bae175422a812d06e20d8c3638dae825b387401a812b058e000c38c80050dfa187c13384f50baa13b46f686eb03a605d40bc93b68257000c70e80350c3e001413384f51b66373ca3887f510c64fbc6c8836b0d5e2144361402b86fe4d72003d3d31b21000e0028267045208c4232802b08aa000c0968296800700ac22a826708ca387401a861f058e0dbc4b08795050e000c0fb84630c9e001a015c26708ca00ac9f68719000a1bf401a8e1d0bae214409581d302ea29dc2d78a7c82571c6400286fd0ad605440668e1d10a204ac1b8846282570014133823b046e08a41188db519ce3704414850f192a36e2015c719000a1bf401a802b1c3a32e466b83710dd6074c2518175234900d6015800504ce08dc11480350256474c1348cbd03921194251c0050bae1c643808a77199d09a60958d1523a600d470e8005046e1c643158db30ae637b49e983730756365435795e710e21f0c134446384ce11943278d04852f339c10881f71b7a17642518ae084d34cac1c78296825700d470e80051a6634dc6aa812d04d2337406681f72bce0dcc41c8874806b118c01a8d151c3a187413384f51a9612bc095912088c7387430e826709ea118c3fa88630a4200146998e1d1aaa09a48524521a3a621da28fc36d23910a5e8db878a8257001469987f121b238740668cdd025647ec6a5412b800a34cc3fa88631c3a175c2ea85d91aaa09a465f827d1a5e35cc9d482968057099c0958d150a3e11942908d37005615e2290c55304ce147c2328493005215e4290804f0bed148629080510bef4c646f645799c3a154c165851f0926013413384f5111a2f6498a87f90dd615e22a9c2670a3e1194249812b1a2a387400284f51b6634cc446802b05924f0c3fc85530bed15e657a85538ea24f3228fc12b1a2a387461e815f00d6001411d82370bae08a411881d110a229dc4148d4b1c660dc4adc88d682bf00142bc412b800a1c6409587010a3d04ae0a8856f27a638740028267092611940958db31b221874098917d06da373a095c26708ca124c0a8856f27a6009c0358e1d09ea04ac3a6875122161fe4479813106ca057a095c2cb004e01ec0958bea8a3f05442b793d3045208dc03580050392009c70e823b0bae08c453b8da5105204c41b2815f050e21d471986af197d11de2a8856e84fb0d9c1b18d54834f069c1e683c714cd069e50e83c91699026611d8237045208c40d34005800a0a4413e80991c3909f6133827d08ca175c2ec8005237a13021bdc03b02f90d26210833a84fb11dc2a980050bae1c6413e8151281e387437d80cd129a17ec1a4837b0a3e0b2456b434982a2154c1bd83488bf7175c2ea81d3180630142cc85cd19fa083c565451f99ae0dac65a427d84fa3872251c67104cd09f611b82290946072c2a982710bae1c6437d856f14ee15449e98e33199e369413e85fb2676235a251c4770aa609c4002826b04ce1c642ea805b1c3a1bec2b784a30aea154423793590bf62ca44a881d30ce25072251ce1d093e128c70a44778e321bec1c2857504ce201c32784230ce20ddc1b084f50bae175470e847709462b5ca0e85550a3d11de2a982711c3a30f422a8267100e17546d28cfd08ee04c40fb941d1961253625184a7199d154e2a9894d0c562f8a4a6cd3723a615d22a9c26709ea001414884590aea134430191670aa6352c24b8d550c4244843fa88630d56395470e4897a65643dc13e47358c1247ca2d7ce150972127c2d78cce8e3b155463c46e789a21aac13384f51c66378c2698d4a8d8f4ea42b645fb8baa175c38e93a91486347224cc67113cd11de2b793d31a4233f40fb84988703218c13ec62306d64fa2134c6ad0d5e265c6a34005870209a401981511c3a1e2c15e86e7000a30f413384f5046e1c64289857327a60ebc38e84ed050637b46ca879304fa1abc43181a10d86110c9c742699c3a1e2c1c082bd0dce001413384f508aa09a4107851308ee37b485081a1038a4c5466b42698dce387461e878b000a0e0422a8e1d0f160af413385130bf60dac13490a11bb612e41078477038a32f2134c2670a2611543c58e1d09ea0dec6ca820f08ee06840e28269262a333a2fdc2670a2638743c582bd09ea17642768ddb041e11dc33881c52942279c65e8107009e12e42fd44eda8e2) (ReplayFast.packedGroup 6 0x50b21a0d20306821cc26fac0370c620af460c4c15858630526f9c4fb10193436a048d0c800f0a2440885ff000d369631b808d10fd12966d28f971f46129472f4def9ffe39e42548e7c9bdb0d849ec4deb805a240a6f1c625057650e26edc4652729203628c854f101a4e426ecc46516dd375e12c916101c9374e1ec83d315b9373e2d393fa9863505428c8c309b8b0494601800112d137061ec83d318951ff632c80a50a321ff4a0a4d0da85a185c6864dbd852630926dcc3bd11f136d62cd8c609b6700b44804daf8c2a008409e81cc9b4b3e6425b849d1cb53686a9a8b4c9b3f50645a64d9baa6a2d3a6ccc04702ea20426caca1514360f2c5144d919f5a0b2c7304cef85620abc2ff939280c301840e983d519dd360e72886cf08aa0ac26bfc2ab004130f66128a7318ce310c0c285a721592f8e61e8be306e23d1a6bdc6db075535e636d8a569adf08cc11281cc9ad719c43a44d6981664fe26afc9c900e62d926abc15903a535562ae858e9aa31c8c37b40db81ea036a2b1c5630ad905360a6912e9a9705ac0104cc9999217ea6a3d2d9199e4d5c07a823c9a87245c37d4d3f80ba34f669382969a7313dc7814d37a8622a542d18a7a9a6705145b54d2f92d21302072c0a901c934ae339866b0db5335e00a8cd69a4f114424786d90ecd3496270879e9a43108c9404d1d884a337433386db0a41346e000848e856f115415b4d19871e345e345830903f610dc68ac6670cda344e36d82969a1f004c212436d9f1e3dd41b68f1a9a1b0eb41d7837707f132fe18481fb040e035465f4d0b8dae0f7c37f4c9190220a240058c909a1332a4a6b4d058d160c240fd8437184134067158b4899fb115415a4cf7852e115436d82b499eb0e6c14b4cf39f0e3e0c28c8f8488271cf42094ced99a21b742db49ff9bd627fca618fae99d7120c31f4c4d8a7a3132673c68b061207ec21b866d1841338e228848c99bb10945b5840e8db71b7c36d85b694030c240fd843705da102c30a823c809b28040264cd983d617224fed15b0a8a27f265eccbd1de5335e00d819e97cf04645f34ccf881602cc86a4cc9881608f2662c30903f610dc33586730bb216da65fc4370c2a055a65eceed09563b9a0b0d1c502c132e67f78ffb09563fd265ac06718bd32c648b86fc9363031406189b0995f526c7764cab9e1e53dc77d4ca38f3e572c6ef40bd8dd6186c05e4ca1816a36a264ac6e30cb532462ff82b4990b18ec8a34c83852204dc28f83a10cb616da63fcff51fe613e47fc4c71abae46f262fc6e1033a02a445d40ad815a35ca627c2b51236185c11e4c3d97c63c7261dc69927c930c6af5854e9853067c11e4c21922e0a5a070c0450a26038260cc61d2465305e0e381bf0151305602786311941303e9cd9414981b02a40704c0b89ee4f62602c91b0479300e092811d0479015e02b9494829f08b4119814e9803185489f4bf7a7d62e2c5c783bf03a5253e4a794ba97eb38c40e94bb78a8e2eda5f5c36f06e63eba5f4c145033d2f9e9b2838a97c70dbc1b98fa8976f14dc618494f929e14f45db4bd98cbe52c25ebc02f1add08de11b81d2979f02d405885ae8f8f1b343e34bb99f4642341b5902696d7147c1ad495992b214dc4ac854718292cde638843c963f26fc29e8b5c95ef16bc2b742378b4608da57ac8bd004215a40688acb83d6139405c4a4391860a1a4a8c17112a127fe6f5837506d240ba4d4c9a906de0d8c79749a99e720da480b49979d823e2c0fb8f1a92db3b4415c8eec92b3301c29d8c00929b2f3c5de8599177121c60f481e50041080e2a4950281bf01040dd81c1015221c406f8203094523ce05a84f0905730a45fb47c785260f0c88045bb8b36552a226c54712d910162a49418862310d40c8823c830319fc188415784b203e411e413b8276151c4df95f31c3104ee5b189c70a6e57cc5b940538e0a091c2d3942b108220dc8a1844d03b216ec421877b0fa621143e5842b0e4a07f46ab84050806383496180a102ae054c0c09345222220ac02987c725e604ea271c55909c521de2ac931290eb101c882487181ba02a402088a901bd217e0c981cc90bb1894a38485182020c9a41cc3170cc9018e031805f0479205e206823c901718848ed480786da4caa400c03b0d691e66082916c8f1702cc11e474d8dae527237ac64907b21bd2390c23d12361ad238ec7170c72250424647198e321c740d781a91e351c7672b81ab1c8d1c66aac8e6080c342bc59181d3077e2c9a000c00100c1114600084508dcf00044ac46c78002558a361c0012b851ad600093ba8d370004714465b8002196a0efc00103bd195600086548bf7000459b45f780023662054c0010151176600086b4856f000415b45d7800248422eac0012b9d16be000911a8af300046e94553800237d2290c00124d1147e000926683c300040f041478002051a276c00110011346000880a894700048ca446380021e6222ac00123350e3e00090b08697000487e413d800204f209fc001027d0a5e0008720847b000411e428780021ad49cc427d807646ea001cb5d16b62c745a3881716c10006001800084d30f5c34d426793fe320c29e89f884774d7ca0142378b32300a096c4b3025908c64388cae8453076470941c988860fda0afc0292719050e2cc81d2825b0b24691412b80520aec68540cd8c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45542a94d1d8dae1bea601c207180524c612c81cb126242d268dc4511a3533ce28284a9176922ce4598bda99d7000c51b4c2994662ebc5e08bc70496347a001c0030e8b1d148cb4a679b82299c1ea8a7c9553186c60a496ba0ea41c477e4921845e172226dc22b0172185a22ec03109b61172483c5cb0ba22aa2482c1eb11e523e63338d4280070cbc338800281b7036412b915504463074094855301b508fe06c8c1d183d07d60c290ac834b3714363402d8a0e13e42818ef68023128c61440038006199c3368d05034a4b6c0918d430176004413781fb124200b4aa78a43081e05bc12988fb12d624120d2c66d0cce000c0d2825903ea04a42969155183a352436385c9122e37ac0168dfb120907d633686670006023437d86d70daa382c48b91cf03f637ac0168db311f2241c48285410b2e08fa0d2c1a508464dd400141a58cda000c33394871a8637ac490802d11b239dc2e891a8800719c4001401d8c4e132a001c32f03ea096400e8003086a06440d28ceb099601146eb4ceb8cce3074094852d17ce35246f5802d120a17246fd41a583ea0694001c1f504b200740018ceb19e60fc421183850026338c022811d22e6290c2e4856f17be4c741434ce384b2338a679d18f045608d411186c70992073c6e295171a0533ae001866d03ea096400e8d6b0c9e338e11181ca98d7401417f8fa48007007426580028af3002c52180008007000cabc83f08007000c2bc84f31a0515e600e832d1b0607d412c8cb70af2000ca7694fb0146338a2bcd1cf1bbe2d6caba8da080070cb433381f504b200743549155183a04a429682970af203dc6a485c909961c746ef8ceb07e2106421180032506398c63585cd0b962b7a635cc630a6631aa675cd830e3a377c31b860116b532de8a78ad683eb19c40fa4b5f89924eba245d14b0016290c03141f589160cbc0fa482b9cb213220facbe7005a07d45f3448b8ce20cbc00e83f7065a360c24581f5921a24846f581f5116e53d40b788d8891700741fb832d1b0623bc34c81070916124c4158137196e34c46e58dcd0052188c60a482b803a0fdc19686a91b06122c336866711de1a6408386c719da56ac4154a43a8223072415c49309923a24830905f1f1242e430d8029182a3f42245c3f72ac2122c50e8b5b169a2d946d0957529ea05bc550448b91de3a3a00ec01d091619c404681a5865e2f9c490802d1bd636cc0d2890d11ee1504717448b8ce2122a24ec82b093a4204835849f20f11276adf849d20d9122e00e808d065e122c490802d1bd636cc47c890d0d370efc2a0816289170cb400e808d16e2122c3328081023e048c09386a9065e19b45218d3d239e36a400d80b50d362d7c68e4a4396e204d4696863f826a04dc31b863f0aca1b660e285748c7f2d6c6de8be08ac731842cc8c66891719b4333801d0246021c19686a9024e047c6818ceb0fba0204157808d0db2122c2b68a430e3608bc31f80b90b6e158c01046d98fba1b6486f80b90e3641f401046d98cda199c354822f0db233c666895c70b6d33ae9ab865f1ad231fe2d78574803b0cb400e826b00b62f9c1574c3d9dba0bfc7f449919ff63bcc17f8f8c8acf4a642b383c7079e29c22b3c56703a50076338801c927f00fcaf143519fee4aa47c441e78952449208cc6dd0c7d007609386a9065e0d4408c8627097e473c0fa801d0cba36a49a3893f016a44dc5f38cd70b6e223c38d863e832f065c6aa401d865e0d4409381190c4e022425f91cf03ea020c08f81230d520cb40358699020e199c00e92d917ce0fdc47781e683eb24840168deb116e2414a13890c83cf124c49f80211322079c63f81f5106a0a1c09e856e803b199c1a88119097e473c09386270926048c354832f065a01ac34c8107003a2f9c1fb88ef127e335c6a3899118fe07d4acb8fd309f2141c77541f583ea56ac9548cf293234e54ade904d208e3fdc6f98eee927f40c42db81ed8dba33aa08cc32f00d604645f3826f124200b44c88bdb116e24fc48681ed120d2646490802d116e0f5c48649899f923e0415e904090530b041638f5a8acf0f641ea8a4a8acb4e0482a85051de109e64c88ec0823323bc19783f706a20224041811f0246049c3548667187a343408c8b8d1a06473c23f856509e2159c6f582792259159e3b3802103d6159c2e345658036335c05a88291312363208cc3f71a1a130408c8da9268e02d400d801d238215940cf8829047a26266e385031b75159624185650ecd20a60cf93951051046668686011bd61b6405c8021023215d236cc6a9045e262422887670db2124208cc119027a05046df8dc71a6236dc6788d8e9a1b3fbc77382ff1f010a161428dd0987b1aa4196812f26ae351c697829686a30d445b8c62726c50d46316835100162dc45f3c4350d5234525b8c8ef065e0fdc196942d25b218b409186a900d6199c5b88c3d0c0236a427891cf02de34fc11784330b8e2f9c2124b71a06e32e469f8ce505fe34c21a8d42d0c5a0cbc04a805d00b2473c6d48e131a1a0d4436f876683eb28845a88b7503ea2dc2709c123065e0cb41fb88ef0c0240dc5f08c2518ce29cc5ad8e0d18853846345883c80c342bc0304e099cde382425c84ad2081383e30f91229c1b0a4c1a24e099d0a12ac7464e05827a051c2b84e03a2fe362a6ffc609092137e617c80b321be) (ReplayFast.packedGroup 6 0x31726c1cd2d16ad344e21a8d128e87541445095ab0cfa1d0c2e88dd3141d34e651d83d31625109e36f91f287fb0ff45138d3916ad0ff621383fc9afb4b9487d4d7ba6ce2f12399c7332b5135ae7c385db1f152bfe29d88a092ff25fc57f864d15553556a278de50a9a513a6a4c8c50a5d351e02a8d7c9a7f2db42a689c09a7b2d6c633864918c934ee577853b15d134e61eb8b7e9a67299cad64d2f8c4e14349b14d2d8c96191c5ac4d2995de19245784d038db62382679cd2b19e3004c14b4cef9b462f520afc2c902bd23fe2cd88fe99db14d4a2b42dd8a760b72673c66719cd332e11a8d32997f033c65f49dd8e4e332a29cc53928cd2576308895c82af10dc0ab466999da19a24b4c53f13b90196032896899db000c06e48cb8cda199c00180dd0b6d059614881648e17232c3854ceb8e46483225ec5470979334694c8da6970b10b45c242698b4209a241ac4311069313616190e29177535445d49e1989a27823d4c7a92079314e8298eef09f64132614cd3b20812fde006916a8af315e4ad24be3815e02cc2d7496b97c64c7a44dc00d11351cce399896a9797075c9614baf87a6293234dcd7b04d60e9a27fc02d21063c1c27f9074805b00b434d4b898c1200548a54a4387aa0f4c5464a35834e2ca2470d4d511c123be2b288ef0a0e3b9a465d5110b4e168c465498da8322d3a0a4c149047925ae53483bb14b9254ea0c8c529263064c959871b19e123be2b2903e916b3bc427d904e8ecf17642e147638b4e16946334701849a29a234dc96b20e234e2343c6870b2e169454046879b6a29ca31fccd10ecd014e2e680528a4333b414b448b917a437a21dcccd04b2018c0ab914a868b0e2c197c41906bd0cb613586db071d0be61e782bb17650886031914a81ab033c06a80208307074c0c18a2a834b08842d381a485770f1c1ea81d285370fac3814221979614cc5e341f587a650620d2ca330a6628d20b7d59d273e3f9415d8fac82b71c9c220411983ca230207bd14f1299000e07b81a502b6000c6968b1503ea04645818003065e2c241e5956d283205bc3388b0c82df000c29985d1161e05bc54b41f584b2000c2cc85a316222c2c046914e82b7000c08c81a516060cbc58480f70d32041c508824b079210ec3f287e122ae0be40fa8b150e4e169c4a9815b0d3507d60d28003065e2c2408c8b0314220f24125843b0fc2455c17c80f7065a0a6c586822103ea05fc0c29321160907d658183c9049610ec3f2877112de07d40d9815901b62a5a17cc003065a1d8c580415b8e4e0f24125843b0fca21f4417926107e64bc4853954d131a056c35f91908537000c1978b0914220f24125843b0fca1dc4110829b1b0e061ca558b108537000c1978b090792056454b94190a6605bc58741f596060f240358127023e07d48568b0502fe10d414d86c5047a147c727422180061c0436a937e83bb0c4472791b0834b046407b8221034a19c40ee8e510d9e0964001896f065a0d14245819128f617fc304860b0d0e1b7c6bd85212819077612c80431022088c91641a583ba19c4110808d023244540918d2d01ee0cbc196800317ee4c9413c9597034a2dc44c441a58a0a33cc5da8b87175e2f1c5d084ab03490886338811923ae18fc001832f023203dc4b7832d17ce394415782b1068a005400b86090c16088412b82f906b622d231fc671023244540918003065e34b407b896f065a2f9c2bc93250c7e09e4acb85071fa51d8e1488e591b86473c587469b96223a74582411983ba04622fccf8920be0b24744423b805e08ea2bcc57917660f4c51e457987aa0f6451744559712370c5e543459ca21b3c15782b70016290a08cc67108aa18ac69680f7065e0cb40018119068a33bc7288b09162a2c2c586869b16090d160838493099211d472c8e5116122c5458292d50d9a1f943b8882f10fa0d145088259229e463c588817f0b3216121a2c3bf0e5a169ca3583451c0e17e47c441198c560d841968003024e4c9401f811908e617fc2bc8175039a064c4a693730236473c84394b32a362c522bcc00311de15e408d4119865a4c94091862b000625bc19786990926023425f8da50c6e28dc08c903108d21a1231bd05f1f123bbc7e8861f280618c415e93968233000c4b78a37206204643b344558ce211522a9d3e72a55115669680f70006004c2118455099618dc12c918f051a453c11a894d1a36154a31bc32f000623bc7048bad177a2ed451894f5157111563368667000625bc9d084550d8e33b43b18d3f0c6d1d8e091806b065e000c24984c1011a369423a8ceb1852159481e4637929a154e1978003239e1274a5986370aa518fe5c38baf178e2e847068a328af355849f39597177a15045e344558d9e4ddc58a41a585261d8a0b2c13708a903de001896f065e234c0b2893081eb03d407b88a482cb34bc1ee838500260cbc001896f02ca234c12c83b1065a19c4333866d034a18fc14b857919da473c4a694b30aa63a645c0849c8c7f2f7c0518123170218fc69481348af3000c4b78d3f0af234f20d2c08d19c6132c2648bdf0fee45cc68181a49a5f0cbc001896f1a5a2f9c1fb4d2d800625bc4694165800625bc197842302ca24c65f383f08aa750645d641dd800625bc5f34165884634746238257000625bc0b2812303ba071410841659262083c1028165037a)) (q (ReplayFast.packedGroup 6 0x2ccc12684211536124c691903d08ca2cac8ef80c5162e3bbc19495d49c07046c14484211f12418490e83751e76285ea0b846b09950d667c49061243a0dd420a92b71e7506e638181ad2b5637440dc8567168656ec14e9141253a353c23a83291aaa285c5148a21133a1bbc44941b98e0656ac0d681b92b760a748a0929d08ea38346a78359143628841298ced1c0538361948d551a9e1ca450b8a21144a267433e825101da206c2e684211409285e394824d0b4e2dd45be89c90cfa03b440d85cd127310845564359ab5609342d38b5923de1fa4424917f1b1624e44cd8aad21a22df20dcc7032b5606b41ac8d4f0372169c50d833b04a645fc6c5854319da56545108677171906e638183591a9e3744ad581ad14522d640dc824d23de43443f48b7d1092266c70143598e0637440d68d4f084206e42d38a17140a105450c833f0e0606b48bf84eb1b160d642e8901a837328a4556824d22fe362c2e885432342454c0dc4b43968628a41dc8a1696870f445a14dd183a6169c50a4d4f9a9e2dfa6d1c47525112ce659c8da29b970d8c1b8902e97df0c6ca804a59a0b20dac7c34a4b8cba3642523ca5917de292c1dd8a4697df0f4c1e08bee9b8b1b0c149833f1f893646462894097eb19ac071407fa172512c03f4bf1a51a3942526d2631e95163e5f88e0d076a0f3452d44d189a24a6453e83cf1499163688990b90b1a163c31d944a8ae310c42b848759b220b141638ea4835b1c0c0d6887517ea357a68ec29d055e3964158819b2b8d2fd638181ad10ea154c68e8bf49abf046c14485f89a3b09cc8eb8d6a928b251425d84b11f1a18ac82049459cae3a3431584af1d0921d6ab0811b1d1241841448f89051e21d400190531d1e34744df8375243a043c79d802b1ddd21d608d82891f1241840518dcb06ea487479d814100563bbc17f8ff717b2101c18d85f6851f2fb458a8b0b0006530482f41ad8e06159c14781ad253225140e98a4d0c9a21d44d095c91c5921d61948ea5058a0afc43a8fac928b370c6e28e12835b0a3c26881ad128a26ec50a854900e63a7a4a2c1ad01ba13441478dd11abe28a41dc8a1717ce28a451386471c6106b6268828f0ace000c19481ad142a371c5998b170cfe25120d6cdd11c62000c2b38329035a28a43238a269c63425c1b883731f5a4da47a541ad87a206b46688b210a8e19fca9b4e2d8a923a7a709d299079e374453e8075135507f605f81fc9abf0f446af4dd19d4e0dc41b98e6124c6392a6e1cdc3253228f41e78a2a9b8b4a64001856704e60f3c53e8a950c963a947d682bf065221d60038fe489a337445b2428f8ace29dcab08bf51b8a4a641da83cf14be4ebc897819d22263a74b03927510ea0a3c727844509a1383650e83b71675382e07c92c097e32fc452683c11651372e5fa8dc720bd36060a4835c945f372c5178d809b8b29dcab08bf5053a23be94c83cf1b8915964778565207534765fa8e8f0bf22ca24f1c54d139109f613e8571886e0cc62b88330866740ac7a483691f5509f64f183f907ee09f404b80030666049c08f8e0c9903462487a49e39a3a278a624c03b0ae9278e13e809700060ccc08f942d13c60fba60fcc1f09b1278e009841921aa0e3c19348d398961924624427d84fa13fe9ba83f885f7151429989e284fb09f470983310d52467c5fb88d3007e023c080805b064e197c20c82fa805b00b427f8e0b1901384e13e833a9c0b423c7ef82bd1f49308636a8cf091031de432487a5110235421cec42307f109f6093811f000609f4199830903f6381432f831b18420e741fb4e0580060ccc093811f1c26020c08f949f1c0930862608627184138a631384c09c4f3c947a282bd1e393266392872b193138161938c850df5234e13e84c08ae3000c199427d84fa24fc4698003023e049c1998d1d188e42e41c2949f064e333c11e8e050ae2162400848d3867609f406e88d29c4331543aa80f09c3b1a54a874e19827243d270ac6932a1d09f613e83330676049c08f8e1387f20fdc706c013073b0a5c1ce839b047a333c1934e0b8a123c025e4c47f09be16da13ec00300ba09f449f8574841b14dc5e44207841a081c11e4de79bce3962704c43502924afa591c1d31b06074c59183c5142937ee1ae94e70bed37de9f983c1174d37ce2998bc89bd700840a4c145029116262c484c09bcb243445b83d711f9375e3f68a1e9b47285c1d98a1a983f078c60f4d8387b2368a696cd2d1b05374659483d1143937065858bbd0c922eea59cc3cd16712fee6e08bfa9b9b50645934dcb971e28ac1e98b0297f7293c1e98bfa9b8f074c6e38b290c92301a6e3c64d298d34f669e8e6d16da191c5b74dc5876a297a5a1d299076e2d0a517c3cd078e28ba52cc3cd078e0ed452c4dc3962a50845084a6f94d614ec5374dc1879a0f1c5344a8ba672311253ad59914ea14dc5454dbf82b206d26dec83d2be5320677c850120dd27de8ad89f70a7a32026dbc5450a86271a6dacb6716da14fc4e04db38d7654fa6cad4530a9a14ec4ec4d81a84628425d7c1b5049a478a596cd811b0928d6596853b1665069e51a81a7175e2fe22b3c5671b2a36cc1eb94e29b6737dc5ac4da78baa0fba6d2c5d519f90bf6295852925ca089411982fc9b470f0c5234da1934a15345424d8d982215344eb4d7d9afa1992696c64d1a5a) (q (ReplayFast.packedGroup 6 0xcec07c83268a174b9419a42df85be174c09f802b0a1609c4315837d128a1c0c38c84cb14f6192453e47199e7e410483380cd2039142e09f85711ca20b7c285407fa28201fa16fd36905bd0c8e7798e3f05863b3a16fc02b06fe04fc72887030ba60b7c1078719099629dc897858d2172156481b8a7914fa29ec50585cd0c92418a16fc02b027e15c4728832306fe1c0c2e98361132249fc3748a950c96108c507876305be13d40d24763941e224c16fca95150e107c16f8a708ba723542e9876291ab4da43b14323a7120c5c20884451ada4bbc1918297074a33223b1c02b027e1c0c728841f08460cc418f88d502ca169c2d28a7728622b9ca36858d05be33143b148d5827e3944015841f06620c7c19d870322fe23545c68a8f1266267e2a1899a91ab04fc8bf87030b4e53344cd41a5a4fe069468686210fea218c99a8c3d1ee9224e2b584650b1a29da38cc56b22e616346f384c914ed11560d781ab08aa1c62409cfb5058a3aaa285c02b09bb0e2c20c841f0ade0cec9b283a119e111561638e4c835b4d942b741a59a1a554c93f413f80561c0cab095ab1a9e06948bf8d8b027e108c502413f8a8617440b680c512c619f433f8843144204fc50941a58e06353c01585a72b5655848bf8d8b034a108c55641a58a8617440b680c512c619f433f884316ea2c8409fc81308fa42ac266850a809b05ec6a5402b8e0601346e181a51abe1c0c0268dc3034a04fc744802b00061a640d684931372417c22d861f0f1e43649f28651208e18c47e88e59062b3a242659053021e14f42a28eef161e2c3428790f484d327542d3899e834b1c0c02695b3146e370c01581ad099613743158465034a266a026c02b0e0606b402682691abe159c26584c90c5611540b74269809a09a401580030e0606b44ce8a2909960c542b3832b142649542328a1e862b013474482690056000c4ce81ad11aa132a026c02b0e0601342b38893065626841e78d83053a0c524d0d5ab1ba20a745a148938e0609a4514804d0ace00ac0d684cb099218ac728845586563962026c2690056000c38181ad08aa132c264862b1126266c026853d0a8a376c23e846514fd0136232804c9337415c74382c91f0d224ead5847d08ca270ca8e404d800601344d284dd0a66269a22ac2690056000c38181ad03a628a44d58273099613243158e511cae3e1c72c82b3021e14f42a2831d1d822a34543850f0f3d09a63818455253209a40158003035a224c1e889bb22fe1fb42a2951a912706b43818455253209a40158003139245fc3f680c30a8a3c149d38f4288ab06b4381802b04d204fc22a8e8920be0b2430f80290006124c82984cb09922354449847d08ca270a46ad053027e417c164810f0a8a3bbc00186a90a260384aeb916e912711d40018699138a30548538fd1106639643f5832b0b0e26f222ace8920be0b2400189c920a6132c2a28dd884d300ac38188930b4e1c0c0d681d308aa09cc0dc802b00061c0c0d682691ca21c64945858c88ab1c0c0158003139256ac0d684cb08aa11947438d8b0352030c79c93a71dd9224e2b392992b5637445a1832b0539137600180dd250e1a2423e852f032e130c07f846b004111564e4853d0a8a2dd46c5847d24a509a6ad5804d09ba4762015c1ad03721c0c0158dc304d2284451e8a3b0c92417c0158269147628443818a3d0c92370c0d68a371ca216342ac8a3922fe55442e5906284d31c0c0158dc304d233bc2fc8b1284d31c0c0158dc3035a09a4744813f20be17e422d8b1516061e34873845516224d24823847d2b26414a22ac7230926061c6e4903d08ca2c342a1911706ea30fa134c7030056370c0d68a372b0239442c68559049a169c134858d0ab22f4c148917f178e150c4cd85cb108222548ab8bb306520a74ad88b8d08a909a65e989d5067601c42108ac50b9a3a2a015c1ad03721c0c13481d30056235452a8649035a28d42b38b2311260c547d682c51d49224e14e95bb22820ca452884751126268251ac70304d2074c01588d514aa19240d6917f149e150c82b48d58e0609a40e9802b2532169c6af426980561c0c46a826925320f3c54a495d841e342246ac1ad03721c0c0158269079e4a642b381ad0842283c46a8329148a19fc0b6917f150d23561e78a0f076a297c46a89ab0eba17442e68a871526119494e889919fe3942134c1ad037200ac1398d6b027f046c1448f88823b047409f41b98c56132a015c703035a06e40158de904d225740e991d71b61285e20a8b2492bb159c2108a9b142a124c69181d30e4a10545928e2b0fda1194917907a84d31c0c01581b9035a28d42b38421145209a40a88beb06e60d943158811205e2574007949284d3285c1348f4d24c63eba134c6eb149a09a250bc36306e240bc50b8f4c946b1c0c01581b9146a06b2593c5cd16f928d61e8856708422ab40ac8729146a0f445568567082a2d2c71587ed08ca475c2b68faf220a0d8c8174a358ace0d9c13488110512003c023860329263cc2134c36706e23c7c50b8f7880571c0c0d68e03066200ac0e98a1516662c9c9e38269146a1ee4597402b8372380c198811b0512383418481fb1f12046c0519061243a0dd479d802b1dde0bfc7fb831b1baa34ac14b4e0d9f12418490e83751e764adc015840725d5380e0dc811b05123e240d68e03142a) (ReplayFast.packedGroup 6 0x429a092c7030ae2008c2a995b3024a0cc4345820702f50496011855322fe554400182692b6628dc015832b083a3474071816b01822b142d38a06813337dc51e83c31459008e38180230132028c015834d0c56189c22e8125092605343a484dc829b124c286892b1d31049604c8125069a18ac015845d04be0d4401182df034a09ac313814d09d619d420f84230cba0ff473295051b22150caa595350cfa2d420a6c099024a0d34315802b08ba097c1a88023034a004c135850d1282307420f833110fe34cc07c82ab08ce132405c8021029a46f222ec099069a008c01581a5020e004c26386270c560d84136865f083e344c43f8e8920be3f447478e0f1f110e2636d83ac869b0264256802b01320d342fc812504be132c083838908aa34ca1c4ceef207a3fdc04f82ff1f1241741c485091e7607dc22e434d813212b41a6437d9d3a1224869863907590d362fc802b0132008c092834d06fa004c263437d86fa197c194841105ed17e60158023034913a66ea94d3064d133e06280c313590d36744905f1dde3f4481e834d0612120e20f8330869b4f149aa879d01864db2092c0230132028c01591e905be120c135834d008a189c3278513015a13ac27484cf024a107c6c884c910fe32d48de44cf899e0cea274c0a306c23a247c490610052330c82d856b09b90d36015809900460d348f482df06c23a247c4905f207a12cc9ec84f50996311420f8d9e8907008c0158483008a189c28994d3124a131e20f85d2890700ac1b08099004647a41a682df1d123e2482f8fd1009e187c46b878d219a3ccc1848335020e3a3c891437d899634ca15fd539057e131c739434d899612b420f8d32834b107c19d412f8d2a21ba037cb5b008f15144df40238e06000c04c802b025e18ac0d2848304be465c26584ad0016008c023806f1a660cac0a9c165229501be25684cb1d12417c777903d1e763fdc829837d0c3a14146b28265013e043c3fc89a30eb201bc06481530699120e0d2812f0c5602648cb8023008e120c256d3dd095a3a942558e92895b12e42569078857f0b0415f8ea48907000c26584830d3213a47528e9f1d26390c73986310582141460c44e98906131c50e89bf1d6e3d0a263c2cb057e3f92241ce891fa2417c161837c882f120c50e41a5a3d204be0018099014600ac097825f034a1aa410382df06fa11542748d3286fb3a2474790531dde043c4df42df90ea17e2103c00301ba0b7a0d2c02b025e02641b081a5098e0cc4345831d0c9e081c1918d331cca15049ee43239f1240f474785f91a45081e32784f50a22328c6998f89207a17e49ec41a5825e000c06e832306621a2c265862701c2081c0d24323865620aa097c699013200ac1be8743025e0c8c198830911423a3c43f8e990d16105c193800301ba189c32f8d12914334cc409432386c21074191832b082247f4274c4e91f463c1417f900289d313a4a1d82ff1cfa12e480544e9aa463c3a191c16f00061a644df8aa1017e3c3c7628ed30646390a097c74306fa0264015812f06620c24274412f865610740b788931956000c7c993dd04060bfc0978dee9127000c34c8b65163a26fc5509255017e3c3c7628ed31bea3bea3a1c37d0c9e1d0a437c105064d204e7448f891fa23a3c82f861f18991d0e263833106120df404c84e982de000c34c84e91a664f742a4899d13920f5c4de44e99d123e247e88e8f20be113c62644c78056000c20e928089072cec1e28b6486fb00ac1b0809906fa115443f800301ba2f9a22ac41f0055057e84a90931d463eac7f186310dd6057a20bce9d0466457c36f83ac86fb124c34c8e891f123f44ab8905f0647187c46b8631272d02663a2809882d70c8c71e82cb057e3b5204cc7030132000c06e857102d656ac53b8e510d520b7e2648d152171097e18b833108220bdc5c482f4834b00542648d0718e105ae04c800301ba00ac0b581a50b1a1aa4313856b0716097c14e82ad1905097e0b581a50b1a0264354856b005615742b885d90689081e26484832172320c89741ad916a41520d2ce510e0655842b880990006037435481ed0c7d05ae0d685710e06026400180dd05be081c12f8703005604fc85c84c72ac2377c0d2816b09d229f20d2c361132249fc2b2837f0dd20692103c0990ae2000c06e820704bf0a743458d14840f00ac04c870305be42e426395611bbe081c22a837c840f42e4001899b083e0cc4972886e835b02643818743035a01142b8800301ba00ac103829d0556317c195825e840f15c404c8003040e18ec36341ad800600ac7288e9d2ac2119407181790716105c0d647438e060264001802b0e86163435484cb2ac2156461c892b0a522d7c409887f133621be33889709027000c20e832b27c20aba3a1c70305bf39442659560840f0ad4a2582b1063a081c9f0416b8dda1bbc409413f862e21ba04cc16b05be00ac09f8e510c561c0c20f809889d316942d383c118590df652d83c314f905ee0dc8e5082db0a5c22886e2813321fc74e809882d71c0c16f802b02d618ac1be841f10fe44bc04c416b8056107c16f870310fe0cc4155831f005615c4135816b07160e8414b416b90fe0ff41bf912f14ee45fc0b5817902f63994010816d099613a44fd416d8a86541445087430cfa33b42cc816d15b51d8e36d83a88e330c6411e45d38662)))) (q (q (ReplayFast.packedGroup 6 0x269e70c812e934735ec2a2854313a526867738d231d810c9619292c08163137405895f890df4d1cafc869510de005415a499f92d6074c4ced51b212254724c8c5d10b962bf24adc4b712d524860a483568e8719243a1476792421d9a4a2d3f10b96174456746918f3e14ac348848e927b3dec7a8493380b64d62495caad0b322a9a25dd0f51cb212ea40bce23102d249641f879e894710d499b420b84160814251482b905614ba48fc5a30b4a2a1a479c0211056349246ac56d11aa15a2477c48111492356a898574902f205c2a1909a916b1c8c35146f38e4a1bca450cdb30a8631b225dc52b0a52040cabe44b793fa27da258c76b1ac512b625684b7096212bc25d8e90896312dc83b84b11d41224e4df854d16c521d62a48547138d212e6db8d3e8d2f1a5c14b482b81fe24f240bce23213a3192409c52f01fe57e207ac22304b204a407a81ca8fdb16645b4478b94ee05ba3aace75268d16462848590896f12dc25484b51d291a5e0b286968e871c8c9b78d508dc71ba4aad42b3a1720acc68946a7a302429a342c6490d41170603887548297052c2e046439cce3ed41618f648c6f030408945f9a4121a9a2a9c0311d85142638b871b0a41137632e88f289b74b9485c812e87b70f741ed827c899f36342a189da898f36a401642dfa1721302147c28f05bd07465218c5707b20742104c209181912ce0b282b0894b003c00d93f5219d12262a489c085bf2c2458a83cb160502be057878a82d70b7c0b581d307862e2a22ec0a92545115622a9182860b0b5c182409981324ef222ac9b1109510765438a4114d2283439380eb12b50df64d7853d15790d662678aa3017e27021aac6892bad080e1018b1e86a30ea41d386db0466197426d434d8466136a18acaad078a2a7217dc225123e0842058c0b104790bb63f68dd7149e0f3c54342bf8e4a15f215dcbbf0a7a273a146cbe9102d089e2b09130829b05344778b22844340ec9ec8f86840f3e0c7b38f871eb21ff47c241d1948629aa0a6cb431645050e17d89e0824b04945a68b2907962d9207bca4716724cba034c64b17a901860b282208057572c1be40238e0600ac011822701ee073c146817524c601a4001918f04b206440c98061029a2b5c68d8e8920be3e248238dc7094e4874a3c8693199501a60158023039e05c40ba842501ba01a419d86670cda07441aa8d7880d300ac19d802301ba089c333866d0ce2081c34c8023039e05d4015806101ba05c4212926302ce05cc11380f7051a0cc4354830916d6337409f82ed1026229430a8ad7028601a44e1823594b2405a103c6f90d0a14820e8c6670d0a344a0afc8cb067500ae01180f7039e216c8a8802b16221c0c58a8599160a4da40ba815f160500ae01181cf02e200ac3818023083e073c9b4825b22a2216c11380f7051a053465b8d1b1d322d9459d8b2902bf0ee41ac414d800645fc27584cb0c4e19d43048c9480571c0c015802304b60cd411381d1031e216c67e80dd22a20aec07b81cf02a20a34452815f029a13ac27485ff0c4e1b8c14b86951c3a132c6aa90a32a362d920a6d2ad22fe346c74c8b63137e15340a6415f8046089c12d81d1031e216c67e9151057603dc65b834d003a13a2015c0dd0046073c9b4825b03a2063c15d8227027a454442d80f7051a0cac15786a900562dac94086670cda19c420a829705ee0afc0af8d270e920c520afc4930992057c89b816c82bf0d440af8235083a241c103415f95362cac2e8815e857f073c15d8227027a2dac1468cb70286132411a816d226e107415f927f08771ba44c8441d920e2dba1a6d17f15ad0c8e70a85d2862b428c44942f983264504ae382b4846b3b1c78882ff1fd505365b18aa1029a2d82113c227046a0742178c2ab06610b7e58a8b0507722c0a15fc59907722cfa15dc22523f1081e1dc8b3c8287050c59740f78e0603da0a6c729045103de07b8331057e0c7c00c8571004605340c8918f1a2a0cea0a6c0f706620afc18f83170ae2008c0e7828d02e205d40b38cdc824b0aec62583cf17f103de0a685710046073c146825b10b645440e8818f024a0afc85c82b728960ca42ff935b039e0b7c07b92e502ea279c11b899b04e60f3c1da84a51859053615f857100460a340a6843b0c7a13220a6c14d06620afc18f8571040e0cea0bdc17b1c7d0afe01181cf1b323942147c2bb05f22e3a0dcc2f1064d05ee77982c91d8105ae1e783b5174d053601181cf1b32008c42d8bf0824b0cac15793691ca100aead380238e060534092802308aa15e4744816b051e06e40158023024a053422a857902d62c547448b13161225cc82f864329820d847c4817b0646414cac9854321ea1434586416b85be18ac265816a84d31a548558105296905ee89182391fa23964823416b9d12417c81e84b31b8105363818455024a008c2a995b319de45fcaa881b9004615e44cf41258e0604940018023029a15e47448bed02d606e416f416b8046000c092814d0af23a245f68331062a26e20a6c1250006008c195814d17da3a240b582df057e18ac72c90a314620f645de416b97da2c2c50889b9049a2c545808549285203ac8fa414d8372124c015841d06560494001869900460d8416f8a111372093458a8b01152e10bc07584cb099211d472c95d50c6e4fcc208829d160e2c440eb818727ee) (q (ReplayFast.packedGroup 6 0x64400f86130c0e09bc0fd855b0d35007e0f4825905c6059c0b988bd062206440468435015222940728175008602ec00f885b024907761f091b124761adc0ee4125a2fe07540ba815106620aac2fe84ad024a07fc941834f9ae205ba171c1e904b206440e541ff969a2a84396927c83d3023409180230886023412c82e3037a05d4688817301ca19cc33583f106620c240fd8d42829726a4489408d81a2023400f811f0ae231fa068c1ff004501a603480d0811b30749d081ff069e023208cc2b91fb101a66e094c100d1023608c81ff199e0ca460e808d045e08b4115801f04b2000c20a814b27aa13ac8f981dd03d2230c30986070cc507a6117822b016200b43818d3d06a62a2c3fb91af128a0f3c0f482731f190d4e82b8fa71e12401c17f816a8297105428a814b0ad904660ff8119069f08ac12c932882333074212833102320c240fd4215955e2a5c55c8ac5042a2aca0ffc1ff05ef0714171c01f0ae907fe221834e83d32e1c5e28bc717422ea45e1867f0e521b3442b41e585ea0bdc00a8dfe831b2dbc3f68d9a8103109420581e503d210246bf9244803f02040b8801f031a048c0e7418d803e261c04040878c2a22940e640818e3a02345b8871d08da020404390ce82af46c439a869a8103007c38e808d0e0611b40358157037615ac04090f308ea164400c89011216236448682470979020638e815702ea007c001808d0e0611b4040811f0a1a1a440ff826f05c606320ffc71d0102023408f8691003e000c0dd82590ae208f40ba8119118607fc95b940d0c221adc1c482379d020a5a0ffc703031a2b5c4a6823704e61554788418d8e0606346e38959211506363818bb925ce4de46e58db082af000c38e808d010e020400f8259039a15bc0c681930322055c9a7838b26ca0d4c0ff8af482af06440c9822b0e06068439e8897003218540ab84e50b91055e0c8873d0326063438181a10ad2182c666855d046e055a2aec70313fe15542ae489795ae055a3fbcadb1fa51c7600f80228abb24f4a02871c81eb42ac09c812e803f03d409180f5010e096400f8171010202342ae93630c0e2522346c571047915764a881fb0ab7110c184833081eb007c07a84a3997e0d2e221833081eb260c00fc443003e128c2328175038a059c0b981bd04b21094219834b01ca03d2251c443003e07140b3817302ea1094251834b886609bc20488bd0695128e32780f581ea30749a5435d8a823112197d419065d0d3e12c82ef85de04a2197cd2d11a50bbe07c8330831f13ac19740d1962a5304585401f80060bbc0c783e704b2007c0e5835d09460114009855b01a20d3c30a455b8006441c2ff8ccd0ba5128e00f8ce286bb09641368ce3008a02ac4b243238c4e37520c7c2ef07ce007c12c81cb031e48fc3fb8311263a0d7400184c921720c8a1aec46b04b248fc136835d12c9122e63d85431be50d76055812885df096400f81cb031e48fc3fb831117be000c22183f1084a33f4198830903f6527c37d85d314020bbc238891686672f045e38bb5178a14e45df401f811a007c1ee83e70ade154412c83330ab2157487c801308320d7400c890b11b2242447d89010a8e0a821aec571010e22f4460825900061a3486f4333803e000c1ee83e70ade06fc0098571066609b41a7c26b0ba50cce1a780870102096408f8331028e08f446085690166182c15a8850803f110c00f415793fe371c84b8f4b1f5a4f04816401f803e15bc04381bf07e2128c1c683330ab615741ae88b317b6055c13588c103d210921aec25904de0d74204848a8667012c2b7808d0102000c571833311ce371c11b90971e963eb444b902c91cf2b8c04689ff05c60d3c2aa43338096000c199823715ae3d3c49e86e918e6192c62588e716e231bc286811f0d212b8e137834f27511a3605985d2803f0fb400f434f84b2158444788c0803f189c2b78b810df61a3433586d5122e109400f834e95b73ec415c8fe68e3b3e2c80d90631e7a3f4c886411983d204622c8c7ab21e61c742c843338666371c849471d8dba4d0c02e84df0e3915562aa85a30b322b6a2aacae30aaa173457c4ae398f2165c64d4addaa162b7256dccf915c52b3e1228cec932326448d74a8f8ee220bc8f59247214d275e05f89d694fb43d41984413a282104a53cc51509d508267618f0b06ea3ad2020c0e3008208220afc68d0df61b4c0af417d840a05f236cc4cb0db229ae221827c94bf15c429049df970a277a52dc61b189905b62ec816c8903002c00b848094b316644f94a4d849e48e408849d98a662762523cbe31149290e29e859918f928f61608fa69337266c51e8ea1058e397a51ec2cb058a3e9a0a7c327029e214223fc47f1a9128e630f94a70ca528d621a8d14914314248d946bb8d762282331c0030ce9034e06992e2837310c414b40fd81fa06e2192c6630649263e06e8003131d262e06e80031315261606e8003130924be06e8003125d242e06e8003121528b69608df8941709ac62748038896200a435c63310d516ee12685ba93fb09bc64146358a9618d24fdcddb14ed27de0018d208cf319e433d884e93c310548fe49db8d2a27164798481890220aa43ccf7d10f10c5618a8a04937f18648998d8482ef05dc0b48020937b197c8e349bb869a0eaa4d8cab7158625cc4d7486f827221ba4d5c0c11619) (ReplayFast.packedGroup 6 0x520c42388690d0a2a5a0dac0a3140e007c34c816f156606d455b89b107660a6c55841b58146281c00f89af04a2520c0b78ab3108a1f2c06b841f082a2ac455a81b90daa2afca7f83b5152d05be36b80a3140e0f9437f40a3849a2a5c0518ab90aba01dc0b78003135e06d4562872507b250a43cd8847043a472a0dac1b5290e2afa0dac4370146157454b81f5156e1d34559837d157209340da876d0f92105455a94ff24462ac21beca97079a0f045588d0b156505be54b80a31572157421b824d158617e4a4140a381ae028c562816f157e0df44b28003171a563a1bec0a3158a2a5c1ec8725086e09342f5884510fa0df456186491aa21c44914437d81462b143928437049a17ac423875f152e0f6400189af00e24ac460d416f952e0f643928437049a05bc9c1934d0c9201c447d416f952e0f6439280d712ca000c56186490a760df2051c437152e035c2ea80a315660a5c0c283c10d921b5455f85a90f9e0e541488437152e068438193a514d605ba2d4c18510621dd459a92f708ea165603584c8886f2a5c06b85a70b362b1455f86d50baa0a5c5598437026e0a4c55741618d5e04c40b0437d993e2af423a95f2836b061c2cf957281af527c56280d71572168c0da8ac30d122af400189af293e2b1406b8ab90e4a15f41bac075152d06d62d8949f158a035c55c86770e2e5224436881d036a26bc1ba8a07135214e41be8d6686eb06d44d785b1293e2b1433b80d715725224436876100e6092431a911d01d625d20dad49f158a035c55c86470b6219dc00f8a07036a2adc12583d7244d06d634985b1293e2b1433b80d715725224433887d0c8e1c8c00f8a072b9a2acc2d487a30ee22a5c03b83d905a61de42ca81b505222afc1ba8b1915611a4e2d8949f158a19dc06b8ab92912219c43e801f140e16a437a8a968b63035c2ae437d957e11d495940d7939a035c2d8801f06fa2af434989ae81af035c50345b18e2e4a842d845f588ca1b6206bc9cd0b4e035c561868911ce2af206bc24d0cee51d455c80d7135e1534349881a81af093433b871711b6000ca4f8ac3158a2a5c2d3864907b2292c52b8abd08fa48a44808abb22c6035c2fa913494af1ca429d921519d5292e55f85b12b1a4e0a2d8cabf0cee145c344869515862abc2178729149624042a68abb135e007c07d8a07293e2b1454b86cb0c920f64aa68dcf193e220c43d84751062214ca9493050b622b02525cac3139a1b2c2cc881b135e007c5039429108a2a5c43e864907b235424e6d49f1589206e4d48249157a1a54557868915861c8c40d94289353281c55e8695155e1a2456187230cee1c5c128947515724a8455f859919c2206e90f8a968d27094407686930b4e206c503469384a2273488e80ed0cee338442088150a4a11d44d48693140d26a60358ce1109a1fac9298abb042a2adc58d8a9690371c9433b87170b322afc3d592b30ab211d45608525103620542e5886513522aea4e6c0ed0cee1c5c3ad875f102a211c2928ce1285211d42cc8a0725662afa38fc71f0e2e1b1a4d4c6770ce21a8c561498d812e39024bacaaf0d2a2af2473c003135e1c942be869380e22a5a06bc695155e007c50380031586035c55c8975152d035e06b80fb011204a412e86928abb2ae42ae854911cd25964d7854d15862546480893d8ce22aea41bc837108108564b28ac3083e24f41958214927b25442e58ac112ca2b0c00f89af04a21c94480929d157e166449e85ea842b2abc558801f135e094454b87250dca2404559821513062afc2cc8e172529260e37c91b91195259600f89af04a22a5c4808649083e254455885cb079e2b049c18abf0ab24a7449693130b8e170c2c68ab30e2e08b48c490eb064e2aba4a8c7251202007c4d782510bd2211c4348a970d0a2b0c49ec8470ebe007c4d782511202110c1958aaf01d6244e08b890980d6008a480c5430a8a23ee56188e7800626ba469c01f000650f453a92e715c2256439294688b1316242b648c38e523c8232ac13d02fa1952460c431086a21fa45ecbfb169e287c1e48b2a916710841984837906e492a380c2530e01228649186fe826b04d46728d312aae35d224acf591f1e3e0c7c091190c42125499e4897803e000c53a943d077a2edca9d4113a18a044a42bc097004502c6294852f046602c23f6c02f213d0a0601482808e6b27bc05f8ae68e3b2eec2a689cc8d6f003c00b8092890b12142c9439b890a2282158c39b0561047600f811c8d2f1c9434b45559c6a31a2213c4270aaa2ed234bc72917a9190e38894428abb157455c4615949619d2303c01f0006150c53d45fd8a8e2bba2c8c5410a8e30422aec547158515562a18bba89cb3e847cd44278a82109a251c66b0a41123e29b8c92890f007c00192e70b4e29d2213c547178902365ed819d011a08f21d7c02715510d4e6c083ae865f0cbc1a98d9e881b0e9c2138a568403080474b82c90586507c321440988a2123a1e3cb2715590e26109898c86bb0d745454353a83234b2188cc8109b50bde5508b5d16c62d345678b5a85c709ac033802084b3315c29d8c5c83ff0a4409b865b03d30a5c18f869681a30f1c1da8b9e81670c7c67a408d816610346fe8d80803f0234091801f130e0bdc046c01f02e2034425181ce803f0234091801e824b121c8a040e595ca150c56f401f83d2))) (q (ReplayFast.packedGroup 6 0x436429191870aae407a107c01f205240d410784b9127e3a0a107c01f205e24fc0d4c01f020e02747e390350c621d147bf82bd0c3e3a0c014804f00f2448c3a3875106c2433443092c70ca6249c1c686e507ea407a0abc1a9205d04b601c83610e8a3dfc6d6901f12c2506c79a93a70bba029c2d7410980b615ea04ed0350212008c0848157063e36b404e8ee5206604b481487451efe3a0c1648475094e4b946b9902509f214645ae94f316cd04362819032813b1d147bf81091d060b2430f8157062e3fb418f83091b5a36ac2ae82ff0fda1e343c790e121b20b9c2f8810d0ca20274096d02319ea42e2086c4b92051042602d87451efe187c0ab83171fda0c741848dad0a46407c16381090126124c086836f1e6a04b4772855d05fe1fb43c6878f21c2436417385f10aae194a086c05b02ae0c5c7f685230e8a3dfc80f82c70212024c249861f063a0c246d6810d071604b4772855d05fe1fb43c690e105ce17c42ab8a38825b243c091941b0b5d043680f902f0e0604b2084d01f0e8a3dfc01c803b1dca3cd41c582ff194d027622d878d21ce00a413080510472497c1078d972692043408487230d9616840c3809d10da568204ec831043e02742c1420f8c3e0b2425380510501055e0ab826b0662083c74191f3264a17fc30483e11af1055e2418745041e3a0c992833102ae1d346e184ff203d083e81a87451efe3964811815708b608e43c78107041d055e19881571dca1d147bf8dad05fe16c47f6840b088a0182107d0d9041d16c63a28f7f05fe47f47f6420fa06a1d147bf82c90c3e39648118335094e30ea096c6ef03a501f63a28f7f1b5a083c2d4836111ae04b43ca90210e9e01f4aea45a9841e047608e93a682af0d2c01191f3121e4c941a585ff0322055a03ec7451efe0b241078dad020e047481483850972407c2d4807c8abb028404f855d2049024e049801f012916a60d7902e8abb20e47f645578dde40ba298cc1717ed148e9d084ff8a46135427f8531038a0d2c814894f25ca57842ba45239efe14c40e381bf09fe13546d6852302423b92291cdad05fe3fb4291834a8a6313fc26a809689ff135436c803f1b5a29ac0df81c709fe144c60644ff94d6071c0e281bf27423dfc26a86d9097e408c81a8dad1dca110c19d833109fe0bfc7f68523999e1c6227fc33106124e847bf8f350066187c31784ff1f8e0af46a344ff9a320cc226ac01f14d511ee2879106824300e4a0d889b0242175a153c631100a439c3a0879710b20a9c14183b926f51136290840884633a7472c847a8307000c42b413380e62702077ca2b0b4e093439286e5123224542bb86cb030e11345cc84ff0a6250a40c1928910124d349c191171082186c3568815046204cc013862f21ce209433c884f1b2e155c26a80ef0a4514c62a685430a76272c5c88b930a621924581453181f61b2c2d3824d0e4a232464f86f700d611d44418d5b2a52212405188d1172d13fe3728dc2889b1b946e1844d0006272c51585a70e4a4d340388b02889b000c4e585450ce22e42219c243017e47fa1e0cfd31ec21fda1bec2ff1ff50dd669a86ef0dda3ed21a9c01f09fd0a6e01e925a842b1cf498992c4840312e462641e183c20d4a0dac5a5089905be05f94fc81af007c19d40a38146281c00f81b50676254454b8201036a2adc06b80a3140e007c4d7872d26a616ac07480eb157a2abc0b78ce7158905be14d816f1572580c55f4201836a2adc1d883bb15662b1c1ea8ac4836b028c50381b5158a07d61f68702836b06d455c837503e906d60518a07036a25440b78215157e2aec0c986f9235a19a20daca970146281c06b801f135e2b0c1288375229205bc55e8abf2b761ee455987b3155d035e0518a0700d6035c0e783b1036a2afc1ba816f158a0f941f695ff152e2acc55b8ab123de1f943e592af260e0cf414893a50401035e0da8abf0146281c06b817502ce05cc55889090762070c1ba816f158a0f941f68a9715662adc8f787e50f964a54a7f9307155e2ad4148810114020c9a1bac0a3140e007c4b2416f8b3205ba0dac0a3140e0dd455c81b513062b0a0dac1b5158a0dd455c80a3140e01ac00f89af06fa1c6c3708ab307824c742198abd0a7e14c423a8d67102a21946758a968a630dd455c81b5158a0df43708ab30782028c503806b263a10de879856b098510ce0518a0702e6059c0c980d711b611f441f89c512f614c426e90de87831c8c0518a070326007c4d7822504b62adc1df88cf0fce0f048f28abc878321a40518a07003e56844d7437d86ea2ae40518a07032601ac00f89af226a4acc55e84751ace207c3f5837d0396073c12d83b1119e2ada1bec0a3140e4acc23a801f135e0dd455c8193226a2af46b3881f0fd61eac0da8ac500d605d42b58ab106fa096c55b83cb119d0df636c914e86eb028c503801f06ea26ba14dc95103eb168c0b741b58146281c36a80d72bfa0a5c2188433084905be0da8ac30146281c00f89af04a2035c0fa816f156e0f841958aaf01d617545628ce1108e1d7c489416f83ea2a5ca0c83d502de2b120faca97156607d420f8ab7077650620facab3152e06d456180a3140e2ac41da9419156e07d45628215127907d60518a0708622a5c5598ab1076a035c1f6832b082a2abc2598dc5156906d60da8ac50146281c00f89af04a2) (q (ReplayFast.packedGroup 6 0xa3414182e70e5610ac91087e90fc21f7c07980210c2e22ec6ae86c90dbe2a4c8f9870510a619f454682ad21e903ce001801f027a0ff40448083023e049c091828305ce48843f388690fd21f7c3f0824503ae014c1ea83d311820a3439583fb08560984549888f02fe087c1a383172bde02dc17e8a4501e607421a3c1eb0006007c1fe872b07aa2b2c05c84e703a20a0433e86a284c31f4c215887f0e0a1fec4aa833d05aa09841a682ad899a24da130c87f11820ec411e83ab016a1b2425d88530cfa0742029c01f0112020c08f8127027a0b9c146856700060ff443f88c10762014c50d826114461b84897819d11760cf411e888f03aa246c5128a050e0a488496e840284c3000c00f813d07fa014c5148a1b0112020c08f812702460a0c173828d10fe23042bb86cb06620c5c156857904c2008430b8a0b1aba281451292210fd22124ad590b284c3098450283378846159a130c01b14521c8c50d824524421f841308a2121ea139c4ed8a250b9e3992130ca1b14521c8c215867d19da214c732870515962892029c01f027a15e41268283003e000c9c4813d07fa0cdc5ac87230112020c08f812305ce10ac146887f00a605fc30b819d069a2d4c36582611cca2b2c2708b5516a2076c382867d2316215441890a70a3a49ba130c13d066e2d6400f887f00a606745a985a10506000c9c4828d0112048c1a684cd0c2e0b9c1fe834716aa139c130434796b21c8c0ed87050a86172c2de4053803e04f419b8b590112020c08f8127051a230411e81eb12362d5454f80531cca03144cc4053866e007c09e828d01060224093811f118208f448d8a9f03d62d545ac82e7068e15dc0294347803e0224041811f024e04f41738337051a230411e81eb16aa1c1448d8a9f0ace21fc1d890f106622d64215800307fa2d4c3658cfb16a24b9487a867317910cde00f8089010604f414182e708560a3400183fd10fe0ec41eb872b066e075411581eb12362df4556870524421f943f0882f0fa6100c19e912f07562de436486df030e214c8f9867d16ea4b9423a95ab0b090cde09e80890506007c43f8127023e230411e819d073e0e94146861700060ff41eb81230ace0ec49c489bb068e108c19b4347803e56ac8d44337878e0a542738b7485cf007c173833716962d141eb8a1885cf007c1738337803e10642b342e785ce0f4c1ec8c3485cf29941ea8a608563219434f42958cfa14ec1a3428d80323792141c01f027a159c0018013050609b42e94283803e04f42b380130006174c198801f027a159c0098089076221fc14a8083004202dc09180fd05061d8c3398469005a3992141c01f027a02241d8887f0ace0a5404180210026049c46080af0746230414b413d8762007c093811f0106000c1418571158e52ac07b86ff00261b446d2813d0ba60524146835e854f007c0018a6e84c32d5c5a8824d21fd04f600f8571024e047c04180890006004c61085d304c2008409e838b08321292141c3b104d609bc00c88b711fa49ac6dc4281803e000c73283fd0a6a07445ba426199ae02ba11cc165056105f639383d519b5055e07587250b4601d48fa9308825b54b46d24041846601046068039247d04ae4099346821b27bc2cc89e8813b0de41cb8c9080fb0ec401140298c4600a41b882c50505013e3a28f7f013a3f1c81490350c3e0af4086812d1d0600a425c804f00fa3b9408792d1129630543a382ff0d3243347f693c50612278419b407d825606840ab8f35206a04b403e8e8282571d147bf9029206a02747e382bd0c6204b474184b9021a187c03d812b0e8e1d448668861258e4f14328865306121a641dc83370886407a0abc7451efe40a481a809d1f8e0af4318812d1d0612e4027810d0c3e4ad480f844302ae01ec3a38751219a21849e288f50ca1055e09681571d0504b681a9029025a12d4817412d8e8a3dfc0968037005e408411c8ee48123017425f8090825b05f477280390e8a3dfc8149035013a3f1c15e810d0c3e148caef90250472408460584f727ae04b211cc523203e00e408695df206a40a4327851301c212fc053852b205e1c0c3778266841f189c0d4c50d0ce905f681a90290a46407c3a28f7f013a3f1c30f817d204236140d487f082fb40d4291901f0e8a3dfc0be836f1e6a02747e382bd06c2043406e8dad0c4e083c9c382ff1fda197c6b491c70ec616bc658814c841f1d147bf90350c3e02747e3878f03534364493902e82fb148c80f809d1f8e40d431887451efe0af42ab938c821b02747e390350c621d147bf82bd0c3e40a4083810d2046015424f81a902fa083c398878d0f2a1e3c09190e70ed243647728479282a36143288517204a408429a850d232643ec7f6420f83521d141078f7e82fb06a43a28f7f02fa083e01781231dc905f61b081a9206a40a40869023093e02747e38055003e041c3a28f7f057a187c6d6811f0246049c7728523203e0dbc1538f35282a00ec400813d02fa409481985071c923fb44f880b70dcd06a681a9029021a408c24f809d1f8e015408386310e8a3dfc15e861f1d0606a40148079224630544a387470ea21a748668861258e354c0c583b9201d0436086820f20410436083809d1f8e40d43a28f7f205212ac11c8e83021a378a11cc7451efe40a481a809d1f8e0af431884ab0c3e048c7728d850fe2) (ReplayFast.packedGroup 6 0x20c0448003020e06a40778149004202d411e8213249a039c20a85d30b123852073c149046e548407342378292000c2e98e151d3a004c1ab4213803e049c08f81070246014c10393a1013624fc0448083035203bc1378149004202d411e80810cba007c00193d509d619d4a49870302364e541988e9d0b1624b44374207803e026c49f8053024615920d4c26f273a02dc6f541819f1a3e0c7ac8f850c3a303a04dc09b027f000c26081358c4e03ce2328dd48137020402981230106022424993a1026a03cc04d827881e7124c044808300a6020409a813f08ca124c044808300a6020409a813f02460cf49d080f304de04f204dc13f0c4e048c19e93a101e6049c08f80030d9e026c103865d0351026e13781490042026c08380cb1faa3ee47e882ff04760d84209801f0e0627ea065c02f0c4e007c08382bd1ff6412482f82ff0ffa032c82887530cba143487386191a86496209fc01f02460cf49d080f304de049c08f810701de0524010813f0302262400f811f024e4e84091833d01e6041c077814904de008409f81810136112401881e9040e3e347b38f831eb202d430e82650c5e01546c287ef0ff21da487390cd0eb21864065857700220e34154830905b60cc43c486ab292507a601891cd0ff21d644c980ca830309bc0a48021003e041c0f28181071a07a42bb801110e202d44908ded040d07a60f281e91f1a3e0c7ac861d137d07a622791cd1c9242a20f2d0411f0255147f7418183023e347c18f590c3a480c3b58d848303113c8e68e490fde3ee492e8ff0827f09e47608ee91db23b3c77387fd239a3bac3f780b5030104d6249812300a6020419e93a101e609bc27a8135027e15920c0d0e7219a18649018577071a004209fc05302464e840408279027b189c08f800309d6352410941358926048c0298081067a4e84079850709ea4174249812300a6020419e93a101e609bc2608627003e4e8404080030e060f0410995ab118e2e32079cf871f9e565c8228eed20ae3fd430f802f00aa027c17f909f054a1e343c7830d21ce433486c861924064dec9f292af0fa222d2077c6cf0269039e00183291bf5034e0e980ef172902060408083055e04fc26d8003264e034c15a408181ce0224041811f024e09ac993833101e602041d2823681e70224041801f0006039c9d083310e06049c7409327052209ac029811f00d6108c14b8cf30d921b841d283a1047a0e2c0f584dd02a243d40799395071204f40c093c912a5060600f939500061c944408e210452322a09ecaef11022bc2079c01f066243d4381829100a6048c0358003035a2bec4838991133a2bfc44040e7a64e09ac08f8003065247cc2ff860b08fe034a040c23d12360202069c63b0c1207a2046c6d71112101c770405387621c0c00f812300a60ca421883b1024e047c04180890006039c20f8421222a370c0a686b5082a0e34529808d1426289c50a8a051432075c16b80d30f76060493282911442382414f80f3143e0314758836f1d79034e3d887d507fe0d8c181408d8652007c001808d079e28fc52a8a490cfe1c8c32482d701a606048ab82b081a70ec414882b91d3a3e9c7b88665053e07942728a50811b10c400f8003152a29140e98a6504e60b5c069829105823e9c7b88665053e2a34272808d03c9034e16b827301a5039e02980e707b20f4409e8259883e285a09ec05301ce0f441ec813d083e108454d413d80a6107c1fd801f00a6039c1ec81f10862049c08f80890d6a0ca41e88b170006334447b814d04820ec40418dd123be0bb42328d2b052e3a042b991050751039e00f8053065210c4093811f0112039c0f8825907f604f488a8dc303a64a6435a815916420b5c8fe8f1706e23caa12cc053027a4a640e8c415169504f620f805281e70a7c01088f309c20d3436240e780a624e4029841f2531034e1818b9d0301014e02980f307b2034c00f80890106049c09e82e70ace000c1fe887f11820ec40738dd304b2074488986e1033a154445d888f0542316a12cc13d00a603cc1ec825f01a6000c12c41d1827a034c02980f307b23164079813d00a6039c6e98241003e000c12f81d1070e0ff212fc05301e60f64069801f0112020c08f8127024604f414182e71d020a3400183fd118214bc5c684bb08ea57bc31e8c59030e097c48d8a0b249a3994126859b0b76150c388928884bf007c2bc84cd07b2000c1fe8dd304821ca42cd8e2b1cca42dc56e8c5b106e179a079c0d3003e04f4173828d0ace000c1fe887f118229c439180e714120cc42bc80f30f7229b42cc8e2b19e63992079c283003e000c9c4813d0af2014c1fe80d314e2048c148806b03a20a9c3248ceb1e12401c43382ff0f460b3a073c01f024e04f42b38283051a020c044891b10fe047c460823d074a33c2069c053003e0224041811f024e048c09e8283051a159c00183fd10fe23041ea83d301e6283c48d823d0c2e097c05c84cd01a62a4c56584e71cca0a040e8867d19da54f410b80e681a716b400f813d10fe0a340448127023e2304041805307aa0f4c0798a0f123608f430b800307fa02dc069829503a1034e00f813d10fe0a340448127023e2304041805307aa0f4c0798a0f123608f430b800307fa034c732938b04f503ce02983d5003e04f41e980890106047c09383b1118221fc00183fd0ace))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee12c83b100124ccc001801f14ea041c20f8959079a0f4409d952d25cd0966004801f000629d4130943d0496097c03591ef0fca1dc412c425f84be1552130c123000600241949333003e09849d0942d04c61c0c53b4263a0be3bbc7c49047093e337c17f92d91fed0986194834a84bf151c24742598b3647aa11ec255129108ee7208e7b05fe397a11bcc6b1e0d08be392872d1895046608c8f948427084c7d3861d1f21084e30f862520ed083e2a493312319081e43a889283d300e409195de83cb4e4488480888373016c04941ad9e9a3d1c2ed8f5083531da4980418f807257720c0c34b004505e61b1804e82ab3e047c684ab1f0d05260dc8424828f44bc4fe8e9c827f46f41d4413d83320e9a09bc33b06621a2c19341358576151429989d081df0fb406b40e78a520c9429540cb90522622064c22b045e332205ec443004502e60048053183a020e0408009003a007c9c28003001245fc275867529a6375432e865b0b92020c20f83850ade02e436a86e1039102e62b48017190a174a041c44306a5014e00f800300a6189c23584650296534ca0884eb0b92020c4ae808106a615bc2188421052e32a46c485688107002404183850045020e0298465084632a420f801f2a0a0d8400184eb0c4e19d430980830012124c0648435031e02f499681370176007c0018107106a032c05c8ca501ce38e47548cd281cf04dc30f873122461e4c66a83811965032e09b8d411c36383c66340bd80a611942118ca90006189c21a818f026e107c00f950509d619d430980830176124c13883830e0602e46ce8dbb1c3602f470f40c9a3d2032205ccc55193202e2064ccf100a611942118ca908d65044001814b0b9213ac00f80c90daa1b840e4834481931194654800309d6239205cc48b1ed2315205bc00922fd02d63568802813715c42ec408380061852040c0090045014e265800989aa0022010c01f127e5434001814a8013014c00f81230926026c9d080090102008449f904920263ba47c19047005e020c8254021a742026c029812309260084614901d1f1a410483386af06d60a12044c02f05fe4eaa010c0812742026c02981230926008476e8ec11dce00dc77780831de9008602981230aca4e8404d8053092600847c080310c3a117c7c487f510c64e847c0861d1eea3e3c1ba86af0d81008604086310136014c083802f057a5514010901120321814374804e8043020415e80530926008481e921b27b10086040805309260084821808386d61b8a010c081057a18c400f8053024e047c0418089092600849ec860506c20da437285711e82265439085892b550206004801f2742026c040805302463b3c7ea8f591f9e3f147e5893f1fa23f242828fd700431abc1b586e909a500260408053274200240918475013602242498021003204fc7e28fcf1eb23f5476784750006041c7dc809f05fe0154313814b06a254347e684fb0a3208ec5d1833f05d101567ac8fb905fe027c7ea861f016a14147e440218246014c04080091d9e4e847ac802f1faa18bc04d8fc509263f5c1b5938d0dd23f42004c475274202040298123024e047c0418089092600247768ce504f201540108eeb282a20143a091190612278419840558246014c04d93a100123b0476e805506d63bd202ac05327420204091800904f2026c760808901063b6476e8ef300aa098c225847501723acc01981310e621e34866872f22320b64170896f016d02e6091805301024e8413c8ed9019207ec4b788f705ae096420c80b88193014c9d08081024609e477684931342119409e40b98006174c0bc8d0e816f2c1c438840e801311d49d0809b00a6049c08f8083011201ac24980b7203a3dd415e8009202e363c0018107029600848088fe90a0a5512004c2bd005e405c02a8263089611d400f8107202a543427d80a11862505428c869d100a1ffc8738a210eb21e5c004880f10b20324398815509ae4dec2d385cd175d02de23a93a1013602040298123024e047c04180890006124c05c8571004204d423a801f0c0202dc0659597046a0882065c02f00aa098c22580cb239a41044c490390142505440287410f2e0d0400440cb805e1fbc3fc90e7219a1e5c30c94150aee414415e873124060d841b4838d0caa3cda05bcf871f0200c40c040218cbe09b405b86652312008497281471be102e623a93a10102014c0018107092602e404f80e701de1ff40a480cb057a3e14260814b8cba083a065c01927420204029810709263e340f480cb2081052607384930172041c0298081274203bc3fe81491f1a414417f8e49161a1434227414981ce124c05c810700a602049d080ef0ffa027c3198263089611d4aa28f851f1e186c35781490a1a079405a80311b0a12543f782db109d052607384752742014c091849312062c3409e8d0d006221aa077d0571f0e565caa240e780a6007c2b893a1013602040918127023e020c044800309ea1594313867529a613a4309865d0ba622cc0d68cd9083e1ad4283814b128902e60298ff51fee176c7fc40b5965a26240f2409b816a026c0408083011215c4137811f024e052401080b9015e2f6487a831b00ca0a5a05cc01f023e048c13781270292008405c893f000608dc53c9492817309bc4388407017102d6103801f2742026c49f826f0102014c0918127023e) (q (ReplayFast.packedGroup 6 0x245c52f8a3502da171c3aa931306220d2c011805d2bc231240f544e389c61422230c94f0006337a1d3c4550da21b4c46543918cba577c288866285bb030c05142b58c4211848b487f10be6436a14cc0530c9d084e15a8886836f022c04288a91801031e21083b1018e01f4004801f036e299c00183fd2742151c13c40c780fa002400f81b714ce000c1fe864b0ace0d84091810703e2016ca0495d9007e00442a382131e12401c0638fa6836f0ec43814189874e56c424040a180e6092442288470ee21d7c0db821d07a50096366842d0c92153412887230cfa0b7467591491ab243b4012886710da01b43e5887d103a062437889690d7e1af405085b50cae0a6439d83910e0d0d8e127836281b3095c00480d905dd01de03b83cd1b7d147e82f8f3b20324174830861b03ee0582281cecb03ee3eca1b6c2ff10e50da61b68503035a0da4027450386d62f72201c1d7080513fea0c8b5889ef32bc27b84ff0dd63804acd44ff9f520bfc700900889ef3e9c17f8e01200d09e615c9596823313dc13c40cb9312032c08c42b989fe0ae41638fe089ff28f47ae44f789ee0ae41638ed489ef3b241608eba89db26cc574853f15dd13967578ead057a3ae20cdc57103350aee2b882ba89af15c4a4844d38ae22f3a105c571041512be2b885a8808315c4020444d8ae211320f0c57103c104b62b8812c816315c405844098ae21022059c571016512962b88920894715c4679416d8ae205b224ac571148d123e2b88c0c80c315c4030448d8ae23692245c5710c7d121e2b88cf0890b15c46d744838ae2300a23fc57119f90ade2b882b688f315c457b40638ae2018a231c5710e41117e2b88800850f15c4143445d8ae22a22000c571000111462b8845088b715c437344558ae21b1a227c5710d85112e2b885fa889315c42fb40a98ae202a221ac57121bd10c62b885ae885715c428f44138ae213b214bc571052d103e18f883c857f26cc57882bf15d1102e01d94090012468a1ffc54d2a6907660ec87ac87eb15c467b43d38492430a1dcc01f26821bf21d4c4af1bb909fe125827e874f3964abe95f287471aec0018970873f0904a404399a8ea191c2a38642872f0cf42e240af8ae202bc6d743898ae2095460243878322077a1c0c1870e5a166c6bb437f923e5422090c57102410b6601f82d8854b144c152437d8706012a073d2e50cca039a1bdc50f2bb90de638e854713a50dd61cd869085d315c4174436f897e1b62064c571062e0cc422280c900c10d8e326817c86bf2aac05f8b1286b30dd46d88f8886a31acc6c3434d8c3a4a5a1a3d1fb095e504a1a2c1c504f9097e00f80558246002408389892b2e09e4018850504be1874255832f0fea1fc443188210022015415e8f67013e17bc0f883450c92265c83f837b06fe0d847ba93351f1d0d1628281070a9e145c09d425f824609e408380111f1a565c4c4850500623fec0d8825f27550d060a5916d1b510cbe8e6845f0c3a3e32192c72b29d50c3672c8dbc85fb279c23284b680eb481403a807713490bde001801f144d0916122878485d31ce4091853085cf00f402e95f105c3002404742db8676007c13e42d980ba12fc04942cf8012024a15dc399056d0ad6a3e87bc8567455c3e4891085631c8c35242af886a1b8423142ad801257ea154c48b000604d2098c1310d5e4efa064c22d0191077612d81dc81bf15c406f4091807e024202fc05f19390a9e36e848481ff03fc44542a580224daa07ec68f01f900460018010823b15c408e42a184d60aca146c57108b90a1606d90bb02750a0e12385d1018a52942f6427b80e24ac4974426d86b2028c4d589b88303150c2998af2802309ec0c082830cbe35a40048e0b26ae007c136942d20fe049c5f784a31a2600420c0c0bd066209ec32f80bd03024d5c00f826d0636008c141829719e6245c1fb42838ce609ea0c0d357003e02f40c0831b00460fbc1fc86d7052d0a0600f83ee84f7197c6b4827b26ae00245b8801f04da049ca16907f09da15d213dc0230cbe471c140812904ba095c6ea8627095a18a400e833127120c6c13d918912821aec94182f68503008c6b092db065209ee20c835284df0cbc82b42659ac25642131cb1715362854599867f048254da130c8bd1cca342c399425984c62ed412c826084c727942108415083e2b7c0718455186e075c1218bff176a2d6c8eb816f04e61edc765877f088607e41b98ec084c3107c5ff8415003e29cc5ad8273079a30dc221832917c247f444e4259883e475a106c6270296364209dc01f14d604ea0cdc6730a4105562a3820c827704eca55813b00120554015914082ab002400192e7012a04ec35d84f5003e29d4083806b0246049c2b8942d03360ca49d0932504b22edc1e29037197a055402e848d089e18245168cb91c9202244c4825f8eb21fe442e425999be567c1ec827925b201540d8864918560a4c5f241b186fa3e320cdc00325ce1aec00f8a75287a21fc392824b087a1f943b887a30f96066c0c290dd036e06c419e94312ac2054460f864904b20e2c13882d283372edc59d8c2b12f2309a04ac009027600fc00f80950276066c00f893f0b25066e09d800900061aec236801f0c5a097a04ac19b0129097e335850884b3121c469413b84b2002409d88970006007c53a943d07ae4b9c1e48d0b12b1) (ReplayFast.packedGroup 6 0x543209ccaef01de00140128aeb0d961b945518d291aa2220c418801f141a429c23a8adf0a722ba4af986770e8503d607788cf26160a744d940ef81ea03bc56940f5800a0f0c55140ef81de2b6400280f5141a2a8c1e78acd02ea148a07ac2f9000903be40c8004804b00140778ad9004a0f5c0cb8a0c804b00140128adf0b4603bc56c8163080a17f400189b281df009456f800501de26cc001801f15de0acc1908a0c81df009400280ef0566055c56f40ef804a2b7c00282510732055c5774025800a03bc4d9802515b204e450683d70b4e4f1c4b9853d15de2ba40d180f515a5068e23e916d04660ac207ac0ef1366009456c8005027228349e3853d15d211f42c387e50ee216547034025804a03bc4d980050dca2a8c07a8a0d0b4e01c415f847d0f7245b4564823303462b4c158c6e12269068e1ec86cd1c0e0614149947e81eb009407a825b06560d2c8a7402581de26cc00288e911da2bbc0d18a0d032603d412d8aa310b6453c0e58ad307620f9c566802515d211f421b41a395de03bc4d980050dca2a8c69481a281df2a8c077800303022e3433b8005003e28341268aef0dca34a41ec82b124322b62158c0fb247a11f4004825d031314b48b984c281df00140018aef003e283437280ef2852211443e8aa307aa0ac2077c01f141a00144368849285100165788189000a28342cd948715d50016292800501de2bc20c4c3bb1366062414ec01f1419062600285250762062456c941903022bbc9d88adf077626cc578829d15d656eca20801305010a761dd89b3000a14941d8818915b250640c080fb15de4c2c3f2882f0ee24ec456f8af111d6061c94d81510ade15d42a8837d08d21604337847515a635241ef86b913fe2b320c4c3bb136614941d8800515de2bc447583e907c609745668ad3154606146f08adf00120a740c083290a5a2b240c480430526028c1398f5e853b0014577852515e20f8c5698aa307d22b3412683bb1366520c42287cb053a2bac94a832915910eee29283b1000a2bbc3948af10a9a25cc1dd8ad8822f002405e400595e21c0c276800313662bc41f683e3141a2b4c5518071000a000c4d982510d161a245648ae90d6214f45fe911c800b000c4d984ed15e22a8c1f68a0d00e20f8c5698251022e166c2d28aeb15be51045748005000626cc3ad91570d6214c208bc4ed15e20f8c56983ed141a061400189b3154601c41d892f70ee61d7c08b8adf0a920f4c075853186562b2208bc003136613b45788aa307da283403883e315a606141d892f70ee61d7c3b687c904a214c408b80eb19ce2b22298caf109da2a8c1f18ad307d22b3400189b30a7a2ba4195944115924a5457545258e062bc2276caf119ce0cc221ac5990b710f5638886991a522bc41ec85a71aa10eee1d883ed07c628345698aa300e2522a190c24d07310ace17c82b314190be61ec8aa285670acc56f8aef0c8e0be456f801f13660f84569897715450be600f89b315be2bbc2a5905685672a8c1e7841f1599055e2a4825106562a8c0ab8ac8832f0ec400f89b3087204e456f94ab15e215242d1953482732b6400f89b3032e01ac09c8aa315a61b84add8ae906420ec41ea85de832f065c14ed48715e1065e56c88190e4e1b9400f89b3049e10f43f4881d099211d423e852515d2359c5774139803e26cc06e806b01162a8c1dd832115d24a8423e8717032e20aa07acaa3010a46e40c9825b053a2bc407a80a306562b248a584431c4a0734569936907860a4c7ac82730a6103d614e8af1003e064c07a88b907c256ec276899c81eb2bbc14e8af1154601ac7128ad301ea0f0c56482b305261e843bc40f584b603d4577829d15e22a8c00f89b300d60f0c09c8928853b0fb4a5540f5803e26cc042808b01ba03a4076843515d207ac23e80f482732bc412d8aa3003e26cc042808b00d60374128829d15de34a48a48ae908fa56ec17c8ad321d62b2408290ab025e10d40f58138853b2a8c8dc832b23e62b24221829d15a60a4c7e885db1f9d14965788727003e26cc127843d0fd2207423a847d15d203b429e85250cee46e4475848a8a6305d456644af803e4cfa190c24f01da14f42d5911d27961c343ad8af1102a49c419040a7807612bc09185dd2836029c2184527a1fe2a92291c25b03223302290c01f0a3f369c1fc4511aa6a2ec2089c11319c113c62b6809b11a913be392820e89bb158c2cb85a3191102ae05592ca83471534128872500e2169c1ec922925d249cc389821d0432068a0c0c1811a7512662e980ff06610de600f81a4851f0de42a4871c81a328bc14784992522034458483b3160912665818b8f145e0a3c1dd9291171511e624c897086d726142a1897c82db41947c5836b203503fe05983f681631aa4001816d016203fc972852f0696215c119822501ba20fc0e640ff82da35f400180dd0cba28d4277800d002a006c23f8851069602c40498022816305b46be866d0006037432e8297122e28d426084c90c5600fc056838f18460cc41a58445082a107c22780b101fe1d542b584791386267a23cc3c104f20464154826706b2176c13a8273210e147a07fc00301ba4a1c07f8087011d02c6058934682db19b400180dd0cba0a5c48b8a5f146a11440b687550a4e144443784f109ba0d2c0068015004611e404745118cda000c06e865d052e))) (q (ReplayFast.packedGroup 6 0x2a4242409f808a40f404f912712123a249d08f89239a1fe43ac87ef21c2029404a8335061202ac0648ff7006e103c829811b05fe0b941b687911a8a268c43c83fb209a07c41b084df065a0522055c0a5012a414c4848e8927423e2419d833511ba355409790f5082a4622052c9091d12046c052811b12123a240558eef00720e4434c8045207a027c893905f239a37d43f78fd121d2045407384c10c7a46f4708814705bd039e48481091d1102ae34c8045207a027c82f912712123a2408d8cad1f1237d47e880c91fee0bfc0558671176902ae022903d013e449c4848e89023632b47c4905f0d3237d47e886a9012a037451a82de808b2424744811b014a414c05589091d120254022893311ba080a022c0450d5211944848e890c563e2402280ab012a414c08d89c311ba199c1968296815701144848e89007e025406e811b0d12039c0558015003623ccaf4882a81cf242474480450d1200fc04a80dd0122467c41540ab92123a2404a80450d1200fc06e80ab0a5e089408180868157242416c8e88808b03cc4848e8901560254073804500ae4d62073c9091d12046c6568f89012a02ac8298eef01ce3fdc17f828e81cf2424744811b01e602ac04a80dd01ce017404884951ade04fc32f837481e702ac04a89e720a502ae04a905305fa242474484bf25ca025419a4089812a417c82989091d12022481e93a11f12187c055814b209a043c7778c5301e62f5c3ab87950fda237425d887881e724247449053012a022481e80ab021e3bbc0a593a11f12037408d82ff1fee197c4de80f313ce14ac02b869107360242079c0ab0236242474493a11f12414c04a8089207a043c77782ff01e63fda087c64f0a2612fc0cb84b6815724247448089207a00fc8298699021e4134055864f054a124c25f8ff7208e203427c905c815702ac08789091d124e847c48089207a02548298eef18a60bfc7fb80c9137a2374afb89c108ca080a087c089027e40f2055c089207a025482980ab008a143477789cf0a0e4172055c671011240f404a9053139e314c10980e08113027c4848e8902360224052ccad1f11027e22c809520a6242474484f50f5214140c78eee811300dc1389127012a417c82989091d12046c19787ef21d20224777803907220454826809f1fee02ac34c869d2bb6414c1389127006e0cbc3f790e927221464823851b20be19649b880a50fe2436486690e112123a2408d82eb0e0a043c7e888dd26f618c49ec87150545043e02e840f0c7a42e44fe810e81572424744811b01123bbc01c8391209a414c1389127006e0cbc3f790e9013e3fdc9c88519208e017482f8115012a03746fa8fd1121e18f48de830b1cb242e40c9815d070e2fd204fc0891dde35844848e89012a106c055408984e2449c01b832f0ff21d6482f8459023602247fb80c91fa223746fa93d90d32375490e840704c9025682f905312123a2408d8107195a048c7c48eef0c3e00447fb82ff013e025481e91270a0a2cb204ac0111fee242474481231dde046c6568f890012041c82993631a5e13d482681e50a2e025208ad04d0a2e43d49c88114842704d41aa89a2822b4b6c7fb404582360114040847a81db093c076811512ad04ce5348a85134a27b453f4075a40a01d40998a1e834709342ce87250bd6211441790a70ee21b2c8f584a72885065e0a595870a51065660e85c68317270c872884a808f1504023417986e205e20c4c43b03a5060635480dd004628d467383f6808b01141bd417d839e215a0bdc22d05f5058e23f815307420c7c14b415da9921a6a0abcf3d1e72176c79d413f8296143405841398a8e520a088c15508c1043e89784910c7204fa07bc423021e0ec42108ac701ed043e210833681eb120c0ca80d481df002c00a82f111c102d60eb82d702b901b63458a34804b09041e89496800b01b45068005004a2bac2d080f5000626cc551807101de09248f5876d105a4c142a88771108a347c23a81870dca0afca15916d0f3203a41168ac9085e1e0c2d985c715d901b607a800313662a8c0778005004a2bac365813904a201b456c91ef02fa50643f187b1016a0b240878307014502d605180f5000a04e4551802515d61b2c00189b300da2b641b18adf01de506429e8ae923de1f9441783310f3211d42bf85510ade15b40ba84bf00962b341398e6080db03d400189b304a204e455180ef000a009457586e511d60cac0518ac900da0afc34480b5146a2b4a05ac0eb05264c1c3e787cd0ec21e943df8111059a0bfc187406d800a2a8c0ab86450c82193407a832b1592000c0718139136603bc0128aeb0d9623a403682c302c62b4c0c5930704261f3c3e486830d0220c443d866f166a02d46a6416380d60f844b3936902f6043c4cd415781ea0cac56480050e4a04e4551802515d61f1c569815700d6216a0abc0f5000a1c941958ac91546009457581390f8e2b4c1f080ef0d961bdc44287a710f61f4c8ab88830ec2000c4d980eb0146094408882d305a20bfc139829106262b348d8870f08220cf42008ad4827300945758599000903d60128aeb000a166400286e5154634a457780ef004a2bac3658d511106212407a8435136503d657780ef000a009457586cb0dca2a8c6948d51110a1fac07a8ad9110620c4424801f04ba2834853847502720024a1481810312) (q (ReplayFast.packedGroup 6 0x2c5406180ed2a6a2dd4ad58ad709ce06dc01141f788420cec0f6c3b1000627243388b6f0a8a110c5ac84ff112a172c5be81e322ba4344ad58171249e108caf2894281d32434451825502e20734074844316b103a648688a302e209540e683b1115601ac0f68b650a921cb42d5953524262dd456b80e92c0a1be433441ed921a228c12a817111560734035808b010a110c1d88389047a2d6407480bb0e5a2932099c7b916e903c65148d571559038651389c700e62d8a021c0fb001211f491e91e5098645cc111401d803a29cc0218a69029e2a142a381f7000a39fca9a85cd06fe1a1c541804d8daa24b200ec1ed1466053c542804314d200744d28da10422107400280bf07fe04cc3dc9394803b07b40a78043009a4e540708009003901360f68a8703ee00140218a69029e2a1491087e91092002438090b32a6a2a0c078804d0eca085c540801d971a0074a694217808629a40a78a8503da2a1c365930d143d01360218a69029e2a140fb800524421f9441781ed150e233400992a5171a1204af984e7150211d402684770afd010e20f8042842308440a780f7134a2a140f68a870e4610e422089730fc24e543e990d11506108c20d8a4f14c64aec3fd839714b908462108a6883ef108c02141ed80ce1b643814043a3ae053c542804314d21cac45e84410fc61ec45278a33143e07b405d94fc83db053c02188bd0662293c5198a1f04e607b41fc8c470dae0a5c34a80e083db053c19d8a330022566c7c585db0071010e5278a33143e09cc20a8421088611145318005008602ec05f89a50652290416b91d702de3d9c17683b5158e29720b7c2f50896003400a816d817a088a021c421000a10542218a4f1466287c0218329134a05b43be87b502dd05b62108005082a110c02183292b6e038c53181d7149e28cc50f827303f2475c76083730a05010e53181d7149e28cc50f827314820b5c18087b70f5e1dfc8ab87d302da552465d821714fe07e414f83651ece010c76c414f800626940a781ed149e10542108a63000a28cc05f832b1482287c07582d704e605b43d7830083db107c0a741c980ce1b620a7c261029e072403386d90071072638f83a7272a2334336866714bd053e0338003012e12b4539413580a24c6207ed5e10045032672c80b32171019e0e4862b00ce1a644c580fd019205f4001862704061aa409a802305b243940c5889f029e07b4245414f84ce290c52c413581fa072431580670d32262c064817d0006189c10186a90762110c1a590f5026a099c0a181f700d600fc13e82e9068a06fc0e3823707b60ddc0a789bd199e1a320a7c727026e21440a780e9045a115c2b08211000a22444fa89df13e508de51a83f083ef080c1a590f5069e270a0e4c3a700cd05f622a86270cce0a840e440c980ce000c07e869913161aa4313862b0192199c221834b052e28d452f8d0507e20e1421189f7031a001408a817d03930cb4264417d9c4e22b40fb8e04822b0a84af0928281bf31041748c852505032607e846b0c56019c00186a90e0604542b58023133a043c5e38b6f0eaa09e42e1840b019232340b880df186608da08ac0670c561aa4313869913161c0c3338a3514be25ac08a899b04f2346499241159656107c0c640fd81fa189c3a4936300ce000c0be40fd8c4e11cc00680670d32262c354844308aa03f432f90d51a26245c20c83f081fb189c23980670d32262c9b187490016110c35480030cce28d46a183f5039248fc09b40e1950a29fc14a8a6880cf03844c084eb041a018431394d30646174c07e8067004503f60048b7080cf007c31394d314d60a5c642800b00ce0452070c627029619d43158323066a0cec87a802d01fa13a4070822d04ca2c346da84210b9213f411b42658676052c19a90f5005a18ac22184b704f1098e30e8346849f0d9c75f403782f208d2017c24f006e00bc77c424f8aa63e42124c923052d043e00480dd090202f40878924846757cc09d42138006189c06e88f882db455c3e980b4813f027c0b640ad815a13ca101c65d016219d20ffc6d711c1079e40b90e512e102862d28549014251720f2c28f0f7221e20dcc7270e462ec20c7c159030a1b3419f91d5073d05760eb92b882a7007c0018b0b14222c541908b128293051c3ee879f0d2249d4462412b8d12119494390e51056197409589050ac2171a0a3c83f1add047e1b886eb28e5046e37582b481a712c444640bd85c2024a047c03d234e016c1674061805a007c194844304ba107c21091d7017a002408f813b08be09e44b58e3704c500b6135802d0652097421081ff096605940a980611a5647ccafa402d84d60cd418f80bd00b600b4335867307e900b605e805b066a4e8418e831f062e4f548ce844308422b1c071841f052e11140b183a50dc21a34650808f16e2024c016803b1a7a001419984b712b6275c784408f81c6016c13584b7011e022c66c899d1322074c04f9054811f12dc02d840b011e256c01f80d3005a0bb4acd4115899211ca087c4d31149042642d81b92475040e06082dc81e7189c9b1802281cf00e49b081e7096a4102055c9a7062e136a054cc250a8630aa052c01f0c0e29ca04fc3b102f23c4204ad5a32511011674d838b03a500e64848e890156016c0528045012a037419d8335063a027c77780390212243c16f825b0322) (ReplayFast.packedGroup 6 0x26b450280730926025c071826d1c8100f627a89070ba2007c4d682510a8a0204021803d1556049455085a30272211c434814e824b020400f88d9024a156413680e302bd00f627a89070ba2007c4d685450102236413680e3007a2a84092855902bf24ac782403d803e13d413689070ba226b42a2808100861c9412885a3041e17ac01e821d108a15442ac882f26062a9a01ec5c3007a1d520a7caa1025325fc3508aaa824b171c11685c323821d542b6856f11de0d02040c8d9010215b4af686271a85020600f80e30abe158437d86d3119609b419d841f29260fb454d91d70101043e01d810e8243007c0e181bd051903ee7668ee3057a3afa078c15f07f103a64ce804281cb0e142b940618006018205dc2c7075102d611582ba8083007c02040ab8b422a3a046c3e3011902a6335819a814b000c1064041844a0102044c191081901c6091812080df0e4c4ed404f86ce0dcc78c4047835a013c1b28368803b01bc0238488802700042f1841f0ce201c400f801303de50f409d8a75003a151c29b898f01b6117457092e724c2161c64987e90ab21dfc2e385c303aa029200ec0010ce201c400f801303de29d420f943d0bb6007437295c507ae0222052cc1d0176143c30681f88113007c08384a307ee0222038c0dd13ce536c9f186731189007600981ef2b8a1174973400180e2000c00f80010156029407285d104b2314400e83c9077a51445ff80b5015100760388003003a02ac00080e50ba209646288c65014a0e8c2f085db064a1f9441780e9002657cc23a80f102a215bc2a88559276a3182078c01d00e2176c00080ab014a000c07285d104b2314463283250fca1dc494d839f18c24a7405440e98006319419287e90efe1f943b88bff28d205641f993cf00d6318405d8559032902ae038801f0006176c2a38541150a02ac6288443083e0d7460883cd007102ae0008541000a01c400f80030a8e2a1400e80e9185e0ef489d8071000615042a3801d000200140748c2f003e2a143b880aa81d315042a3800301d24a7464340e98a82007c0018547150a0e049308591191e02d600985d4800301c400180e90746007c00e85db03c6135c8ae84e7226243441138551016a066400085470a822a146438c2f0cde20cc3bb80aba21e0d72000c3a300e200740f1822722ba139c00180e909ae02d40cc91310aa2434400f85db01520004630866f10661fac21080f723de3142000c071074600740f180012be6089c8ae84e7000603a405584d7016a06640059131003e150c21080f70026106c8828c07262e2044140836881d355a41b54001803a0e8c038915d09ce078c26b8257000244c411387f30c1e02d606a80ab84ae116cafd4071803a0e8c40b803d8d1202c4952401d807a000c00e85410a8e322c2e680050bb602d201ec01d0a82151c4c585490746205c4fa86890b9a00142108331146a02aa00ec3a30bc2178c2ed80e918c6173400280b5102e09644be833125ca269c05582ab21de00740ce83b103be03da00ec03916b6310c00e868913ca01c40a7817107ba0f944a1841b17fe1adc96b8449007a27fa038c43d0fca1dc44be85c100e244e40a891eb043a05fc6308a4d024a0abc93a82a7017625242db84710ae900764f28c63044a0954afb80f7003a110426691390fd2106c10c8185030e1f7c61b8c2518c21c1488985510b7d02d600f80f7074603ec08380b501121e7c076c44300260d4a074c5450a86172c4f5800318ed02d612b801f020e03dc044844304fa30e40944081981205e41278eca80fb040c4ea80c5136d010e58a807d016a2dfc0408aad048e010c2e883c724822dbc43b9243099a2dd407489c9003e56ac87f40e9817e25a4903927a808702d45bf8081155a010c3ae89c8808701f405a88c316fe02045568247003e03a442689630bce14ecab095ab00862dd2074c7eb244210545ac407d969602d45bf8081155a2c5403e828316dd01f60408aad1696075c05a8b7f121a03a45ac92d5036e1fa44e488490fbe007c51481b516ca002423280f111322dd429d807d01d903c60408aad16fa0f1c0ec924b0176133428a40e996962c5405a8b7f121a03a44f185470a7609745b28b750652002444c8b210a5a2df405d830481d302045568b4b162a02d45bf80f1078e107c956867303a60a240e889c9115e2c8407480b516fe020455689351629074658a8b4b06522c8417a82d70ab63dac7fa8371201103c60408aad162a075c05a88c316fe1d743c089c9003e107c07841b7887202d44618b7f01022ab45688b8325aa0f1c5b7810716fe33a419c80e9a4922dd205ac003139219c45b78545162a020455685d11cfe2d644af87c10fb60cac59080eb016a0742040c0e916fe000c4e480810a8a19c45b7408181d22dfc0f6808081d3108434c833b01d2007c210839d010104ce18d829681db007c27f80b72ac103a60018b7f0a8e14ec2a18b6516ea2dbc0048d5a810310845ac953508420cc4040833b139203b45be8b1516b21cb4011806b026603a433890c916dd03a62e580e916dd04ce39680f72ac256ac2d581328103108400f80f709fe0204ab040ed884203b400f80f7145213fc868943681db10845ac825313924b5473f87e901da1d845b78023217601ac88e8b7481db041c48685d10b962ab45be842122ba43445ac84cd03ee)))) (q (q (ReplayFast.packedGroup 6 0x9340c3815901ae1dc404a81b281af2f5406a80a301ae1c2406787d702ba100c5d2833d1dc1035e5ea80d50146020c5e680631476166c49780d7173203642e68bd1107619cc1248bbb00ee1dc4422891d0222536c462407780c628ec0418bcd0b3601dc58940d9849a179c8a98bca81af2f5420f80ce81ab1084067c0cf17621cb42148083179a018c51d859b049a061c288843f0fd203545e8841b01ee2eac1a88bf303b60544035821f047e042c4e940d59762020c5e680631476166c28880cf030e24bc14289d322722c4a067cbb10e5a020c5e680631476166c0c3892f014635dc5cc80a90b9a2f4441d80130a2102a65d88083179a018c51d859b2351018e06b80a917320f9c031870317a9018e06b8063019e148c5d240cf81062f342cc80d701522e641f380cf007102a606b844301062f340548bd50b320d8406b80630a4605ac01c40a983ea035a031c0a901aa05d45cc8171003e274c0418bcd00c604841f68bd50b3217d40518bc5009e1744786406381062f340fa8bd50b3200e40318b1281ab02a406a81f50d2d035600f8151051e05c4051822917a202a400f89d301062f345dd8597261221144178171014605cc49784151756075c5c18bc50ce619ac45385510abe19bc2db8ba50dbe110c08440a982ea05c400f81511762028c96a87e90efe551c5e88083179a24bc05485d1178a034428885970b322eec41d8bd481a30a3c44c887881532ec406880808107020c51d80d9015205c405186f90ad6059c0ba95d122260d6c5cc804b17aa2e94077809f01d6110c5d840a9810628ec06a80831476064c0548bb104b6110c0e640a98146020c51d80ef003e274c121872d01020ec40e7806b01522f144d191770c6d02a606c80ef08da02a2077c0d9010628ec49785d10b9a2f145e8846d09c652f2075c3bf010103660418a3b01aa036407586730153020c51d81930152164c00f892f0cd6114c1dc8bbb051e2f542d19088815324bc38b80a881d7028c06c80831476007c4e989a301c6013c78340d9810628ec06a80a30b9a49445e840d5803e0d22067c3c31625020e067808303ca0cd2067c08313a6521c5ea824d2852211c3af8b1307b209ea05bc3d91625020e04180b7018f10845d840b7820e0684a438cef17aa020c21c8587278e1f943b887cb10fa02dc24980c7174a1b840ce80d9226a0aa2063c3d7030a0d0c4ee827f25e60ebc6c340b7a90e10e404181a119de2ec45dd8b13018e506405b82db007102de0aa8d5b084d020e0518083173202dc0678bb107d252aa067c04d29562f441d885cd010102de5ea80b701062e6405180d5174a03ac42687eb019d03ae2d390b3253a2f42067c587019d03561e2892d17a2173404080cf883e2ec205bc0a30482068436486e10daa2e945ea842d030a0f1405b8bb1037209143f287e90ee21f2c43e839519de02049e38e070fb21bcc1a881f3004e186c25c8201043e03ac55440b7810602b620f8b988107028c0418095015a068405b86fb19dd02de2218038815b068437086d5174a2f54677818f014b10545d54095879a2c4a041c0a306c22ec41e480810b9a2f4443b8424810331d40408bcd0b3612bc51d408198ea02045dd85a51476007c14788948103225404089a310f211f446f4081801202dc264847d055101ce2f48b9b1705018e1e783b5079a2f545d292911475013e08180bf1789011e2a289d8806f08d401b942480830da40238371009d00f601e842109ea00f40318331061207ec020801f01ee095c07c841b08462cc40398081094a020c8eb836902d2081420980228107095c00f800d002a033c05e82ee8103007c07b80830dae1b84040408388460cc407c8257003e0c240fd80ef01ea020c006894902da118a041c0f502ee42d41d68163075501ce211833101f2095c00f8003061207ec27a8c4707f21b5c099808300e603d495e4083803e0fe436b827d066203e412b8003061207ec27a813300e6035417740738662066415585d32af60782020c03d0662010419d868b0836108c03980831a2e113a041c331061207ec19d87030846106c07b868b09ea475c33686671a2e0a5c28483112b56270c11a8dcc80e700f421180f1008300f4039808304aa05c4198833b0d1613d40318041050e15ba041c03d02e242d48b08331061207ec0bd833b0106346409b4083999e493a039c25502e20cc419d830903f613d498e885f05d2493c0bd8d19199e04da031d15d00c602b44714063a2ba106c8c48423066243440f180f700e6095c0318661015a020ca1682ee80c7095c0f1833101f21a3400180f7044e434428f85d300c6067c2ea8081ab5600e2039c33106761a2c28f803919ce56aa01ec5d1120e00f40408a05000626b427a826d01c6151403980a30cda199c34c824d11b211547848d430db614240218d93153a0c54553811324aa521452d880880e7000c249807313190206502824d09ea2aac2a18081012a169409c8845105e02940268aa7030e1bec36486d70b061544381856f08860e141f740a5908e21a40944095954202545538559125a171c2e18717171a328204acaa11556093446c859b030e149c00484eb014a54dc26287111b4502065558543140a093427a89ad01022a84136873712762a9454c8125154e166c0c385bb0e220252092c5590b1a11f498982688103) (q (ReplayFast.packedGroup 6 0x45fc00e8017004e110c36c862700a21aa49d2804d01ba199c00d8a5f00da045426440518db2189c2218331009a0374333842300c1009e00e804d01ba022c04281c5037e071c2fa848f1292007404280170bea1b643138455190a04fc02681c7011606fc24781c906de110c9d286a901ba199c6a1893100da381445685011f3a421415e8fda803b19c4013804d08864e9400b80dd0762209c5b8801d07d60f7422a838f0cce19b42848033093a014456b894d09ba22c408640519fba367a019c05d081100762218331009a0374333866d00c1005e1a58051003a00cc03c80170992021c34586d90c4e013410190f5052e01948b08180810f005c0268051039200cc00e86d90c4e0df4071820302fa43d415489c3117e031406189b480a317d400b4033802e1b6431384650406013406e807904fa005c1b786d90c4e0074345846525ca0aa4333893102860df404581c5038e06fc247821304ce1c9c04289c3039206841d8817d00a20ddc0ad856f19b20d843f182870f620c64019808709ca3c4c18380fb04ea09dc0b0408789f6141c80082ff1f3d00ce12380c509ca3c4c7b480fb006609dc098401d803a01e602680170db20cac0a590f505f9005e0398671002d01ce0268c12803b013419d4017809a205c1d186890cda199c00e93a501ba350c52f80730016005400b92d71056009c171878a80e7013440b866d0cce0e8c34480dd089a080c0f3404d81da02e4221801f0022000c03c862700e64e4c0264079888603b4abc852080e70cc418481fb04921262026c5d3091a126200ec01d00060d72013c04d0886007c06e93a50ce219b4333802707d602c453e84790d52297c036928302ca0fd4465800b013611cc072406d81c609b40c6803d1e0d01860368d0507e1014600d8236809b108c013c6a90886199c336801f01ba28d422a891707e1006e3368667122e0a5a009c0130676004c485801b004e014410384210099014623286d91141013600d841516922aac0eb8027083e2ccc0008013138e242c02685cd16f620ec4918c972c120384219404d8026271c1af8aab04a2483c8a2877b0fb6210c3a685e916821c240ae40278026271c5b68001018600f4425842100a1006e0138a2706f2004c0138a27009a0d2455588c30086271c4858b3300c2096c03984151692075c000844300460cd403580850116021c00d806f16e635542be84330b32054442f8b7680e7004c4e3825116da212c01e80c100e501865ab809523de1fa43b0877f002601341a48aab138e242c000835f03fa49ec5bd8b731132004c4e38b6d109600f44af404d8086004c4e38b6300c22ccc026842116ae02543b7404d804e289c009820700862d8c2d1804d16da018459989c711864c24423875f10861dec1288aab1c5e2d5c12d800106be07f4277811324f62dec10d806b16e648c40fc822b02a2072a030c0130349013600981a500862d8c2d188c31666013404a8b57084210545558d01000101360218b630b460132028c0e31e0d0136009803d040e41542218e44804f004c02185a7004e212c5b6803d2111009e0d0802707fa107c66840278086169c01c85f511862d8c0d08013138e028447880f706bd004e0098b57004e1084555402785ee004c5ab841f166605640f8801f009a00d4013404d80262d5c221841f16660bdc0ab8cd1076e0222013c25d003e047429680608027013421c801f235254d401383fd009a10e400f801307f200e2009c051155617345bd80b90025014621c801f121603dc0268c75007a2db406d827d0071013617b85a70086009e17b804d004e00e42cd94ab16ed013621c801f07622b1ca24402781722d8c17b85a516c6009c5bb8439003e09f41d8872d23de50643f4835d0a6e21245b98d5b155623440268b7a804f009c1d891ef0fca1dc421c801f04fa0bdc051859b253631d40a89609007a08fc5b64027876247bc3f287710fc20bdc0c38439003e09f41258429020e02942cd9419253631d48f58151004e00f4028807916da1d2c11f88231556153c0f9851d0e7d02961d891ef0fca1dc417b824b0b3e47ac250941881470ec417b80a300860f7c5a091ef0b36431a051c24b0d4e1e1204ac3b107960ecc0218089958e2d02041c4f5098d0206011808b0046021409680dd2a5a2144193801b044a021a03bc30903f602bc193406381124c9201ac03b017a082c01a405380764a7a027c01f083e0532012c01f000634da000c00103e2009402989d3009e2f140318a3b01062f340f880e30b3615147824053800200945e285d10152045c0128bc5000217440318a3b0482020c5e68bbb0b3e109c2f288450ee202a403b80ac8003028c06380631a72028c01280631476020c5e6859b0102506400089a30552014c1564025812a018c51d80b7014a2ec40128bd1012a018c51d824d01062f3406880ab1776068c25c849f1a3d02ae23287250b360934055884511a2033a068c0a5176200945e8809501062f3436580631476373c2e680cf8842028a052c09500c628ec1268083179a49841eb858717761f9423280aa804b02543928083179a018c51d859b049a061c4978421083e028c5cc815907a2009447f91030eda03444169305214e154423a849f0b8653645dd850d0276131204acbd5019e02945ea80cf015a2f5406a80a301062f340318a3b0b36) (ReplayFast.packedGroup 6 0x280a00ec00701c5006600383348027001c4fc4011800e0372001c003012d003e6e1802880130cec003c00b0046000e26a87032742001c00f83310246004400c8003004a04ec972805d189202f2001c009000e003c1178011003201ac00f8003161628c45d6806900aa09341488b36801f004400c80e6800f007c09381230012004402880190652107c2108415222a00d40b7823102ae4c9412f800702a6003ca23401180320024035801f000603dc008801d0026010c24e847500420ca420f8415009e08c40194021aa0a12f2008c0190012007424e801100ba42e48778163225d007600f8057083e1342008c01f093a0b9c15c80cb0952227a007c0370956004468640078246003c003801900d6007c13c8043003a191c82b8fa7200e0bfc04c4019804e1164004801f0042001c00c80452ac2422a013c031007e18ac22c800900d6007c013800d15220b6405e8059027608cc38b80470e16227c20b40379de600440d8403188b201ac010800720ae0114013c019003a00c400484d5024600fc315801f001a2a4405e8b0b004a009c0ff813d09ee010a018c01d0c5602e4008829904762c2a00ec0b90016007401880271d0d00c6004812309aa2c2c01393a10049009e00f858f083e4662012c0112b3500760128027006e0f6c1b0841f09ea001c0048b4d0e56007c50e824b087e1f8c3d88b0b003a4f640018123001e00c43c38049060619dc33d82d50ba60d3404783d7044100de0048123001e2c2c5ad80c508462a82013c025001602e4743841f090e1b5c02b4025804a007c01380b9034e002c74340278172110c7438329003e2c2c58e84d1011a39ec16b8415168d009600484d5222a007c01a896b1651001e005870300060094009841f06520d2c0018007133609e4186802c800f001c88a8036804b002c05c8025003e000c1fe80268037005c00d4029946e00e2013c01704dd003e785802f004e003c761845900a600ec720806300ca00a477f87951cb21d3c768949900f500ee785800f1d86013401d8371007a3bb2026c00f041200ee782800f1d86009c0058f091dda0b1c3e2402f80c600bc75a8f05004e019c77f8497001e3b0c6ee82c71e1100be02d8067005e0c240338eff009a009c22c803a80b70c240338eff009a009c22c806d1c8200ee01d805b0982024a036c00f1d860b14031404d9e0a003c7618ed1009a002c4b6404d804e125c007804d1d85019e005802300163bb4782800f1d86009c02e8f09058e02ec3778eb50076024c02180bd001254b409681c10376020418c807680cb126c09a402f804e116424e8eff001e3b0c01780531c824f343a887f92601013688c81a90f39003e0138459001e124ca4c849d00ca007caf8400f801e0a2c033400f801e4e8402640679e16019c0078eed1e12046c0134067801e3bb41b0837324c63ad2032c02708b2124ca4c829b0939003e1c18f0900a6009c22c91ed288a0a244088eb51e163904a4c8603001e0194066838d06b63b7a032c0271016034c3f78ed10f8602744038ede80a73c140d0802708b2002c77681ab035e3ad47208053005e102c76882631e11014e0058eed035e39040d580531d69018e0058eec80af34cc00f80630675011e34a86c4802f018c338801700ae000c03284c10406011a032c06300ae38a2031c671002e0e8c02b86a90a5e000c06e800b028e002c0c1401780161c0c4ce8057002e019c2604017802e018c338882680c7002c381899d0e8a018c02b800300be13040178bbd13de19c463380c31dda3c2476182c700c9019e22c8019008501967768eff1e123b0c08f8f0a80c7015c24e849300c501360268f0880af002c22888cb000619c407e80b101ba1aa4245876709e1011e00d862700c619c4333800b01ba32c4033846b232e03f4032818b0552099c1ac8273008e05f44fb83c10a0e046200dc06d08f2142c036881708de11e428690f50c9e0374313800b002e024402b801a80db002c23282fd01fa065a032c0b901ba132401f812a808f02e40234063801619c407940618172002c38184cb1406103c087405f88b2009a028ca7700710126a9286a0808b191c32580428043008409d40278032009a01ec1c514d5009e005870301d1006601e801d001618ac4cd804904f2016c049840b02e2070400c822d00be0c7415b860b0c76009c953940d0ad61c0c2329313008900664cd804904f2016c049840b02e2006421881eb0e061194022c99d132201147d2403d803a18ac01e404d9dda0b2c720403d802e002c01e4045a11e0b1c82a403d84f2016c381899d02c6011201bd56b2ace39c41608ea0804f09e4031805b017900760058703001640ec3a28f9120ee0b1c021800b207641dc3779072803705240a3928f053e0bcc1ba40158e06267401b81d2801b005400680bc802f008c005c0730ce2007400b801b274a009c941803d00a2018400583310472111c05a859300c9002e00b93a5003a009c0308051250600f4354801b009a0cac972829702ca03fc059847f01be01fc00580150d0e57040414065874e29da030d56f2115014600b8027003a4e94941804d01ba2f9c85c403d81921322013c01b14d5007600b801b009a007404b83a72ac2422474f803d0ce201d200ec6d90c4e005c354801b009a037433886671a86072452f803d2b56422200dc01d004e))) (q (ReplayFast.packedGroup 4 0x1040bc8359003e0184097401da742005c008814b000a0034005801500761ee4924869509e1006e006800b002a1c0c01c927f0312002c2ed809e80234e84002800b001a005c00a90f5000e00ec02080a70a290036006801106ae006600b8415001100460a081450016000c00880370045004600b800b039a073c12d92fa801b000c0228011000a002c011800d0032006c30886030d7200d4233856c803700440058023006e4bd200cc0110016008c01b840f08564bd2008c005002e002c42d819104b607340458141003201bc080802d03b9000e0058023002e000c1bc8017003a009402f8017000a002c9d0801d004a00544ce8013000600440188071130e00bc26c801b042a00ac24e401d80260014335867325ca1a5402e80468027005c00c4005803a1d1400b800b001200643818005005e00cc021802100260d62002c00b002e1c0c00484210e8a0124002899d06b2010c009c273083e00f2002c04d000a2f1c05f8012803b00742108045802e002200dc0451779001e003801a80230044450404d800e01f2024c00704d9011e008844c808b001c39a4043800e268a01fc0071ef900f600384ce8077001c6ca4037800e467a01ac0111a0500ce003884a8063001c44d402980221212013c0071aa9009600389e68043001c967401f800e) (q (ReplayFast.packedGroup 2 0xec1ac8273004d001600790f500324622000c00b2742003c0068015000e130402e865f238e00143818017000200fc3dc800921e9003e9d0800500161c0c00680170022052c260801500ba006c000803f0f720414004c4e10012003c222808b0051006e008801702964e84006800b002a07a4381801b003a) (ReplayFast.packedGroup 1 0x841f0089000600980030002003400584cb000e012c00a400180161c0c0068017274200540008005003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39001 : (runProg 6 (evenMask 217) (s39001,get4 s39001 0) p39001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h48 h84 h86 h88 h94 h104 h106 h108 h116 h118 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u125 := (R u126 (R u118 (R u94 Z3212 94) 118) 126)
  have u128 := (R u126 (R u118 (R u94 Z3218 94) 118) 126)
  have u122 := (R u126 (R u118 (R u94 Z3221 94) 118) 126)
  have u110 := (R u126 (R u118 (R u94 Z3223 94) 118) 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7464 u110 110),(R u1 Z3 1)⟩,⟨(R Z697 u30 30),Z4892,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1469 u30 30),Z5543,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2526 113),(R Z6602 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z172,Z3862,(R (R Z7788 u108 108) u116 116),Z172⟩,⟨Z887,Z5023,Z887,Z887⟩,⟨Z1798,Z5793,Z1798,Z1798⟩,⟨(R u63 Z2821 63),(R Z6790 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4214 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5193 u84 84) u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1933,(R Z6090 u116 116),Z1933,Z1933⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z7009 u104 104),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z513 15),Z4566,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1322,(R Z5313 u86 86),Z1322,Z1322⟩,⟨(R Z2211 u47 47),(R Z6322 u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3458,Z7228,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7596 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z742 79),(R Z4929 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5599,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u49 Z2549 49),(R (R Z6652 u104 104) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3982 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z937,(R Z5063 u84 84),Z937,Z937⟩,⟨Z1825,Z5954,Z1825,Z1825⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z6866 u104 104) u116 116),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z390,(R Z4270 u86 86),Z390,Z390⟩,⟨(R u88 Z1165 88),(R Z5220 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1990,(R Z6152 u108 108),Z1990,Z1990⟩,⟨(R (R u127 (R Z3263 u125 125) 127) u128 128),(R Z7050 u116 116),(R (R u127 (R Z3263 u125 125) 127) u128 128),(R (R u127 (R Z3263 u125 125) 127) u128 128)⟩⟩,⟨⟨Z565,Z4737,Z565,Z565⟩,⟨Z1382,(R Z5343 u86 86),Z1382,Z1382⟩,⟨Z2252,Z6428,Z2252,Z2252⟩,⟨Z3508,(R Z7269 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7649 u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z759 15),Z4957,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1631 u24 24),Z5700,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2656,(R Z6724 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z262,Z4066,Z262,Z262⟩,⟨Z979,(R Z5083 u86 86),Z979,Z979⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5996,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2986 u42 42) u62 62),Z6905,(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4346,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,(R Z5244 u84 84),Z1238,Z1238⟩,⟨(R u48 Z2041 48),(R Z6206 u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3328,(R Z7117 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z602,(R Z4775 u84 84),Z602,Z602⟩,⟨Z1402,(R Z5384 u86 86),Z1402,Z1402⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3542,(R Z7304 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R (R Z7681 u108 108) u122 122),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4991,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u42 42),Z5755,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2738 113),(R Z6759 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4138,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1037,Z5149,Z1037,Z1037⟩,⟨Z1901,Z6042,Z1901,Z1901⟩,⟨(R u127 Z3063 127),(R Z6967 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4458,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1288,(R Z5272 u84 84),Z1288,Z1288⟩,⟨(R u106 Z2116 106),Z6264,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3397,(R Z7184 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),Z4850,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1426,Z5464,Z1426,Z1426⟩,⟨(R u48 Z2468 48),(R Z6550 u108 108),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3614,(R (R Z7380 u104 104) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R (R Z7473 u104 104) u122 122),(R u1 Z18 1)⟩,⟨Z708,Z4910,Z708,Z708⟩,⟨(R u94 Z1479 94),Z5549,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2530 113),(R Z6612 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z180,Z3868,(R (R (R Z7823 u104 104) u108 108) u110 110),Z180⟩,⟨(R (R Z912 u84 84) u86 86),Z5030,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1812,Z5805,Z1812,Z1812⟩,⟨(R u127 Z2840 127),(R Z6824 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z354,(R Z4234 u84 84),Z354,Z354⟩,⟨Z1129,(R (R Z5197 u84 84) u86 86),Z1129,Z1129⟩,⟨Z1942,Z6104,Z1942,Z1942⟩,⟨(R u63 Z3232 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4590,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1331 94),(R Z5325 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2230,(R Z6336 u110 110),Z2230,Z2230⟩,⟨Z3465,(R Z7233 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R Z7617 u104 104) u122 122),(R u1 Z38 1)⟩,⟨(R u79 Z746 79),(R Z4935 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5612,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6674 u108 108) u110 110),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3998,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z943,(R Z5068 u84 84),Z943,Z943⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6878 u110 110) u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4282 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u88 Z1216 88),(R Z5225 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2024 u104 104),Z6174,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7079 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z580,Z4745,Z580,Z580⟩,⟨Z1389,(R Z5354 u86 86),Z1389,Z1389⟩,⟨Z2262,(R Z6438 u116 116),Z2262,Z2262⟩,⟨Z3517,(R (R Z7277 u104 104) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7657 u116 116),(R u65 Z70 65)⟩,⟨(R u15 Z763 15),Z4967,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5714,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6735,Z2665,Z2665⟩⟩,⟨⟨Z269,Z4080,Z269,Z269⟩,⟨Z986,Z5093,Z986,Z986⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6004 u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3018,(R Z6914 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4370,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1248,(R Z5255 u84 84),Z1248,Z1248⟩,⟨(R u48 Z2048 48),(R Z6214 u108 108),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3352,(R (R Z7163 u108 108) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z612,(R Z4782 u84 84),Z612,Z612⟩,⟨Z1406,(R Z5394 u86 86),Z1406,Z1406⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6480 u110 110),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3572,Z7333,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R Z7734 u104 104),Z139⟩,⟨(R u113 (R u65 Z847 65) 113),Z5003,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z1752 106),Z5762,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u118 Z2782 118),Z6764,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z300,Z4153,Z300,Z300⟩,⟨Z1048,Z5157,Z1048,Z1048⟩,⟨Z1913,Z6062,Z1913,Z1913⟩,⟨Z3085,Z6973,Z3085,Z3085⟩⟩,⟨⟨(R u106 Z492 106),Z4482,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1296,(R Z5279 u84 84),Z1296,Z1296⟩,⟨Z2135,(R Z6274 u108 108),Z2135,Z2135⟩,⟨Z3418,Z7192,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),Z4862,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1433,Z5494,Z1433,Z1433⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6558 u116 116),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3618,Z7411,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,Z7568,(R u65 Z22 65)⟩,⟨(R Z719 u110 110),(R (R Z4921 u84 84) u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u94 Z1527 94),Z5556,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2534 113),(R Z6632 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z189,Z3881,(R (R (R Z7831 u104 104) u116 116) u122 122),Z189⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z6841 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4248 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1151 u24 24),(R (R Z5202 u84 84) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u118 Z1960 118),Z6130,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z3241 63),(R (R Z7033 u110 110) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4642,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1363,(R Z5331 u86 86),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z6404,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3491,(R Z7250 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R (R Z7627 u110 110) u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z750 79),(R Z4942 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5629,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6686 u108 108) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z965 u84 84),(R Z5074 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1833,Z5972,Z1833,Z1833⟩,⟨(R u49 Z2929 49),Z6886,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5230 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2029,Z6186,Z2029,Z2029⟩,⟨Z3318,(R Z7102 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z586,Z4758,Z586,Z586⟩,⟨Z1394,(R Z5370 u86 86),Z1394,Z1394⟩,⟨Z2301,Z6454,Z2301,Z2301⟩,⟨Z3528,(R (R Z7287 u110 110) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R Z7664 u116 116),(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4971,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5722,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2670,Z6748,Z2670,Z2670⟩⟩,⟨⟨Z277,Z4100,Z277,Z277⟩,⟨(R Z995 u24 24),Z5113,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1874,(R Z6016 u110 110),Z1874,Z1874⟩,⟨(R u127 Z3045 127),(R Z6925 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4402,Z459,Z459⟩,⟨Z1265,(R Z5260 u84 84),Z1265,Z1265⟩,⟨Z2083,(R Z6222 u116 116),Z2083,Z2083⟩,⟨Z3359,(R (R Z7169 u110 110) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R Z616 u108 108),(R Z4791 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1410,(R Z5409 u86 86),Z1410,Z1410⟩,⟨(R u48 Z2363 48),Z6534,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3579,(R Z7338 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3842,(R Z7744 u110 110),Z158⟩,⟨Z864,Z5010,Z864,Z864⟩,⟨(R u106 Z1758 106),Z5774,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6772 u104 104),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u15 Z318 15),Z4178,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1065,Z5163,Z1065,Z1065⟩,⟨Z1922,Z6070,Z1922,Z1922⟩,⟨Z3093,(R Z6978 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z498 106),Z4518,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1303,(R Z5286 u84 84),Z1303,Z1303⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6292 u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3434,(R Z7199 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z671,Z4868,Z671,Z671⟩,⟨(R Z1442 u84 84),Z5511,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2514 49),(R Z6574 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3633,Z7425,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R Z7573 u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z731 15),(R Z4925 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5575,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2541,(R (R Z6640 u104 104) u110 110),Z2541,Z2541⟩⟩,⟨⟨(R Z193 u84 84),(R Z3911 u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z925,(R Z5058 u84 84),Z925,Z925⟩,⟨Z1821,Z5835,Z1821,Z1821⟩,⟨Z2859,(R Z6851 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z379 u24 24),(R Z4259 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u88 Z1158 88),(R Z5209 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1978,(R Z6142 u104 104),Z1978,Z1978⟩,⟨(R u127 Z3258 127),Z7040,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4704,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1375,(R Z5337 u86 86),Z1375,Z1375⟩,⟨(R u48 Z2248 48),Z6416,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3498,(R Z7260 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7644,(R u65 Z62 65)⟩,⟨(R u79 Z754 79),(R Z4947 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,Z5664,Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,(R Z4056 u84 84),Z244,Z244⟩,⟨Z972,(R Z5078 u86 86),Z972,Z972⟩,⟨Z1837,Z5984,Z1837,Z1837⟩,⟨(R u113 Z2958 113),(R Z6898 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5236 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2036,Z6198,Z2036,Z2036⟩,⟨Z3324,(R Z7111 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z591,(R (R Z4768 u84 84) u86 86),Z591,Z591⟩,⟨Z1398,(R Z5376 u86 86),Z1398,Z1398⟩,⟨Z2314,Z6464,Z2314,Z2314⟩,⟨Z3536,Z7295,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R (R Z7672 u104 104) u122 122),(R u65 Z116 65)⟩,⟨(R u79 Z789 79),Z4980,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6754,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z288,(R Z4122 u84 84),Z288,Z288⟩,⟨Z1026,Z5139,Z1026,Z1026⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,⟨(R u127 Z3056 127),Z6934,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z471,Z4422,Z471,Z471⟩,⟨Z1283,(R Z5266 u84 84),Z1283,Z1283⟩,⟨(R u106 Z2110 106),Z6244,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3380,Z7176,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z622 15),Z4818,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1414,Z5423,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6542 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3594,(R Z7359 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z164,Z3854,(R (R Z7760 u108 108) u116 116),Z164⟩,⟨Z878,Z5016,Z878,Z878⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u63 Z2808 63),Z6783,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4202 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1072 u86 86),Z5181,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1926,Z6080,Z1926,Z1926⟩,⟨Z3097,(R Z6994 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u106 Z504 106),Z4542,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1316,(R Z5301 u84 84),Z1316,Z1316⟩,⟨Z2191,Z6310,Z2191,Z2191⟩,⟨Z3451,(R Z7222 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z692 u30 30),Z4874,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1446 u84 84),Z5532,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2518 49),(R Z6584 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3641,(R Z7430 u110 110),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z7469 u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z702,Z4901,Z702,Z702⟩,⟨(R Z1470 u30 30),Z5545,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2527 113),(R Z6604 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z174,Z3863,(R (R Z7799 u104 104) u110 110),Z174⟩,⟨Z888,Z5024,Z888,Z888⟩,⟨Z1799,Z5794,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z6817 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4218 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5194 u84 84) u86 86),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z1935,(R Z6092 u116 116),Z1935,Z1935⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7012 u110 110),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z517 15),Z4570,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1325 94),(R Z5314 u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2212 u47 47),(R Z6324 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3460,Z7229,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7604 u122 122),Z35⟩,⟨(R u79 Z743 79),(R Z4931 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5606,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u49 Z2550 49),(R Z6656 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3986 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z939,(R Z5064 u84 84),Z939,Z939⟩,⟨Z1826,Z5956,Z1826,Z1826⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z6874 u108 108) u110 110),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4274 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1167,(R Z5222 u84 84),Z1167,Z1167⟩,⟨(R Z2001 u47 47),(R Z6156 u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z3269 63),Z7053,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z569,Z4741,Z569,Z569⟩,⟨Z1383,(R Z5344 u86 86),Z1383,Z1383⟩,⟨(R u48 Z2259 48),(R Z6430 u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3510,(R (R Z7273 u104 104) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7651 u122 122),(R u65 Z67 65)⟩,⟨(R u15 Z760 15),Z4961,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5708,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2658,(R Z6726 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z263,Z4070,Z263,Z263⟩,⟨Z980,(R Z5085 u86 86),Z980,Z980⟩,⟨(R (R Z1866 u104 104) u108 108),Z5998,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2989 u42 42),(R Z6910 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,(R Z5245 u84 84),Z1241,Z1241⟩,⟨(R u48 Z2044 48),(R Z6208 u104 104),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3335,(R (R Z7153 u104 104) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z603,(R Z4776 u84 84),Z603,Z603⟩,⟨Z1403,(R Z5385 u86 86),Z1403,Z1403⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6474 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3553,(R Z7306 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R (R Z7682 u110 110) u116 116),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4993,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u42 42),Z5756,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2739 113),(R Z6760 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4142,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1038,Z5151,Z1038,Z1038⟩,⟨Z1905,Z6052,Z1905,Z1905⟩,⟨Z3068,(R Z6968 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R Z485 u42 42),Z4462,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1290,(R Z5274 u84 84),Z1290,Z1290⟩,⟨(R u106 Z2119 106),(R Z6266 u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3399,(R Z7185 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),Z4851,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1427,Z5465,Z1427,Z1427⟩,⟨(R u48 Z2469 48),(R Z6552 u108 108),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3615,(R (R Z7388 u108 108) u110 110),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R (R Z7480 u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u94 Z709 94),Z4911,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1481 94),Z5551,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),(R Z6616 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z182,Z3871,(R (R (R Z7824 u104 104) u108 108) u116 116),Z182⟩,⟨(R (R Z913 u84 84) u86 86),Z5033,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1813,Z5808,Z1813,Z1813⟩,⟨(R u127 Z2841 127),(R Z6825 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z360,(R Z4242 u84 84),Z360,Z360⟩,⟨Z1141,(R (R Z5198 u84 84) u86 86),Z1141,Z1141⟩,⟨(R Z1948 u54 54),Z6108,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u63 Z3233 63),(R (R Z7021 u104 104) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4610,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1338 u122 122),(R Z5327 u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2235,(R Z6338 u116 116),Z2235,Z2235⟩,⟨Z3467,(R Z7234 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R (R Z7623 u108 108) u110 110),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),(R Z4938 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5614,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R (R Z6676 u108 108) u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4002,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z960,(R Z5070 u84 84),Z960,Z960⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨Z2912,(R (R Z6882 u116 116) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4290 u86 86),Z406,Z406⟩,⟨(R u88 Z1217 88),(R Z5226 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2025 u104 104),Z6176,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3273 63),(R Z7081 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z581,Z4749,Z581,Z581⟩,⟨Z1390,(R Z5360 u86 86),Z1390,Z1390⟩,⟨(R Z2266 u42 42),(R Z6445 u122 122),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3519,(R (R Z7283 u108 108) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7659 u122 122),(R u65 Z71 65)⟩,⟨(R u15 Z764 15),Z4968,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5715,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2666,(R Z6743 u108 108),Z2666,Z2666⟩⟩,⟨⟨Z270,Z4082,Z270,Z270⟩,⟨Z990,Z5105,Z990,Z990⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6008,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z3024 63),(R Z6916 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4378,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1259,(R Z5256 u84 84),Z1259,Z1259⟩,⟨Z2049,(R Z6216 u108 108),Z2049,Z2049⟩,⟨Z3353,(R (R Z7164 u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z613 u108 108),(R Z4785 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1407,(R Z5395 u86 86),Z1407,Z1407⟩,⟨(R u48 Z2350 48),(R Z6482 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3575,Z7334,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7736 u108 108),Z141⟩,⟨(R u113 (R u65 Z853 65) 113),Z5004,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z1753 106),Z5763,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6767,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4154,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1049,Z5159,Z1049,Z1049⟩,⟨Z1918,Z6064,Z1918,Z1918⟩,⟨Z3086,Z6974,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z495 106),Z4490,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1297,(R Z5280 u84 84),Z1297,Z1297⟩,⟨(R u106 Z2171 106),(R Z6276 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3420,(R Z7195 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),Z4863,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1436,Z5501,Z1436,Z1436⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6566 u122 122),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3619,(R Z7419 u110 110),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,Z7569,(R u65 Z23 65)⟩,⟨(R u15 Z726 15),(R Z4922 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 Z1529 94),Z5557,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2536 113),(R (R Z6634 u104 104) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R (R (R Z7843 u108 108) u110 110) u116 116),(R Z190 u84 84)⟩,⟨Z922,Z5049,Z922,Z922⟩,⟨Z1818,Z5825,Z1818,Z1818⟩,⟨(R u127 Z2850 127),(R Z6843 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4254 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1153 u24 24),(R (R Z5205 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1969 118),Z6132,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u63 Z3245 63),(R (R Z7035 u116 116) u122 122),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4682,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1364,(R Z5332 u86 86),Z1364,Z1364⟩,⟨(R Z2240 u108 108),Z6410,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3493,(R Z7252 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R (R Z7629 u110 110) u122 122),(R u1 Z43 1)⟩,⟨(R u79 Z751 79),(R Z4943 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5645,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z966 u84 84),(R Z5075 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R u49 Z2932 49),Z6889,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4308 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5232 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 Z2032 48),Z6188,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3320,(R Z7104 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z588,Z4759,Z588,Z588⟩,⟨Z1395,(R Z5371 u86 86),Z1395,Z1395⟩,⟨Z2302,Z6456,Z2302,Z2302⟩,⟨Z3530,(R (R Z7289 u110 110) u122 122),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3771,(R (R Z7668 u104 104) u108 108),(R u1 Z100 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4973,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5723,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,Z6749,Z2671,Z2671⟩⟩,⟨⟨Z282,Z4110,Z282,Z282⟩,⟨(R Z996 u24 24),Z5118,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1879,(R Z6018 u116 116),Z1879,Z1879⟩,⟨(R u127 Z3049 127),(R Z6927 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z460,Z4410,Z460,Z460⟩,⟨Z1268,(R Z5262 u84 84),Z1268,Z1268⟩,⟨Z2095,(R Z6230 u122 122),Z2095,Z2095⟩,⟨Z3372,(R (R Z7171 u116 116) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R Z617 u108 108),(R Z4796 u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1411,(R Z5410 u86 86),Z1411,Z1411⟩,⟨(R (R Z2373 u42 42) u62 62),Z6536,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3589,(R Z7339 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3847,(R (R Z7749 u104 104) u108 108),Z159⟩,⟨Z875,Z5012,Z875,Z875⟩,⟨Z1761,Z5776,Z1761,Z1761⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6774 u108 108),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4190 u84 84) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1069,Z5169,Z1069,Z1069⟩,⟨Z1923,Z6072,Z1923,Z1923⟩,⟨Z3094,(R Z6979 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z500 106),Z4522,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1304,(R Z5289 u84 84),Z1304,Z1304⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6298,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3436,(R Z7201 u122 122),Z3436,Z3436⟩⟩,⟨⟨Z678,Z4870,Z678,Z678⟩,⟨Z1443,Z5519,Z1443,Z1443⟩,⟨(R u49 Z2515 49),(R Z6576 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3635,Z7426,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7574 u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),(R Z4926 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5579,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u49 Z2543 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z194,Z3915,Z194,Z194⟩,⟨Z926,(R Z5059 u84 84),Z926,Z926⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2865,(R Z6853 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z380,(R Z4262 u86 86),Z380,Z380⟩,⟨(R u88 Z1159 88),(R Z5210 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1980,(R Z6144 u104 104),Z1980,Z1980⟩,⟨(R u127 Z3259 127),Z7041,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4722,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1376,(R Z5338 u86 86),Z1376,Z1376⟩,⟨(R u48 Z2249 48),Z6420,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3500,(R Z7262 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7645 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z755 79),(R Z4949 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5675,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z6714,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,(R Z4058 u86 86),Z247,Z247⟩,⟨Z973,(R Z5079 u86 86),Z973,Z973⟩,⟨Z1838,Z5990,Z1838,Z1838⟩,⟨(R (R Z2961 u122 122) u125 125),Z6901,(R (R Z2961 u122 122) u125 125),(R (R Z2961 u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z426 1),Z4326,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5237 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u48 Z2038 48),Z6200,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3325,(R Z7113 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z593,(R Z4770 u84 84),Z593,Z593⟩,⟨Z1399,(R Z5379 u86 86),Z1399,Z1399⟩,⟨(R Z2318 u47 47),(R Z6466 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3538,(R Z7300 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R Z7673 u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z790 79),Z4981,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1733 u42 42),Z5745,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6755,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z291,(R Z4126 u86 86),Z291,Z291⟩,⟨Z1027,Z5142,Z1027,Z1027⟩,⟨Z1896,Z6034,Z1896,Z1896⟩,⟨(R u127 Z3057 127),(R Z6943 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z473,Z4430,Z473,Z473⟩,⟨Z1285,(R Z5268 u84 84),Z1285,Z1285⟩,⟨(R u106 Z2112 106),Z6248,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3392,Z7178,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),Z4823,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1421,Z5426,Z1421,Z1421⟩,⟨(R u48 Z2465 48),(R Z6544 u104 104),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3595,(R Z7370 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z165,Z3858,(R (R Z7762 u108 108) u122 122),Z165⟩,⟨Z879,Z5018,Z879,Z879⟩,⟨Z1789,Z5786,Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R Z6786 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4206 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1074 u86 86),Z5184,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1928,(R Z6082 u108 108),Z1928,Z1928⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z6996 u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u106 Z505 106),Z4548,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1317,(R Z5304 u84 84),Z1317,Z1317⟩,⟨Z2197,Z6312,Z2197,Z2197⟩,⟨Z3452,(R Z7223 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R Z694 u30 30),Z4877,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1447,Z5533,Z1447,Z1447⟩,⟨(R u49 Z2521 49),(R Z6588 u110 110),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3642,(R Z7431 u116 116),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R (R Z7470 u104 104) u110 110),(R u1 Z9 1)⟩,⟨(R u94 Z703 94),(R Z4904 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1471 u30 30),Z5546,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z176,Z3864,(R (R Z7800 u104 104) u116 116),Z176⟩,⟨Z889,Z5026,Z889,Z889⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨(R u127 Z2834 127),Z6819,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4222 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5195 u84 84) u86 86),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1937,(R Z6100 u122 122),Z1937,Z1937⟩,⟨(R u63 Z3140 63),(R (R Z7017 u104 104) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4578,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1326 94),(R Z5315 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2214 u47 47),(R Z6330 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3463,Z7230,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R Z7611 u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),(R Z4932 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5608,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2551 49),(R Z6660 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3990,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨Z1827,Z5958,Z1827,Z1827⟩,⟨(R Z2884 u24 24),(R (R Z6875 u108 108) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4278 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1171,(R Z5223 u84 84),Z1171,Z1171⟩,⟨(R Z2002 u47 47),(R Z6168 u122 122),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7061 u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z574,Z4742,Z574,Z574⟩,⟨Z1387,(R Z5349 u86 86),Z1387,Z1387⟩,⟨(R u48 Z2260 48),(R Z6432 u108 108),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3512,(R (R Z7274 u104 104) u110 110),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7653 u104 104),(R u65 Z68 65)⟩,⟨(R u15 Z761 15),Z4964,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5709,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2662,(R Z6728 u116 116),Z2662,Z2662⟩⟩,⟨⟨Z267,Z4074,Z267,Z267⟩,⟨Z984,(R Z5086 u86 86),Z984,Z984⟩,⟨(R (R Z1867 u104 104) u116 116),Z6000,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2990 u42 42) u62 62),(R Z6912 u108 108),(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1242,(R Z5247 u84 84),Z1242,Z1242⟩,⟨(R u48 Z2045 48),Z6210,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3341,(R (R Z7155 u104 104) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z605,(R Z4778 u84 84),Z605,Z605⟩,⟨Z1404,(R Z5387 u86 86),Z1404,Z1404⟩,⟨(R Z2343 u110 110),(R Z6476 u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3559,Z7320,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7684 u110 110) u122 122),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5000,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z1749 106),Z5758,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2745 113),(R Z6761 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4146,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1044,Z5154,Z1044,Z1044⟩,⟨Z1906,Z6054,Z1906,Z1906⟩,⟨Z3071,(R Z6970 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z486,Z4470,Z486,Z486⟩,⟨Z1291,(R Z5275 u84 84),Z1291,Z1291⟩,⟨Z2121,(R Z6268 u104 104),Z2121,Z2121⟩,⟨Z3412,(R Z7187 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),Z4859,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1430,Z5470,Z1430,Z1430⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6554 u110 110),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3616,(R (R Z7389 u108 108) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R (R Z7483 u110 110) u116 116),(R u65 Z20 65)⟩,⟨(R u94 Z711 94),Z4912,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1490,Z5553,Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z6618 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z185,Z3875,(R (R (R Z7826 u104 104) u108 108) u122 122),Z185⟩,⟨(R Z914 u84 84),Z5034,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨(R u127 Z2846 127),(R Z6826 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,(R Z4246 u84 84),Z364,Z364⟩,⟨Z1142,(R (R Z5199 u84 84) u86 86),Z1142,Z1142⟩,⟨(R u118 Z1956 118),Z6112,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z3234 63),(R (R Z7027 u108 108) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4630,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1341,(R Z5328 u86 86),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6348 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3488,(R Z7235 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R (R Z7624 u108 108) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R Z4939 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5615,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R (R Z6678 u108 108) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z4006,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z961,(R Z5071 u84 84),Z961,Z961⟩,⟨Z1831,Z5968,Z1831,Z1831⟩,⟨(R u49 Z2920 49),Z6884,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4294 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1218 88),(R Z5227 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2027 u104 104),Z6182,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7095,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z582,(R Z4751 u84 84),Z582,Z582⟩,⟨Z1392,(R Z5363 u86 86),Z1392,Z1392⟩,⟨Z2295,(R Z6446 u122 122),Z2295,Z2295⟩,⟨Z3524,(R (R Z7284 u108 108) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7662 u108 108),Z88⟩,⟨(R u48 (R u15 Z765 15) 48),Z4969,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5717,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,(R Z6745 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z272,Z4086,Z272,Z272⟩,⟨(R Z991 u24 24),Z5106,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1871,(R Z6010 u108 108),Z1871,Z1871⟩,⟨(R u63 Z3025 63),Z6919,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4386,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1260,(R Z5258 u84 84),Z1260,Z1260⟩,⟨(R u48 Z2050 48),(R Z6218 u110 110),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3355,(R (R Z7166 u108 108) u122 122),Z3355,Z3355⟩⟩,⟨⟨(R Z614 u108 108),(R Z4789 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1408,(R Z5405 u86 86),Z1408,Z1408⟩,⟨(R u48 Z2352 48),(R Z6490 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3577,Z7335,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z147,Z3831,(R Z7738 u116 116),Z147⟩,⟨(R u113 (R u65 Z856 65) 113),Z5006,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z1755 106),Z5765,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6769,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u15 Z309 15),Z4155,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1063,Z5160,Z1063,Z1063⟩,⟨Z1919,Z6066,Z1919,Z1919⟩,⟨Z3087,(R Z6975 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z496,Z4502,Z496,Z496⟩,⟨Z1298,(R Z5282 u84 84),Z1298,Z1298⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6278 u110 110),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3432,(R Z7197 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),Z4865,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1439,Z5509,Z1439,Z1439⟩,⟨(R u49 Z2509 49),(R Z6568 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3620,(R Z7422 u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7570,(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R Z4923 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5563,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u113 Z2538 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3885,(R (R (R Z7845 u108 108) u110 110) u122 122),(R Z191 u84 84)⟩,⟨Z923,Z5054,Z923,Z923⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨(R u127 Z2852 127),(R Z6845 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4257 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1154 u24 24),(R (R Z5206 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6136,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7037,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4686,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1366,(R Z5334 u86 86),Z1366,Z1366⟩,⟨Z2241,Z6412,Z2241,Z2241⟩,⟨Z3495,(R Z7254 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R (R Z7631 u116 116) u122 122),(R u1 Z44 1)⟩,⟨(R u79 Z752 79),(R Z4944 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5661,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6692 u110 110) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z967 u84 84),(R Z5076 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1835,Z5980,Z1835,Z1835⟩,⟨(R u113 Z2952 113),(R Z6894 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5233 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2033,Z6194,Z2033,Z2033⟩,⟨Z3322,(R Z7106 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z589,Z4760,Z589,Z589⟩,⟨Z1396,(R Z5373 u86 86),Z1396,Z1396⟩,⟨Z2303,Z6460,Z2303,Z2303⟩,⟨Z3531,(R (R Z7291 u116 116) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R (R Z7669 u104 104) u110 110),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4976,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6751,Z2700,Z2700⟩⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,⟨Z1023,Z5129,Z1023,Z1023⟩,⟨Z1885,(R Z6026 u122 122),Z1885,Z1885⟩,⟨(R u127 Z3050 127),(R Z6929 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z465,Z4414,Z465,Z465⟩,⟨Z1274,(R Z5263 u84 84),Z1274,Z1274⟩,⟨(R Z2107 u42 42),(R Z6232 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩,⟨⟨Z618,(R Z4797 u86 86),Z618,Z618⟩,⟨Z1412,(R Z5415 u86 86),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6538,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3591,(R Z7340 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3848,(R (R Z7750 u104 104) u110 110),Z160⟩,⟨Z876,Z5013,Z876,Z876⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6775 u110 110),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4194 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1070 u86 86),Z5170,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1924,(R Z6074 u104 104),Z1924,Z1924⟩,⟨Z3095,(R Z6981 u122 122),Z3095,Z3095⟩⟩,⟨⟨(R u106 Z501 106),Z4530,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1308,(R Z5290 u84 84),Z1308,Z1308⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6302,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3437,Z7215,Z3437,Z3437⟩⟩,⟨⟨Z686,Z4871,Z686,Z686⟩,⟨(R Z1444 u84 84),Z5523,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2516 49),Z6580,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3637,(R Z7427 u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7575 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z735 15),(R Z4927 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1538 94),Z5584,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2544 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3951,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z934,(R Z5060 u84 84),Z934,Z934⟩,⟨Z1823,Z5860,Z1823,Z1823⟩,⟨Z2876,(R Z6860 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u88 Z382 88),(R Z4263 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1161 88),(R Z5212 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1984,Z6148,Z1984,Z1984⟩,⟨(R u127 Z3260 127),(R Z7046 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4734 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1377,(R Z5340 u86 86),Z1377,Z1377⟩,⟨Z2250,(R Z6422 u104 104),Z2250,Z2250⟩,⟨Z3505,(R Z7265 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3745,(R Z7647 u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z757 79),(R Z4950 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1629 u30 30),Z5685,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2636 113),Z6715,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z255,(R Z4060 u86 86),Z255,Z255⟩,⟨Z974,(R Z5080 u86 86),Z974,Z974⟩,⟨Z1843,Z5992,Z1843,Z1843⟩,⟨Z2969,Z6902,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,(R Z5238 u84 84),Z1235,Z1235⟩,⟨(R u48 Z2039 48),Z6202,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3326,(R Z7114 u110 110),Z3326,Z3326⟩⟩,⟨⟨Z594,(R Z4773 u84 84),Z594,Z594⟩,⟨Z1400,(R Z5380 u86 86),Z1400,Z1400⟩,⟨(R Z2319 u47 47),(R Z6468 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3539,(R Z7302 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R (R Z7678 u108 108) u110 110),(R u65 Z118 65)⟩,⟨(R u79 Z792 79),Z4982,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1734 u42 42),Z5750,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6756,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z4130,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1031,Z5146,Z1031,Z1031⟩,⟨Z1899,Z6036,Z1899,Z1899⟩,⟨(R u127 Z3061 127),Z6959,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4438,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1286,(R Z5269 u84 84),Z1286,Z1286⟩,⟨(R u106 Z2113 106),Z6256,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3393,(R Z7181 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z645 79),Z4824,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1423,Z5429,Z1423,Z1423⟩,⟨(R u48 Z2466 48),Z6546,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3596,(R (R Z7378 u104 104) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z166,Z3860,(R (R Z7777 u104 104) u108 108),Z166⟩,⟨Z885,Z5019,Z885,Z885⟩,⟨Z1796,Z5790,Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z6788 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4210 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1075,Z5185,Z1075,Z1075⟩,⟨Z1929,(R Z6084 u108 108),Z1929,Z1929⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6997 u110 110),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z506,Z4554,Z506,Z506⟩,⟨(R u94 Z1319 94),(R Z5305 u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2198,Z6314,Z2198,Z2198⟩,⟨Z3455,(R Z7224 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z695 u30 30),Z4880,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z6590 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,(R Z7433 u122 122),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R (R Z7471 u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u94 Z705 94),(R Z4905 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1478 94),Z5548,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2529 113),(R Z6610 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z178,Z3866,(R (R Z7809 u108 108) u116 116),Z178⟩,⟨(R (R Z911 u84 84) u86 86),Z5027,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1809,Z5804,Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R Z6822 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,(R Z4230 u84 84),Z353,Z353⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5196 u84 84) u86 86),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z1939,Z6102,Z1939,Z1939⟩,⟨(R Z3149 u62 62),(R (R Z7018 u104 104) u110 110),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u15 Z519 15),Z4582,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1328,(R Z5318 u86 86),Z1328,Z1328⟩,⟨(R Z2215 u47 47),(R Z6332 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3464,(R Z7231 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R (R Z7613 u104 104) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z745 79),(R Z4934 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,Z5609,Z1553,Z1553⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6672 u122 122),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z941,(R Z5067 u84 84),Z941,Z941⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z6877 u108 108) u122 122),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4279 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1181,(R Z5224 u84 84),Z1181,Z1181⟩,⟨Z2016,Z6172,Z2016,Z2016⟩,⟨(R u63 Z3271 63),Z7070,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,Z4743,Z579,Z579⟩,⟨Z1388,(R Z5350 u86 86),Z1388,Z1388⟩,⟨(R u48 Z2261 48),(R Z6436 u110 110),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3515,(R (R Z7275 u104 104) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R Z7655 u108 108),(R u65 Z69 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4966,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u88 Z1649 88),Z5711,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2664,Z6731,Z2664,Z2664⟩⟩,⟨⟨Z268,Z4078,Z268,Z268⟩,⟨Z985,Z5089,Z985,Z985⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6002 u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2991 u42 42) u62 62),(R Z6913 u110 110),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1247,(R Z5248 u84 84),Z1247,Z1247⟩,⟨(R u48 Z2047 48),Z6212,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3351,(R (R Z7157 u104 104) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z608,(R Z4781 u84 84),Z608,Z608⟩,⟨Z1405,(R Z5388 u86 86),Z1405,Z1405⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6478 u110 110),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3561,(R Z7331 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R (R Z7686 u116 116) u122 122),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5002,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1751,Z5759,Z1751,Z1751⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6763 u122 122),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R Z299 u86 86),Z4150,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1046,Z5155,Z1046,Z1046⟩,⟨Z1912,Z6056,Z1912,Z1912⟩,⟨Z3082,Z6972,Z3082,Z3082⟩⟩,⟨⟨(R u106 Z489 106),Z4478,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1292,(R Z5277 u84 84),Z1292,Z1292⟩,⟨Z2128,Z6272,Z2128,Z2128⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),Z4860,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1432,Z5476,Z1432,Z1432⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6556 u110 110),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3617,(R (R Z7392 u110 110) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R Z7485 u110 110) u122 122),(R u65 Z21 65)⟩,⟨(R u94 Z714 94),Z4919,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1499 u125 125),Z5554,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u113 Z2533 113),(R Z6628 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3880,(R (R (R Z7827 u104 104) u110 110) u116 116),(R Z188 u84 84)⟩,⟨(R Z915 u86 86),Z5044,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1815,Z5814,Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z6839,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,(R Z4247 u84 84),Z366,Z366⟩,⟨(R Z1150 u24 24),(R (R Z5200 u84 84) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R u63 Z3238 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4638,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1343,(R Z5329 u86 86),Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z6402,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3489,(R Z7237 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R (R Z7626 u108 108) u122 122),(R u1 Z41 1)⟩,⟨(R u79 Z749 79),(R Z4941 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5622,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z6680 u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z964 u84 84),(R Z5073 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1832,Z5970,Z1832,Z1832⟩,⟨(R u49 Z2921 49),Z6885,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4302 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u88 Z1228 88),(R Z5229 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2028 u104 104),Z6184,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3317,(R Z7100 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z585,(R Z4752 u86 86),Z585,Z585⟩,⟨Z1393,(R Z5364 u86 86),Z1393,Z1393⟩,⟨Z2300,(R Z6448 u122 122),Z2300,Z2300⟩,⟨Z3527,(R (R Z7286 u108 108) u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7663 u110 110),(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4970,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5720,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,(R Z6747 u122 122),Z2668,Z2668⟩⟩,⟨⟨Z275,Z4098,Z275,Z275⟩,⟨(R Z993 u24 24),Z5110,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z1873,(R Z6012 u108 108),Z1873,Z1873⟩,⟨(R u63 Z3037 63),Z6920,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4390,Z455,Z455⟩,⟨Z1264,(R Z5259 u84 84),Z1264,Z1264⟩,⟨Z2053,(R Z6220 u110 110),Z2053,Z2053⟩,⟨Z3357,(R (R Z7167 u110 110) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z615 u108 108),(R Z4790 u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1409,(R Z5406 u86 86),Z1409,Z1409⟩,⟨Z2357,(R Z6492 u122 122),Z2357,Z2357⟩,⟨Z3578,(R Z7336 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z149,Z3832,(R Z7741 u104 104),Z149⟩,⟨(R u113 (R u65 Z857 65) 113),Z5009,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z1756 106),Z5766,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 Z2791 118),Z6771,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u15 Z315 15),Z4158,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1064,Z5162,Z1064,Z1064⟩,⟨Z1920,Z6068,Z1920,Z1920⟩,⟨Z3091,(R Z6977 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z497,Z4506,Z497,Z497⟩,⟨Z1302,(R Z5283 u84 84),Z1302,Z1302⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6280 u110 110),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3433,(R Z7198 u110 110),Z3433,Z3433⟩⟩,⟨⟨Z669,Z4866,Z669,Z669⟩,⟨(R Z1441 u84 84),Z5510,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2510 49),Z6572,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3632,Z7424,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R Z7571 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R Z4924 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 Z1532 94),Z5564,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2540 113),(R (R Z6638 u104 104) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3886,(R (R (R Z7847 u108 108) u116 116) u122 122),(R Z192 u84 84)⟩,⟨Z924,(R (R Z5057 u84 84) u86 86),Z924,Z924⟩,⟨Z1820,Z5830,Z1820,Z1820⟩,⟨Z2855,(R Z6849 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z378 u24 24),(R Z4258 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u88 Z1156 88),(R Z5208 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,Z6140,Z1977,Z1977⟩,⟨(R u127 Z3257 127),Z7038,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4698,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1369,(R Z5335 u86 86),Z1369,Z1369⟩,⟨(R u48 Z2247 48),Z6414,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3496,(R Z7258 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7643,(R u1 Z45 1)⟩,⟨(R u79 Z753 79),(R Z4946 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5663,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6700 u110 110) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4054 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z969,(R Z5077 u86 86),Z969,Z969⟩,⟨Z1836,Z5982,Z1836,Z1836⟩,⟨(R u113 Z2953 113),(R Z6896 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4318,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5235 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 Z2035 48),Z6196,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3323,Z7110,Z3323,Z3323⟩⟩,⟨⟨Z590,Z4766,Z590,Z590⟩,⟨Z1397,(R Z5374 u86 86),Z1397,Z1397⟩,⟨Z2304,Z6462,Z2304,Z2304⟩,⟨Z3533,Z7294,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R Z7670 u104 104) u116 116),(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4977,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6752,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z286,Z4116,Z286,Z286⟩,⟨Z1025,Z5138,Z1025,Z1025⟩,⟨Z1893,(R Z6028 u122 122),Z1893,Z1893⟩,⟨(R u127 Z3051 127),(R Z6931 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z470,Z4416,Z470,Z470⟩,⟨Z1282,(R Z5265 u84 84),Z1282,Z1282⟩,⟨(R Z2108 u42 42),Z6236,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3378,Z7175,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),Z4817,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3593,(R Z7342 u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,Z3849,(R (R Z7751 u104 104) u116 116),Z161⟩,⟨Z877,Z5015,Z877,Z877⟩,⟨Z1770,Z5780,Z1770,Z1770⟩,⟨Z2806,(R Z6776 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),(R Z4198 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1071 u86 86),Z5178,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1925,(R Z6076 u104 104),Z1925,Z1925⟩,⟨Z3096,Z6993,Z3096,Z3096⟩⟩,⟨⟨(R u106 Z503 106),Z4534,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1315 94),(R Z5300 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2189,Z6304,Z2189,Z2189⟩,⟨Z3439,(R Z7220 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z689,Z4873,Z689,Z689⟩,⟨(R Z1445 u84 84),Z5530,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2517 49),(R Z6582 u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3639,(R Z7429 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7577 u122 122),(R u65 Z31 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4928 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5598,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u49 Z2545 49),(R (R Z6650 u104 104) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3978,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z935,(R Z5062 u84 84),Z935,Z935⟩,⟨Z1824,Z5914,Z1824,Z1824⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6864 u104 104) u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4266 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1162 88),(R Z5213 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1989,(R Z6150 u108 108),Z1989,Z1989⟩,⟨(R u127 Z3261 127),(R Z7048 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z562,(R Z4735 u86 86),Z562,Z562⟩,⟨Z1381,(R Z5341 u86 86),Z1381,Z1381⟩,⟨Z2251,(R Z6424 u104 104),Z2251,Z2251⟩,⟨Z3506,(R Z7268 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7648 u110 110),(R u65 Z65 65)⟩,⟨Z758,Z4952,Z758,Z758⟩,⟨(R (R Z1630 u24 24) u30 30),Z5693,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2645 u116 116),Z6719,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z261,Z4062,Z261,Z261⟩,⟨Z978,(R Z5082 u86 86),Z978,Z978⟩,⟨Z1848,Z5994,Z1848,Z1848⟩,⟨Z2980,Z6904,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z437 65),Z4338,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1236,(R Z5241 u84 84),Z1236,Z1236⟩,⟨Z2040,Z6204,Z2040,Z2040⟩,⟨Z3327,(R Z7115 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z599,(R Z4774 u84 84),Z599,Z599⟩,⟨Z1401,(R Z5382 u86 86),Z1401,Z1401⟩,⟨(R Z2321 u47 47),Z6470,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3540,(R Z7303 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R Z7679 u108 108) u116 116),(R u65 Z126 65)⟩,⟨(R Z810 u112 112),Z4989,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1735,Z5753,Z1735,Z1735⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6757 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z295,Z4134,Z295,Z295⟩,⟨Z1032,Z5148,Z1032,Z1032⟩,⟨Z1900,Z6040,Z1900,Z1900⟩,⟨(R u127 Z3062 127),(R Z6964 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4446,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1287,(R Z5271 u84 84),Z1287,Z1287⟩,⟨(R u106 Z2115 106),Z6260,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3395,(R Z7183 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),Z4829,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1424,Z5438,Z1424,Z1424⟩,⟨(R u48 Z2467 48),Z6548,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,(R (R Z7379 u104 104) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z167,Z3861,(R (R Z7779 u104 104) u116 116),Z167⟩,⟨Z886,Z5021,Z886,Z886⟩,⟨Z1797,Z5791,Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z6789 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4212 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1082,Z5190,Z1082,Z1082⟩,⟨Z1931,(R Z6088 u110 110),Z1931,Z1931⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7002 u104 104),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨(R u94 Z1320 94),(R Z5310 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2210 u47 47),Z6316,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3456,(R Z7226 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R Z696 u30 30),Z4881,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1468 u30 30),Z5542,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6600 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3645,(R Z7450 u116 116),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39001 ok39001)
